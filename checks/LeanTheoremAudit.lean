import Lean

open Lean Elab Command Meta

syntax (name := auditTheorem) "#audit_theorem " ident " against " ident
  (" via " ident)? (" allowing " "[" ident,* "]")? : command

private def findDeclaration (identifier : TSyntax `ident) : CommandElabM ConstantInfo := do
  let name := identifier.getId.eraseMacroScopes
  match (← getEnv).find? name with
  | some info => pure info
  | none => throwErrorAt identifier "declaration not found: {name}; use its full name"

private def auditAxioms (identifier : TSyntax `ident) (declaration : Name)
    (permitted : Array Name) : CommandElabM (Array Name) := do
  let axioms ← collectAxioms declaration
  let unexpected := axioms.filter fun name => name == `sorryAx || !permitted.contains name
  unless unexpected.isEmpty do
    throwErrorAt identifier "unapproved transitive axioms for {declaration}: {unexpected}"
  pure axioms

@[command_elab auditTheorem]
private def elabAuditTheorem : CommandElab := fun syntaxNode => do
  let `(#audit_theorem $target:ident against $expected:ident $[via $bridge:ident]?
      $[allowing [$allowed:ident,*]]?) := syntaxNode
    | throwUnsupportedSyntax

  let .thmInfo theoremInfo ← findDeclaration target
    | throwErrorAt target "target must be a theorem declaration"
  let .defnInfo expectedInfo ← findDeclaration expected
    | throwErrorAt expected "expected declaration must be a definition of a fully quantified Prop"
  if theoremInfo.levelParams.length != expectedInfo.levelParams.length then
    throwErrorAt expected "universe parameter count differs from {theoremInfo.name}"

  let bridgeInfo ← bridge.mapM fun identifier => do
    let .thmInfo info ← findDeclaration identifier
      | throwErrorAt identifier "bridge must be a theorem declaration"
    if info.levelParams.length != theoremInfo.levelParams.length then
      throwErrorAt identifier "bridge universe parameter count differs from {theoremInfo.name}"
    pure (identifier, info)

  liftTermElabM do
    unless ← withTransparency .default (isDefEq expectedInfo.type (mkSort .zero)) do
      throwErrorAt expected "expected declaration must have type Prop"
    let levels := theoremInfo.levelParams.map Level.param
    let expectedType := expectedInfo.value.instantiateLevelParams expectedInfo.levelParams levels
    if let some (identifier, info) := bridgeInfo then
      let requiredType := mkApp2 (mkConst ``Iff) theoremInfo.type expectedType
      let bridgeType := info.type.instantiateLevelParams info.levelParams levels
      unless ← withTransparency .default (isDefEq bridgeType requiredType) do
        throwErrorAt identifier m!"bridge statement mismatch for {info.name}\nactual: {bridgeType}\nrequired: {requiredType}"
    else
      unless ← withTransparency .default (isDefEq theoremInfo.type expectedType) do
        throwErrorAt target m!"statement mismatch for {theoremInfo.name}\nactual: {theoremInfo.type}\nexpected: {expectedType}"

  let permitted ← match allowed with
    | none => pure #[`propext, `Classical.choice, `Quot.sound]
    | some names => names.getElems.mapM fun identifier => do
      let .axiomInfo info ← findDeclaration identifier
        | throwErrorAt identifier "allowlist entry must name an axiom"
      if info.name == `sorryAx then
        throwErrorAt identifier "sorryAx cannot be allowed"
      pure info.name
  let axioms ← auditAxioms target theoremInfo.name permitted
  if let some (identifier, info) := bridgeInfo then
    let bridgeAxioms ← auditAxioms identifier info.name permitted
    logInfoAt target m!"audited {theoremInfo.name} via {info.name}; target axioms: {axioms}; bridge axioms: {bridgeAxioms}"
  else
    logInfoAt target m!"audited {theoremInfo.name}; transitive axioms: {axioms}"
