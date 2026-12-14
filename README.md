# The sign of the fourth variation of Wolff's boundary entropy

| Author | Affiliation |
| --- | --- |
| Yibo Peng | School of Mathematical Sciences, Beijing Normal University, Beijing, China |
| Haotian Tang | School of Mathematical Sciences, Beijing Normal University, Beijing, China |
| Zhihao Zheng | School of Physics and Astronomy, Beijing Normal University, Beijing, China |

[Version 1.0.0](https://github.com/alizeisnotalice/wolff-quartic-lean/tree/v1.0.0) contains the four-page preprint, the Lean 4 proofs of the two integral statements and the verification records. The arXiv source package carries the same proof files under `anc/`. Run the commands below from the directory containing `lean-toolchain`.

- [Four-page paper](https://github.com/alizeisnotalice/wolff-quartic-lean/blob/v1.0.0/paper/paper-en.pdf) and [LaTeX source](https://github.com/alizeisnotalice/wolff-quartic-lean/blob/v1.0.0/paper/paper-en.tex)
- [Theorem correspondence](https://github.com/alizeisnotalice/wolff-quartic-lean/blob/v1.0.0/paper/FORMALIZATION.pdf) and [text version](paper/FORMALIZATION.md)
- [Verification record](checks/VERIFICATION.md), [axiom output](checks/axioms.txt) and [statement checks](checks/paper-check.txt)

For every ambient dimension at least three, Theorem 1 constructs a smooth compactly supported odd velocity with zero cubic and strictly negative fourth variation. Theorem 2 proves the positive limit for every admissible radial cutoff and every nonzero smooth compactly supported velocity. This disproves Conjecture 2 and proves Conjecture 1 of [Lewis, Verchota and Vogel, p. 163](https://msp.org/pjm/2005/218-1/pjm-v218-n1-p08-p.pdf#page=27).

## Lean verification

With the toolchain specified in `lean-toolchain`, run these commands from the project root. The first command obtains the dependency cache. The fresh replay checks the target and its imported environment.

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean
lake env lean checks/Table.lean
sh checks/run_theorem_audit.sh checks/PaperCheck.lean
lake env leanchecker -v --fresh WolffQuartic.Primary
```

The declarations for the two theorems can be inspected in this order.

```lean
import WolffQuartic
#check WolffQuartic.lvv_secondConjecture_integrable
#check WolffQuartic.radialFeedback_limit_pos
#check WolffQuartic.exists_positive_originalFeedback
#check WolffQuartic.lvv_conjectures
```

The Lean proofs start with the upward derivative of the Poisson convolution and the boundary integrals. The paper uses the published formulas for shape derivatives and the criterion for snowflake dimensions. The check in [Table.lean](checks/Table.lean) verifies the eight rows in Section 2 and evaluates the contribution with one modulated mode.

## Exact arithmetic

With Python and SymPy, run the following from the project root.

```sh
python3 checks/modes.py
python3 checks/blocks.py
python3 checks/motivation.py
```

The corresponding output files are [modes.txt](checks/modes.txt), [blocks.txt](checks/blocks.txt) and [motivation.txt](checks/motivation.txt). The first script uses sine coefficients, the second uses translated integer weights, and the third checks the comparison profiles and algebra. The Lean proof verifies the finite radical comparison independently.

## Typesetting

The article has its own bibliography and builds with pdfLaTeX. To regenerate both PDFs from the full GitHub repository, run

```sh
mkdir -p build
latexmk -norc -pdf -outdir=build paper/paper-en.tex
python3 checks/render-correspondence.py > build/correspondence.tex
latexmk -norc -pdf -outdir=build build/correspondence.tex
```

## Checking the proof archive

The SHA-256 digest of `SHA256SUMS.txt` starts with the identifier printed on page 4. This manifest covers every other file in the ancillary project, including the documentation and verification records. The same commands work in the GitHub checkout and in the extracted `anc/` directory.

```sh
shasum -a 256 SHA256SUMS.txt
shasum -a 256 -c SHA256SUMS.txt
```
