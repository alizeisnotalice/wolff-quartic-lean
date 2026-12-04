# Verification record

The release was checked on arm64 macOS with Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The full dependency revisions are in `lake-manifest.json`.

| Check | Result |
| --- | --- |
| `lake build` | Exit 0, default library target, 18,296 Lake jobs including cached dependencies. |
| `lake env lean checks/Axioms.lean` | Exit 0. All 31 declarations have transitive dependencies contained in `propext`, `Classical.choice`, `Quot.sound`. See [raw output](axioms.txt). |
| `lake env leanchecker WolffQuartic.Primary` | Exit 0. The primary module contains the joint theorem on the two original integrals. |
| Project source scan | No `sorry`, `admit`, `native_decide`, `unsafe`, or axiom declarations in 24 project and audit Lean files. |
| `python3 checks/modes.py` | Python 3.13.18 and SymPy 1.14.0 reproduced [all eight rows and the cubic and quartic values](modes.txt) exactly. No random inputs or numerical tolerances. |
| TeX Live 2026 and Latexmk 4.88 | The English paper rendered in four pages. The theorem correspondence rendered in one. |

The main declarations quantify over every horizontal dimension m ≥ 2. The Poisson convolution, boundary trace, compact localization and sign comparison are proved in Lean. Identifying the displayed integrals with the shape derivatives of the moving-domain entropy uses [LVV (1–2), (3–5), (3–20), and (6–4)](https://msp.org/pjm/2005/218-1/pjm-v218-n1-p08-p.pdf).
