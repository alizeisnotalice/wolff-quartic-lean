# Verification record

The explicit-import proof starting at commit `ed692a309448aeab10c8a286bbccaa6d32599b97` was checked on arm64 macOS with Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The full dependency revisions are in `lake-manifest.json`.

| Check | Result |
| --- | --- |
| `lake build` | Exit 0 in 33.44 seconds from an empty project build directory with pinned dependency artifacts. The default library target used 6,554 Lake jobs. |
| `lake env lean checks/Axioms.lean` | Exit 0. The output matched [the recorded output](axioms.txt) byte for byte. All 31 declarations use only `propext`, `Classical.choice` and `Quot.sound`. |
| `lake env leanchecker -v --fresh WolffQuartic.Primary` | Exit 0 in 284.76 seconds. Lean replayed the primary module and its imported environment from a fresh kernel environment. |
| Project source scan | No `sorry`, `admit`, `native_decide`, `unsafe`, or axiom declarations in 24 project and audit Lean files. |
| `python3 checks/modes.py` | Python 3.13.18 and SymPy 1.14.0 reproduced [all eight rows and the cubic and quartic values](modes.txt) exactly. No random inputs or numerical tolerances. |
| TeX Live 2026 and Latexmk 4.88 | The English paper rendered in four pages. The theorem correspondence rendered in one. |

The independent clean checkout of the earlier commit `1d40d04ab9a0d28e5548b2b4a9f44d23a8f146ba` built the full project in 364.14 seconds using 18,296 Lake jobs. A direct repeat returned exit 0 after the initial timing command could not collect macOS resource statistics. The axiom check and exact comparison both returned exit 0. After the explicit-import version passed fresh replay, the earlier broad-import replay was stopped after 316.33 seconds with exit 143 and no kernel verdict. The source changes between the two versions consist entirely of import lines.

The main declarations quantify over every horizontal dimension m ≥ 2. The Poisson convolution, boundary trace, compact localization and sign comparison are proved in Lean. Identifying the displayed integrals with the shape derivatives of the moving-domain entropy uses [LVV (1–2), (3–5), (3–20), and (6–4)](https://msp.org/pjm/2005/218-1/pjm-v218-n1-p08-p.pdf).
