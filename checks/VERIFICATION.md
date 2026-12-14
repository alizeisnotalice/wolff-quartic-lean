# Verification record for the four-page preprint

The [version 1.0.0 proof archive](https://github.com/alizeisnotalice/wolff-quartic-lean/tree/v1.0.0) contains the right derivative of the Poisson extension, absolute integrability of the cubic density and the limit for every admissible radial cutoff. The source files are `CompactFeedback.lean`, `Primary.lean` and `RadialFeedback.lean` in `WolffQuartic/`.

## Local verification on 14 December 2026

The toolchain was Lean 4.36.0 on arm64 macOS, Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All nine dependency revisions matched `lake-manifest.json`, including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The build reused local compiled dependencies. The kernel replay used a fresh environment.

| Check | Result |
| --- | --- |
| `lake build` | Success with 6,556 jobs including reused dependencies. [Log and warnings](build.txt) |
| `lake env lean checks/Axioms.lean` | The [39 axiom lists](axioms.txt) use only `propext`, `Classical.choice` and `Quot.sound`. |
| `sh checks/run_theorem_audit.sh checks/PaperCheck.lean` | All [nine comparisons](paper-check.txt) passed with the permitted axioms. |
| `lake env leanchecker -v --fresh WolffQuartic.Primary` | [Exit 0](replay.txt) in 526.34 seconds. Lean replayed the primary module and its imported declarations. |
| `lake env lean checks/Table.lean` | [Seven additional theorems](table.txt) verify the reflected classes, their values, the sum, the coefficient of the square root of two and the contribution with one modulated mode. The [fresh kernel replay](replay-table.txt) of this separate check exited successfully. |
| Lean source scan | No occurrences of `sorry`, `admit`, `native_decide`, `unsafe`, `sorryAx` or axiom declarations in the 24 project source files and the two query files and the table check. The separate checker explicitly rejects `sorryAx`. |
| Python 3.13.18 and SymPy 1.14.0 | The [sine coefficients](modes.txt) and [translated table](blocks.txt) gave the same normalized quartic. All eight printed rows matched the exact pair sums. The [comparison profiles and derivative calculations](motivation.txt) also verify the 48 ordered resonances with one modulated factor and the chain rule in (11). |

## Which statements were tested

In [PaperCheck.lean](PaperCheck.lean), H m is Euclidean m-space, U is the one-sided derivative of the upper half-space Poisson extension, C and L are (1) and (3), and V is the integral on page 2 before subtracting the divergence. Hence V = 24 Q. The comparison command checks definitional equality with separately written, fully quantified Lean propositions and collects their transitive axioms.

| Manuscript | Target | Declaration in WolffQuartic |
| --- | --- | --- |
| Theorem 1 | `negativeProfile` | `lvv_secondConjecture` |
| Theorem 1 with the derivative and integrability explicit | `negativeProfileFull` | `lvv_secondConjecture_integrable` |
| Right derivative for every boundary point | `rightDerivative` | `hasDerivWithinAt_upwardTrace` |
| Absolute integrability in (1) | `cubicIntegrable` | `primaryCubic_integrable` |
| Theorem 2 for every admissible radial cutoff | `fullLimit` | `radialFeedback_limit_pos` |
| Theorem 2, existence | `positiveTest` | `exists_positive_originalFeedback` |
| One specific cutoff, also in horizontal dimension one | `testLimit` | `tendsto_originalFeedback_quadratic` |
| Bound in (7) | `margin` | `strict_negative` |
| Integral answers in the original conjecture order | `bothQuestions` | `lvv_conjectures` |

## Independent check of the printed table

In [Table.lean](Table.lean), `atFrequency` sums the blocks of all ordered pairs at the given frequency. The proof checks all sign reflections, including the multiplicities on the axes. The table in the article computes 32⁴ times the mean, so division by 32⁴/65536 = 16 gives the numerator in (7). Lean clears the additional denominator 12 in (4) and therefore divides the integer coefficients by 192. Only the classes represented by (1,1), (2,2) and (3,1) contribute to the coefficient of the square root of two. Their contributions in those units are −1088, −12 and −960. For the term linear in the modulation parameter, `linearNumerator` restricts the same resonant sum to quadruples with exactly one of the four modes of weight −1. The identification of this restriction with coefficient extraction follows by expanding the four weights. The separate SymPy computation uses the untranslated sine coefficients.

After `lake build`, this reproduces the fresh replay of the table check from the project root.

```sh
mkdir -p .lake/build/table-check
lake env lean --root=checks -o .lake/build/table-check/Table.olean checks/Table.lean
lake env sh -c 'export LEAN_PATH="$PWD/.lake/build/table-check:$LEAN_PATH"; exec leanchecker -v --fresh Table'
```

## Scope

The proof starts with the Poisson convolution and the integral formulas. The identification with the entropy derivatives uses [Lewis, Verchota and Vogel, sections 3 and 6](https://msp.org/pjm/2005/218-1/pjm-v218-n1-p08-p.pdf). The statement comparison is internal to Lean and the replay uses Lean's own kernel. The geometric application, the planar remark, the one-variable comparison before (5) and the explicit error rate derived on page 4 are parts of the written argument. The formal theorem for the radial family states convergence to the strictly positive limit.
