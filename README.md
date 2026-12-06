# Two conjectures on the fourth variation of Wolff boundary entropy

| Author | Affiliation | Entering cohort |
| --- | --- | --- |
| Haotian Tang | School of Mathematical Sciences, Beijing Normal University | 2024 |
| Yibo Peng | School of Mathematical Sciences, Beijing Normal University | 2025 |
| Zhihao Zheng | School of Physics and Astronomy, Beijing Normal University | 2026 |

For every ambient dimension at least three, a compact smooth quadratic graph displacement gives positive feedback for every nonzero compact smooth initial velocity. For the linear graph there is a compact smooth centrally odd initial velocity with zero cubic variation and strictly negative fourth variation. These conclusions answer the two conjectures on p. 163 of Lewis, Verchota and Vogel. [Original article, §§3 and 6](https://msp.org/pjm/2005/218-1/pjm-v218-n1-p08-p.pdf#page=26)

Read the [four-page paper](paper/paper-en.pdf), [LaTeX source](paper/paper-en.tex), and [one-page theorem correspondence](paper/FORMALIZATION.pdf). The [text correspondence](paper/FORMALIZATION.md) and [verification record](checks/VERIFICATION.md) give declaration names, mathematical scope and commands.

## Lean verification

Install the Lean toolchain recorded in `lean-toolchain`. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean
lake env leanchecker WolffQuartic.Primary
```

The Lake manifest pins Mathlib and its dependencies. The default build imports the entire proof through `WolffQuartic`. The two conclusions and their joint statement can be inspected directly.

```lean
import WolffQuartic

#check WolffQuartic.lvv_firstConjecture
#check WolffQuartic.lvv_secondConjecture
#print WolffQuartic.lvv_conjectures
```

To import only the finite radical certificate, use `import WolffQuartic.Exact` and inspect `WolffQuartic.quartic_closed_form` and `WolffQuartic.strict_negative`. The compact counterexample uses the literal upward boundary derivative of the Poisson convolution. The correspondence with derivatives of moving-domain entropy invokes the published shape-differentiation formulas of Lewis, Verchota and Vogel.

## Arithmetic and typesetting

The exact symbolic cross-check needs Python and SymPy. From the repository root,

```sh
python3 checks/modes.py
```

The expected symbolic rows, including zero frequency, are in [modes.txt](checks/modes.txt). The Lean proof computes its own table using integer arithmetic.

With TeX Live and Latexmk installed, the following commands generate both PDFs in a build directory.

```sh
mkdir -p build
latexmk -pdf -outdir=build paper/paper-en.tex
python3 checks/render-correspondence.py > build/correspondence.tex
latexmk -pdf -outdir=build build/correspondence.tex
```

The [pinned Bishop R63 report](https://github.com/alizeisnotalice/Math-Research-2/blob/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/rounds/063.md) records the starting profile and exact coefficient. This repository provides the compact analytic proofs, minimal independent symbolic computation and Lean verification.
