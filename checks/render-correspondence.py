"""Render the theorem correspondence Markdown as LaTeX on standard output."""
from pathlib import Path
import re

source = Path(__file__).resolve().parents[1] / "paper" / "FORMALIZATION.md"


def inline_latex(paragraph):
    text = paragraph.replace("−", "$-$").replace("≥", r"$\ge$").replace("π", r"$\pi$")
    text = text.replace("§", r"\S{}")
    text = re.sub(r"\*\*(.+?)\*\*", r"\\textbf{\1}", text)

    def mono(match):
        name = match[1].replace("_", r"\_").replace(".", r".")
        return r"\texttt{" + name + "}"

    return re.sub(r"`([^`]+)`", mono, text)


title, *paragraphs = source.read_text().strip().split("\n\n")
title = title.removeprefix("# ")
print(r"""\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage[margin=24mm]{geometry}
\usepackage{lmodern,microtype}
\usepackage[hidelinks]{hyperref}
\hypersetup{pdftitle={Theorems in the paper and in Lean},
pdfauthor={Yibo Peng, Haotian Tang, Zhihao Zheng}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{9pt}
\linespread{1.035}
\raggedright
\pagestyle{empty}
\begin{document}""")
print(r"{\Large\bfseries " + title + r"}\par")
print(r"{\scshape Yibo Peng, Haotian Tang, and Zhihao Zheng\par}")
print("\n\n".join(inline_latex(p) for p in paragraphs))
print(r"\end{document}")
