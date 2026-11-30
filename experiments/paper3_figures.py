"""Generate the four TikZ figures for paper3, using NumPy for the plot data."""

from fractions import Fraction
from pathlib import Path

import numpy as np


PAPER = Path(__file__).resolve().parents[1] / "paper3"


def b2(t):
    u = np.mod(t, 1)
    return u * (u - 1) + 1 / 6


def potential(t, points):
    offsets = np.asarray(t)[..., None] - points
    return b2(offsets).sum(axis=-1)


def greedy_step(points):
    # Inside each gap P has second derivative 2n. Its minimum on the
    # closed gap is the stationary point clipped to that gap.
    edges = np.r_[0, np.sort(points), 1]
    centers = (edges[:-1] + edges[1:]) / 2
    fractions = np.mod(centers[:, None] - points, 1)
    candidates = np.clip(
        centers - (fractions - 0.5).mean(axis=1), edges[:-1], edges[1:]
    )
    scores = potential(candidates, points)
    tied = np.isclose(scores, scores.min(), rtol=0, atol=1e-13)
    return candidates[tied].min()


def sample_curve(knots):
    """Include each kink and any marked stationary points in the plot."""
    edges = np.unique(np.r_[0, knots, 1])
    return np.unique(
        np.concatenate([np.linspace(a, b, 33) for a, b in zip(edges[:-1], edges[1:])])
    )


def num(value):
    return f"{value:.8f}".rstrip("0").rstrip(".")


def tex_fraction(value):
    fraction = Fraction(float(value)).limit_denominator()
    if fraction.denominator == 1:
        return str(fraction.numerator)
    sign = "-" if fraction < 0 else ""
    return rf"{sign}\tfrac{{{abs(fraction.numerator)}}}{{{fraction.denominator}}}"


def coordinates(x, y):
    pairs = [f"({num(a)},{num(b)})" for a, b in zip(x, y, strict=True)]
    rows = [" ".join(pairs[i : i + 5]) for i in range(0, len(pairs), 5)]
    return "\n  " + "\n  ".join(rows) + "\n"


def plot(x, y, style="black,thick"):
    return rf"\addplot[{style}] coordinates {{" + coordinates(x, y) + "};"


def node_at(x, y):
    return f"(axis cs:{num(x)},{num(y)})"


def intro_figure(seed, first):
    panels = []
    for n, points in enumerate((seed, np.r_[seed, first]), start=2):
        x = sample_curve(np.r_[points, first])
        y = potential(x, points)
        at = "" if n == 2 else r"at={(0.48\textwidth,0)},"
        guide = "dashed,black!55" if n == 2 else "black!35"
        mark = "mark=o,mark options={solid,fill=white}" if n == 2 else "mark=*"
        panels.append(
            rf"""\begin{{axis}}[{at}width=0.405\textwidth,height=3.65cm,
  xmin=0,xmax=1,ymin=-0.145,ymax=0.155,
  xtick={{0,{num(first)},0.33333333,0.8,1}},
  xticklabels={{$0$,$\frac1{{15}}$,$\frac13$,$\frac45$,$1$}},
  ytick={{-0.1,0,0.1}}, title={{$P_{n}(t)$}}, xlabel={{$t$}}]
{plot([0, 1], [0, 0], "black!28,thin")}
{plot([first, first], [0, potential(first, points)], guide)}
{plot(x, y)}
{plot(points, np.zeros_like(points), "black,only marks,mark=*,mark size=1.7pt")}
{plot([first], [potential(first, points)], f"black,only marks,{mark},mark size=1.8pt")}
\end{{axis}}"""
        )
    return "\n".join(panels)


def qk_figure(points):
    alpha, beta = 1 / 5, 7 / 10
    length = beta - alpha
    n = len(points)
    x = sample_curve(points)
    q = -potential(x, points) / 2
    points = np.sort(points)
    edges = np.r_[0, points, 1]
    a, b = edges[:-1], edges[1:]
    mid = (a + b) / 2
    k_mid = (0.5 - np.mod(mid[:, None] - points, 1)).sum(axis=1)
    k_start = k_mid + n * (mid - a)
    k_end = k_mid - n * (b - mid)
    count = np.count_nonzero((alpha < points) & (points <= beta))
    change = tex_fraction(count - n * length)
    k_all = "\n".join(
        plot([left, right], [start, end])
        for left, right, start, end in zip(a, b, k_start, k_end, strict=True)
    )
    open_marks = plot(
        points, k_end[:-1], "black,only marks,mark=o,mark size=1.65pt,mark options={fill=white}"
    )
    closed_marks = plot(points, k_start[1:], "black,only marks,mark=*,mark size=1.65pt")
    shade_q = rf"\fill[black!10] {node_at(alpha, -0.1)} rectangle {node_at(beta, 0.075)};"
    shade_k = rf"\fill[black!10] {node_at(alpha, -0.9)} rectangle {node_at(beta, 0.9)};"
    return rf"""\begin{{axis}}[at={{(0,4.05cm)}},width=0.73\textwidth,height=3.05cm,
  xmin=0,xmax=1,ymin=-0.10,ymax=0.075,xtick=\empty,ytick={{-0.05,0,0.05}},
  yticklabel={{\pgfmathprintnumber[fixed]{{\tick}}}}]
{shade_q}
{plot([0, 1], [0, 0], "black!28,thin")}
{plot(x, q)}
\node[anchor=south east] at (rel axis cs:0,1) {{$Q$}};
\node[anchor=south] at (axis cs:{num((alpha + beta) / 2)},0.075) {{$(\alpha,\beta]$}};
\end{{axis}}
\begin{{axis}}[width=0.73\textwidth,height=3.05cm,
  xmin=0,xmax=1,ymin=-0.9,ymax=0.9,xtick={{0,{num(alpha)},{num(beta)},1}},
  xticklabels={{$0$,$\alpha$,$\beta$,$1$}},ytick={{-0.5,0,0.5}}]
{shade_k}
{plot([0, 1], [0, 0], "black!28,thin")}
{k_all}
{open_marks}
{closed_marks}
\node[anchor=south east] at (rel axis cs:0,1) {{$K$}};
\node[anchor=west,xshift=4pt] at (rel axis cs:1,0) {{$t$}};
\node[anchor=north,yshift=-16pt] at (rel axis cs:.5,0)
  {{$K(\beta)-K(\alpha)={count}-{n}\cdot{tex_fraction(length)}={change}$}};
\end{{axis}}"""


def chord_figure():
    # One old point at 0 makes R=-B2, whose maximum is x=1/2.
    a, t, x, b = 0.16, 0.34, 0.5, 0.84
    u = np.r_[np.linspace(a, x, 33), np.linspace(x, b, 33)[1:]]
    old = -b2(u)
    new = old - b2(u - x)
    old_a, old_x, old_b = -b2(np.array([a, x, b]))
    new_a, new_x, new_b = old_a - b2(a - x), old_x - b2(0), old_b - b2(b - x)
    return rf"""\begin{{axis}}[width=0.72\textwidth,height=4.8cm,
  xmin=0.125,xmax=0.875,ymin=-0.105,ymax=0.114,axis y line=none,
  xtick={{{num(a)},{num(t)},{num(x)},{num(b)}}},
  xticklabels={{$a$,$t$,$x$,$b$}},ytick=\empty]
\draw[black!35,densely dotted] {node_at(t, -0.105)} -- {node_at(t, np.interp(t, u, old))};
\draw[black!38,thin] {node_at(a, old_a)} -- {node_at(b, old_b)};
\draw[black!55,thin] {node_at(a, new_a)} -- {node_at(b, new_b)};
\draw[black!55,thin] {node_at(a, new_a)} -- {node_at(x, new_x)};
{plot(u, old)}
{plot(u, new, "black,thick,densely dashed")}
{plot([x, x], [old_x, new_x], "black,only marks,mark=*,mark size=1.6pt")}
\draw[<->,black!65,thin] {node_at(x, new_x + 0.008)} --
  {node_at(x, (new_a + new_b) / 2)};
\node[anchor=south] at {node_at(x, old_x)} {{$R$}};
\node[anchor=south] at {node_at(0.76, np.interp(0.76, u, new))} {{$R'$}};
\node[anchor=north,text=black!70] at {node_at(0.68, old_a)} {{chord of $R$}};
\node[anchor=south,text=black!70] at {node_at(0.562, (new_a + new_b) / 2)}
  {{chord of $R'$}};
\end{{axis}}"""


def chain_figure():
    small = np.arange(9)
    double = small[1:-1:2]
    route = [(0.5, 0.24), (2, 1.06), (4, 1.06), (6, 1.06), (7.5, 0.24)]

    def ticks(edges, y):
        return "\n".join(
            rf"\draw[thick] ({x},{num(y - 0.11)}) -- ({x},{num(y + 0.11)});" for x in edges
        )

    arrows = "\n".join(
        rf"\draw[->,semithick,shorten <=2pt,shorten >=2pt] ({num(a)},{num(b)}) -- "
        rf"node[midway,above=1pt,fill=white,inner sep=1pt] {{$\le B$}} ({num(c)},{num(d)});"
        for (a, b), (c, d) in zip(route[:-1], route[1:], strict=True)
    )
    anchors = "\n".join(
        rf"\fill ({num(x)},{num(y)}) circle[radius=1.45pt];" for x, y in route
    )
    return rf"""
\begin{{scope}}[x=.09\textwidth,y=1.15cm]
\fill[black!10] (0,-.09) rectangle (1,.09);
\fill[black!10] (7,-.09) rectangle (8,.09);
\draw[thick] (0,0) -- (8,0);
{ticks(small, 0)}
\fill[black!10] (1,.72) rectangle (7,.90);
\draw[thick] (1,.81) -- (7,.81);
{ticks(double, .81)}
\foreach \i in {{1,3,5,7}} {{
  \draw[black!37,densely dotted] (\i,.14) -- (\i,.67);
}}
{arrows}
{anchors}
\node[anchor=east] at (-.14,0) {{$s$}};
\node[anchor=east] at (.86,.81) {{$2s$}};
\node[below=4pt] at (0,0) {{$\alpha$}};
\node[below=4pt] at (8,0) {{$\alpha+8s$}};
\end{{scope}}""".strip()


def write_figure(name, body, *, axes=True):
    style = (
        r"""\pgfplotsset{compat=1.18,every axis/.append style={
  scale only axis,anchor=south west,axis lines=left,axis line style={black!60},
  tick align=outside,major tick length=2pt,
  tick label style={font=\small},label style={font=\small},
  enlargelimits=false,clip=false}}"""
        if axes
        else ""
    )
    content = "\n".join(
        [
            "% Generated by experiments/paper3_figures.py.",
            r"\begin{tikzpicture}[font=\small]",
            style,
            body,
            r"\end{tikzpicture}",
            "",
        ]
    )
    (PAPER / f"{name}.tex").write_text(content, encoding="ascii")


def main():
    seed = np.array([1 / 3, 4 / 5])
    points = seed.copy()
    for _ in range(3):
        points = np.r_[points, greedy_step(points)]
    write_figure("fig_intro", intro_figure(seed, points[2]))
    write_figure("fig_QK", qk_figure(points))
    write_figure("fig_chord", chord_figure())
    # fig_chain.tex is a hand-drawn schematic and is not regenerated here.


if __name__ == "__main__":
    main()
