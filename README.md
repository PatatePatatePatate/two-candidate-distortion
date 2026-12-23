# Lower bounds for the metric distortion of short lotteries

If a voting rule sees only the voters' rankings and answers with a lottery on at most two candidates, its metric
distortion cannot be below **2.5935**. The lower bound stated in earlier papers was 7/3.

- [`paper/lotteries.pdf`](paper/lotteries.pdf): the paper (6 pages), also with bounds for uniform lists of candidates
- [`lean/`](lean): a proof of the 2.5935 bound in Lean 4 with Mathlib
- [`paper/check.py`](paper/check.py): exact checks of the other numbers (`python3 check.py`, about a minute)

The bounds for uniform lists are not formalized in Lean. The question comes from
[Seddighin and Seddighin](https://arxiv.org/abs/2611.39974).

I used Claude (Anthropic) extensively for the proofs, the programs and the writing.

Gueorgui Maissouradze, December 2026
