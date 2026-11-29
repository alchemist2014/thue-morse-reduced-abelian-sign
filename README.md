# The sign in equation (11) of Campbell–Currie–Rampersad (Thue–Morse reduced abelian complexity)

J. M. Campbell, J. Currie, N. Rampersad, *Reduced complexities for sequences over finite alphabets*,
[arXiv:2509.16034](https://arxiv.org/abs/2509.16034). For the reduced abelian complexity ρ of the Thue–Morse word
(2, 3, 3, 4, 3, 5, 4, 5, 3, 4, 5, 6, ...) the paper observes |ρ(4n+2) − ρ(4n)| ∈ {0, 1} and writes that "it is unclear how
the sign of ρ(4n+2) − ρ(4n) could be evaluated in an explicit way for the nonzero case", leaving it as an open problem.

## Result (Lean 4 / Mathlib, `ThueMorseSign.lean`)

Let L(n), H(n) be the least and greatest number of letter changes in a Thue–Morse factor of length n+1. Then
(`alternations_eq_Icc`) the possible numbers of letter changes are exactly the integers in [L(n), H(n)], where

    L(0) = H(0) = 0,  L(1) = 0,  H(1) = 1,
    L(2m) = 2m − H(m),        H(2m) = 2m − L(m),            (m ≥ 1)
    L(2m+1) = 2m+1 − H(m+1),  H(2m+1) = 2m+1 − L(m),        (m ≥ 1)

and (`rho_sign`), for every n ≥ 1,

    ρ(4n+2) − ρ(4n) = (H(n) mod 2) − (L(n) mod 2).

So the difference is +1 iff H(n) is odd and L(n) even, −1 iff L(n) is odd and H(n) even; the parities of L, H follow
the 2-automatic recursion p(2m) = q(m), q(2m) = p(m), p(2m+1) = 1 − q(m+1), q(2m+1) = 1 − p(m).
Along the way (`rho_succ`): ρ(n+1) = Σ_{r = L(n)+1}^{H(n)+1} (1 + (r mod 2)).

Added 2026-11-29:
- `rho_closed`: ρ(L+1) = (H − L + 1) + ⌊(H+2)/2⌋ − ⌊(L+1)/2⌋ with (L, H) = (L(L), H(L)).
- `rho_four_mul`: for n ≥ 1, ρ(4n) = (H(n) − L(n) + 2) + ⌊(H(n)+2)/2⌋ − ⌊L(n)/2⌋.
- `rho_four_mul_rec`: for n ≥ 1, ρ(4n) = ρ(n+1) + 1 + (L(n) mod 2) and ρ(4n+2) = ρ(n+1) + 1 + (H(n) mod 2).
- `rho_unbounded`: ρ is unbounded (so not k-automatic for any k). This consequence was first written up,
  without a kernel check, in the-omega-institute/trureturing (Library/Words/campbell2025reduced.md).

`rho` is defined directly from the paper's definition: the number of distinct multisets of run-reduced factors
(two lists are rearrangements of each other iff their multisets agree). The Thue–Morse word `tm` is checked against
binary digit sums (`tm_eq_digits`).

## Paper

`thue-morse-sign.pdf` (source `thue-morse-sign.tex`); archived on Zenodo, DOI [10.5281/zenodo.24652305](https://doi.org/10.5281/zenodo.24652305).

## Verification

    ./verify.sh

Expected: `rho_sign`, `rho_closed`, `rho_four_mul`, `rho_four_mul_rec` and `rho_unbounded` each depend on axioms `[propext, Classical.choice, Quot.sound]` (no `sorry`).
Checked in a fresh clone on 2026-11-29. Numerically, ρ from the formula agrees with brute force for n ≤ 100.

## Credit and provenance

Problem and sequence: Campbell, Currie and Rampersad (2025). The absolute-value form of (11) and the odd-index
recurrence ρ(2n+1) = ρ(n+1) were proved earlier in Lean by the-omega-institute/trureturing (their notes state that
their argument does not determine the sign). Research direction: GitHub user alchemist2014. The proof and Lean
formalization were produced by an AI system, Claude Opus 5.5 (Anthropic, model id `claude-opus-5-5`), running in
Claude Code. Correctness rests on the Lean kernel check, not on the model.

License: Apache-2.0.
