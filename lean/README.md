# Lean proof of Theorem 1

`TwoCandidateDistortion.lean` proves in Lean 4 with Mathlib that no rule choosing a lottery on at most two
candidates has metric distortion below `2.5935` (`lower_bound_25935`), and the exact form `main`:
for every `ε > 0` an election where all such lotteries have distortion at least `3 - 2x₀(1 - x₀) - ε`.

Check it: `lake exe cache get && lake build`. It uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`.

Not covered: the bounds for uniform lists (Theorem 5 and Propositions 6 to 8).

The proof was written with Claude (Anthropic).
