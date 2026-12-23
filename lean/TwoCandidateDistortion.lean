import Mathlib

/-!
# A lower bound for the metric distortion of two-candidate lotteries

An election is a family of injective rank functions `rank v : C → ℕ` (smaller is better).
A metric is a pseudometric on `V ⊕ C`; it is consistent if every voter is at least as close
to a candidate as to every candidate ranked below it.

Main result: `main`, and with a number `lower_bound_25935`.
-/

open Finset

namespace TwoCandidateDistortion

/-- Every voter is at least as close to candidates that are ranked higher. -/
def Consistent {V C : Type} (rank : V → C → ℕ) (m : PseudoMetricSpace (V ⊕ C)) : Prop :=
  ∀ v c c', rank v c < rank v c' → m.dist (.inl v) (.inr c) ≤ m.dist (.inl v) (.inr c')

/-- Average distance of the voters to a candidate. -/
noncomputable def cost {V C : Type} [Fintype V] (m : PseudoMetricSpace (V ⊕ C)) (c : C) : ℝ :=
  (∑ v, m.dist (.inl v) (.inr c)) / Fintype.card V

/-- The lottery "`a` with probability `p`, `b` with probability `1 - p`" has distortion at least
`D`: some consistent metric, with all costs positive, makes it at least `D` times as expensive as
some candidate. -/
def DistortionAtLeast {V C : Type} [Fintype V] (rank : V → C → ℕ) (a b : C) (p D : ℝ) : Prop :=
  ∃ m : PseudoMetricSpace (V ⊕ C), Consistent rank m ∧ (∀ c, 0 < cost m c) ∧
    ∃ o, D * cost m o ≤ p * cost m a + (1 - p) * cost m b

theorem DistortionAtLeast.swap {V C : Type} [Fintype V] {rank : V → C → ℕ} {a b : C} {p D : ℝ}
    (h : DistortionAtLeast rank a b p D) : DistortionAtLeast rank b a (1 - p) D := by
  obtain ⟨m, h1, h2, o, h3⟩ := h
  exact ⟨m, h1, h2, o, by linarith⟩

/-! ### Metrics from voter-candidate distances -/

section Metric
variable {V C : Type}

/-- Voter-candidate distances with the four-point condition extend to a pseudometric. -/
theorem exists_metric [Finite V] [Finite C] [Nonempty V] [Nonempty C] (d : V → C → ℝ)
    (h4 : ∀ v w c c', d v c ≤ d v c' + d w c' + d w c) :
    ∃ m : PseudoMetricSpace (V ⊕ C), ∀ v c, m.dist (.inl v) (.inr c) = d v c := by
  let dV : V → V → ℝ := fun v w => ⨆ c, |d v c - d w c|
  let dC : C → C → ℝ := fun c c' => ⨆ v, |d v c - d v c'|
  have bV : ∀ v w c, |d v c - d w c| ≤ dV v w := fun v w c =>
    le_ciSup (f := fun c => |d v c - d w c|) (Set.finite_range _).bddAbove c
  have bC : ∀ c c' v, |d v c - d v c'| ≤ dC c c' := fun c c' v =>
    le_ciSup (f := fun v => |d v c - d v c'|) (Set.finite_range _).bddAbove v
  have uV : ∀ v w c, dV v w ≤ d v c + d w c := fun v w c => ciSup_le fun c' => by
    rw [abs_le]; constructor <;> linarith [h4 v w c' c, h4 w v c' c]
  have uC : ∀ c c' v, dC c c' ≤ d v c + d v c' := fun c c' v => ciSup_le fun w => by
    rw [abs_le]; constructor <;> linarith [h4 w v c c', h4 w v c' c]
  let D : V ⊕ C → V ⊕ C → ℝ := fun x y => match x, y with
      | .inl v, .inl w => dV v w
      | .inl v, .inr c => d v c
      | .inr c, .inl v => d v c
      | .inr c, .inr c' => dC c c'
  have hself : ∀ x, D x x = 0 := by
    rintro (v | c) <;> simp [D, dV, dC]
  have hcomm : ∀ x y, D x y = D y x := by
    rintro (v | c) (w | c') <;> simp [D, dV, dC, abs_sub_comm]
  have htri : ∀ x y z, D x z ≤ D x y + D y z := by
    rintro (v | c) (w | c') (u | e)
    · exact ciSup_le fun c => by
        have := abs_sub_le (d v c) (d w c) (d u c); linarith [bV v w c, bV w u c]
    · have := (abs_le.1 (bV v w e)).2; show d v e ≤ dV v w + d w e; linarith
    · exact uV v u c'
    · have := (abs_le.1 (bC c' e v)).1; show d v e ≤ d v c' + dC c' e; linarith
    · have := (abs_le.1 (bV w u c)).1; show d u c ≤ d w c + dV w u; linarith
    · exact uC c e w
    · have := (abs_le.1 (bC c c' u)).2; show d u c ≤ dC c c' + d u c'; linarith
    · exact ciSup_le fun v => by
        have := abs_sub_le (d v c) (d v c') (d v e); linarith [bC c c' v, bC c' e v]
  exact ⟨{ dist := D, dist_self := hself, dist_comm := hcomm, dist_triangle := htri },
    fun v c => rfl⟩

variable [Fintype V] [Fintype C] [DecidableEq C]

/-- Number of voters who rank `c` below all of `Z`. -/
def below (rank : V → C → ℕ) (Z : Finset C) (c : C) : ℕ :=
  #{v | ∀ z ∈ Z, rank v z < rank v c}

/-- Number of voters who rank all of `Z` above all other candidates. -/
def top (rank : V → C → ℕ) (Z : Finset C) : ℕ :=
  #{v | ∀ c, c ∉ Z → ∀ z ∈ Z, rank v z < rank v c}

/-- Lemma 2 of the note, in the form that is used: a lottery on `a`, `b` has distortion at least
`1 + 2 (p q_a + (1 - p) q_b) / (1 - s)`. -/
theorem distortion_of_set (rank : V → C → ℕ) (Z : Finset C) (hZ : Z.Nonempty)
    (hs : top rank Z < Fintype.card V) (a b : C) (p D : ℝ)
    (hD : (D - 1) * ((Fintype.card V : ℝ) - top rank Z)
      ≤ 2 * (p * below rank Z a + (1 - p) * below rank Z b)) :
    DistortionAtLeast rank a b p D := by
  classical
  obtain ⟨z₀, hz₀⟩ := hZ
  let T : V → Prop := fun v => ∀ c, c ∉ Z → ∀ z ∈ Z, rank v z < rank v c
  let B : V → C → Prop := fun v c => ∀ z ∈ Z, rank v z < rank v c
  have BZ : ∀ v c, B v c → c ∉ Z := fun v c h hc => lt_irrefl _ (h c hc)
  have TB : ∀ v c, T v → c ∉ Z → B v c := fun v c h hc => h c hc
  let d : V → C → ℝ := fun v c =>
    if T v then (if c ∈ Z then 0 else 2) else (if B v c then 3 else 1)
  have dT : ∀ v c, T v → d v c = if c ∈ Z then 0 else 2 := fun v c h => by simp only [d, ite_eq_left h]
  have dN : ∀ v c, ¬ T v → d v c = if B v c then 3 else 1 := fun v c h => by
    simp only [d, ite_eq_right h]
  have h0 : ∀ v c, 0 ≤ d v c := fun v c => by
    simp only [d]; split_ifs <;> norm_num
  have h1 : ∀ v c, ¬ T v → 1 ≤ d v c := fun v c h => by
    rw [dN v c h]; split_ifs <;> norm_num
  have h2 : ∀ w c c', c ∉ Z → 2 ≤ d w c' + d w c := fun w c c' hc => by
    by_cases hw : T w
    · have := h0 w c'; rw [dT w c hw, ite_eq_right hc]; linarith
    · linarith [h1 w c hw, h1 w c' hw]
  have h4 : ∀ v w c c', d v c ≤ d v c' + d w c' + d w c := by
    intro v w c c'
    have a1 := h0 v c'; have a2 := h0 w c'; have a3 := h0 w c
    by_cases hv : T v
    · rw [dT v c hv]
      split_ifs with hc
      · linarith
      · linarith [h2 w c c' hc]
    · rw [dN v c hv]
      split_ifs with hb
      · linarith [h2 w c c' (BZ v c hb), h1 v c' hv]
      · linarith [h1 v c' hv]
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty C := ⟨z₀⟩
  obtain ⟨m, hm⟩ := exists_metric d h4
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have eT : (∑ v, if T v then (1 : ℝ) else 0) = top rank Z := by
    rw [Finset.sum_boole]; simp only [top, T]
  have eB : ∀ c, (∑ v, if B v c then (1 : ℝ) else 0) = below rank Z c := fun c => by
    rw [Finset.sum_boole]; simp only [below, B]
  have key : ∀ c, ∑ v, d v c = (Fintype.card V : ℝ) - top rank Z + 2 * below rank Z c := by
    intro c
    have : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    rw [← eT, ← eB c, Finset.mul_sum, this, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : T v
    · rw [dT v c hv, ite_eq_left hv]
      by_cases hc : c ∈ Z
      · rw [ite_eq_left hc, ite_eq_right (fun h => BZ v c h hc)]; norm_num
      · rw [ite_eq_right hc, ite_eq_left (TB v c hv hc)]; norm_num
    · rw [dN v c hv, ite_eq_right hv]; split_ifs <;> norm_num
  have hcost : ∀ c, cost m c
      = ((Fintype.card V : ℝ) - top rank Z + 2 * below rank Z c) / Fintype.card V := by
    intro c; simp only [cost, hm, key]
  have hs' : (top rank Z : ℝ) < Fintype.card V := by exact_mod_cast hs
  refine ⟨m, ?_, ?_, z₀, ?_⟩
  · intro v c c' hcc
    rw [hm, hm]
    by_cases hv : T v
    · rw [dT v c hv, dT v c' hv]
      by_cases hc : c ∈ Z
      · rw [ite_eq_left hc]; split_ifs <;> norm_num
      · have : c' ∉ Z := fun h => absurd (hv c hc c' h) (by omega)
        rw [ite_eq_right hc, ite_eq_right this]
    · rw [dN v c hv, dN v c' hv]
      by_cases hb : B v c
      · have : B v c' := fun z hz => (hb z hz).trans hcc
        rw [ite_eq_left hb, ite_eq_left this]
      · rw [ite_eq_right hb]; split_ifs <;> norm_num
  · intro c
    rw [hcost]
    have : (0 : ℝ) ≤ below rank Z c := Nat.cast_nonneg _
    exact div_pos (by linarith) hn
  · have hz : below rank Z z₀ = 0 := by
      simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v _ h => lt_irrefl _ (h z₀ hz₀)
    rw [hcost, hcost, hcost, hz, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hn.le
    push_cast
    linarith [hD]

/-- The same with fractions of voters and lower bounds only. -/
theorem distortion_of_fractions (rank : V → C → ℕ) (Z : Finset C) (hZ : Z.Nonempty)
    (hs : top rank Z < Fintype.card V) (a b : C) (p D s α β : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hD1 : 1 ≤ D) (hs' : s * Fintype.card V ≤ top rank Z)
    (ha : α * Fintype.card V ≤ below rank Z a) (hb : β * Fintype.card V ≤ below rank Z b)
    (hD : (D - 1) * (1 - s) ≤ 2 * (p * α + (1 - p) * β)) :
    DistortionAtLeast rank a b p D := by
  apply distortion_of_set rank Z hZ hs
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_left hs' (sub_nonneg.2 hD1)
  have e2 := mul_le_mul_of_nonneg_left ha hp
  have e3 := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hp1)
  have e4 := mul_le_mul_of_nonneg_right hD hn
  nlinarith

end Metric

/-! ### The election: five groups of `L` candidates, two types of voters -/

section Election

/-- Place of a group in the group order, relative to the first group. The second type uses the
order `0, 3, 1, 4, 2`. -/
def pos (t : Bool) (k : ZMod 5) : ℕ := if t then (2 * k).val else k.val

theorem pos_inj (t : Bool) : ∀ k k', pos t k = pos t k' → k = k' := by
  cases t <;> decide

theorem pos_zero (t : Bool) : pos t 0 = 0 := by cases t <;> decide

theorem pos_pos (t : Bool) : ∀ k, k ≠ 0 → 0 < pos t k := by cases t <;> decide

theorem shift_ne : ∀ h : ZMod 5, h + 1 ≠ h ∧ h + 4 ≠ h ∧ h + 3 ≠ h := by decide

/-- Among the five rotations, in how many is group `h` above group `h + k`? -/
theorem count_rot :
    ∀ h : ZMod 5, #{u : ZMod 5 | pos false (h - u) < pos false (h + 1 - u)} = 4 ∧
      #{u : ZMod 5 | pos true (h - u) < pos true (h + 1 - u)} = 3 ∧
      #{u : ZMod 5 | pos false (h - u) < pos false (h + 4 - u)} = 1 ∧
      #{u : ZMod 5 | pos true (h - u) < pos true (h + 4 - u)} = 2 ∧
      #{u : ZMod 5 | pos false (h - u) < pos false (h + 3 - u)} = 2 ∧
      #{u : ZMod 5 | pos true (h - u) < pos true (h + 3 - u)} = 4 := by
  decide

variable (N r L : ℕ) [NeZero L]

/-- Voters: a copy number (the first `r` of `N` are of the second type), the first group, the
first place inside the groups. -/
abbrev Voter := Fin N × ZMod 5 × ZMod L
/-- Candidates: group and place. -/
abbrev Cand := ZMod 5 × ZMod L

/-- The rankings. -/
def rk (v : Voter N L) (c : Cand L) : ℕ :=
  pos (decide (v.1.val < r)) (c.1 - v.2.1) * L + (c.2 - v.2.2).val

variable {N r L}

theorem rk_lt_of_pos {v : Voter N L} {c c' : Cand L}
    (h : pos (decide (v.1.val < r)) (c.1 - v.2.1) < pos (decide (v.1.val < r)) (c'.1 - v.2.1)) :
    rk N r L v c < rk N r L v c' := by
  unfold rk
  have h1 := ZMod.val_lt (c.2 - v.2.2)
  have h2 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at h2
  omega

theorem rk_lt_iff {v : Voter N L} {c c' : Cand L} (h : c.1 ≠ c'.1) :
    rk N r L v c < rk N r L v c' ↔
      pos (decide (v.1.val < r)) (c.1 - v.2.1) < pos (decide (v.1.val < r)) (c'.1 - v.2.1) := by
  refine ⟨fun hl => ?_, rk_lt_of_pos⟩
  rcases lt_trichotomy (pos (decide (v.1.val < r)) (c.1 - v.2.1))
    (pos (decide (v.1.val < r)) (c'.1 - v.2.1)) with h1 | h1 | h1
  · exact h1
  · exact absurd (sub_left_injective (pos_inj _ _ _ h1)) h
  · exact absurd (rk_lt_of_pos (r := r) h1) (by omega)

theorem rk_injective (v : Voter N L) : Function.Injective (rk N r L v) := by
  intro c c' h
  have h1 : c.1 = c'.1 := by
    by_contra hne
    rcases lt_trichotomy (pos (decide (v.1.val < r)) (c.1 - v.2.1))
      (pos (decide (v.1.val < r)) (c'.1 - v.2.1)) with h1 | h1 | h1
    · exact absurd (rk_lt_of_pos (r := r) h1) (by omega)
    · exact hne (sub_left_injective (pos_inj _ _ _ h1))
    · exact absurd (rk_lt_of_pos (r := r) h1) (by omega)
  have h2 : c.2 = c'.2 := by
    unfold rk at h
    rw [h1] at h
    have h3 : (c.2 - v.2.2).val = (c'.2 - v.2.2).val := by omega
    exact sub_left_injective (ZMod.val_injective L h3)
  exact Prod.ext h1 h2

theorem card_voter : Fintype.card (Voter N L) = N * (5 * L) := by
  simp [Voter, ZMod.card]

/-- If `Z` lies in group `h` and `c` in group `g ≠ h`, then the number of voters who rank `c` below
`Z` is determined by the group orders. -/
theorem below_group (hr : r ≤ N) {Z : Finset (Cand L)} (hZ : Z.Nonempty) {h : ZMod 5}
    (hh : ∀ z ∈ Z, z.1 = h) {c : Cand L} (hc : c.1 ≠ h) {x y : ℕ}
    (hx : #{u : ZMod 5 | pos false (h - u) < pos false (c.1 - u)} = x)
    (hy : #{u : ZMod 5 | pos true (h - u) < pos true (c.1 - u)} = y) :
    below (rk N r L) Z c = ((N - r) * x + r * y) * L := by
  have e : (univ.filter fun v : Voter N L => ∀ z ∈ Z, rk N r L v z < rk N r L v c)
      = univ.filter fun v : Voter N L =>
        pos (decide (v.1.val < r)) (h - v.2.1) < pos (decide (v.1.val < r)) (c.1 - v.2.1) := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro H
      obtain ⟨z, hz⟩ := hZ
      have := (rk_lt_iff (by rw [hh z hz]; exact hc.symm)).1 (H z hz)
      rwa [hh z hz] at this
    · intro H z hz
      apply rk_lt_of_pos
      rwa [hh z hz]
  unfold below
  rw [e, Finset.card_filter, Fintype.sum_prod_type]
  have inner : ∀ i : Fin N, (∑ q : ZMod 5 × ZMod L, (if pos (decide (i.val < r)) (h - q.1)
      < pos (decide (i.val < r)) (c.1 - q.1) then 1 else 0)) = L * (if i.val < r then y else x) := by
    intro i
    rw [Fintype.sum_prod_type]
    have : ∀ u : ZMod 5, (∑ _w : ZMod L, (if pos (decide (i.val < r)) (h - u)
        < pos (decide (i.val < r)) (c.1 - u) then 1 else 0))
        = L * (if pos (decide (i.val < r)) (h - u)
          < pos (decide (i.val < r)) (c.1 - u) then 1 else 0) := fun u => by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    refine (Finset.sum_congr rfl fun u _ => this u).trans ?_
    rw [← Finset.mul_sum, ← Finset.card_filter]
    by_cases hi : i.val < r
    · simp only [hi, decide_true, ite_true, hy]
    · simp only [hi, decide_false, ite_false, hx]
  refine (Finset.sum_congr rfl fun i _ => inner i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have c1 : #{i : Fin N | i.val < r} = r := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hr
  have c2 : #{i : Fin N | ¬ i.val < r} = N - r := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun i => i.val < r)
    rw [c1, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [c1, c2, smul_eq_mul, smul_eq_mul]
  ring

/-- A set inside one group is not on top for every voter. -/
theorem top_lt (hN : 0 < N) {Z : Finset (Cand L)} (hZ : Z.Nonempty) {h : ZMod 5}
    (hh : ∀ z ∈ Z, z.1 = h) : top (rk N r L) Z < Fintype.card (Voter N L) := by
  unfold top
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  rw [Finset.filter_ssubset]
  refine ⟨(⟨0, hN⟩, h + 1, 0), mem_univ _, fun H => ?_⟩
  obtain ⟨z, hz⟩ := hZ
  have hne : h + 1 ≠ h := (shift_ne h).1
  have h1 := H (h + 1, 0) (fun hm => hne (hh _ hm)) z hz
  have h2 := (rk_lt_iff (by rw [hh z hz]; exact hne.symm)).1 h1
  simp [pos_zero] at h2

/-- A whole group. -/
def grp (L : ℕ) [NeZero L] (h : ZMod 5) : Finset (Cand L) := univ.filter fun c => c.1 = h

theorem grp_nonempty (h : ZMod 5) : (grp L h).Nonempty := ⟨(h, 0), by simp [grp]⟩

theorem grp_fst (h : ZMod 5) : ∀ z ∈ grp L h, z.1 = h := fun z hz => by simpa [grp] using hz

/-- Every group is on top for at least a fifth of the voters. -/
theorem top_grp (h : ZMod 5) : N * L ≤ top (rk N r L) (grp L h) := by
  have : #((univ : Finset (Fin N)) ×ˢ ({h} : Finset (ZMod 5)) ×ˢ (univ : Finset (ZMod L)))
      = N * L := by simp [ZMod.card]
  rw [← this]
  apply Finset.card_le_card
  rintro ⟨i, u, w⟩ hv
  simp only [mem_product, mem_univ, mem_singleton, true_and, and_true] at hv
  simp only [mem_filter, mem_univ, true_and]
  intro c hc z hz
  apply rk_lt_of_pos
  have hc' : c.1 ≠ h := fun e => hc (by simp [grp, e])
  simp only [grp_fst h z hz, hv, sub_self, pos_zero]
  exact pos_pos _ _ (sub_ne_zero.2 hc')

/-- The predecessor of a candidate in its group. -/
def pre (c : Cand L) : Finset (Cand L) := {(c.1, c.2 - 1)}

omit [NeZero L] in
theorem pre_fst (c : Cand L) : ∀ z ∈ pre c, z.1 = c.1 := fun z hz => by
  rw [Finset.mem_singleton.1 hz]

/-- All but one `L`-th of the voters rank the predecessor above the candidate. -/
theorem below_pre (hL : 2 ≤ L) (c : Cand L) :
    N * (5 * (L - 1)) ≤ below (rk N r L) (pre c) c := by
  have : #((univ : Finset (Fin N)) ×ˢ (univ : Finset (ZMod 5)) ×ˢ (univ.erase c.2))
      = N * (5 * (L - 1)) := by simp [ZMod.card]
  rw [← this]
  apply Finset.card_le_card
  rintro ⟨i, u, w⟩ hv
  simp only [mem_product, mem_univ, mem_erase, true_and, and_true] at hv
  simp only [mem_filter, mem_univ, true_and]
  intro z hz
  rw [Finset.mem_singleton.1 hz]
  unfold rk
  have hx : c.2 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have h2 : 0 < (c.2 - w).val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero _).1 h)
  have h3 : (c.2 - 1 - w).val = (c.2 - w).val - 1 := by
    rw [show c.2 - 1 - w = (c.2 - w) - 1 by ring, ZMod.val_sub (by omega), h1]
  show pos (decide (i.val < r)) (c.1 - u) * L + (c.2 - 1 - w).val
    < pos (decide (i.val < r)) (c.1 - u) * L + (c.2 - w).val
  rw [h3]
  omega

end Election

/-! ### All pairs of candidates -/

/-- What the four metrics give, for `x = (1 + r / N) / 5`. -/
theorem all_pairs {N r L : ℕ} [NeZero L] (hN : 0 < N) (hr : r ≤ N) (hL : 2 ≤ L) (D x : ℝ)
    (hx : x = (1 + r / N) / 5) (hD1 : 1 ≤ D)
    (H0 : (D - 1) * (4 / 5) ≤ 2 * (1 - x))
    (H1 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → D - 1 ≤ 2 * (p * (1 - 1 / L) + (1 - p) * (1 - x)) ∨
      D - 1 ≤ 2 * (p * x + (1 - p) * (1 - 1 / L)))
    (H2 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → D - 1 ≤ 2 * (p * (2 * x) + (1 - p) * (1 - 1 / L)) ∨
      (D - 1) * (4 / 5) ≤ 2 * (p * (1 - x) + (1 - p) * (2 * x)))
    (a b : Cand L) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    DistortionAtLeast (rk N r L) a b p D := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn : (Fintype.card (Voter N L) : ℝ) = N * (5 * L) := by rw [card_voter]; push_cast; ring
  have hxN : 5 * N * x = N + r := by rw [hx]; field_simp
  -- lower bounds for the fractions
  have B1 : ∀ (Z : Finset (Cand L)) (h : ZMod 5) (c : Cand L), Z.Nonempty → (∀ z ∈ Z, z.1 = h) →
      c.1 = h + 1 → (1 - x) * Fintype.card (Voter N L) ≤ below (rk N r L) Z c := by
    intro Z h c hZ hh hc
    have hne : c.1 ≠ h := by rw [hc]; exact (shift_ne h).1
    rw [below_group (x := 4) (y := 3) hr hZ hh hne (by rw [hc]; exact (count_rot h).1)
      (by rw [hc]; exact (count_rot h).2.1), hn]
    push_cast [Nat.cast_sub hr]
    apply le_of_eq
    linear_combination (-(L : ℝ)) * hxN
  have B4 : ∀ (Z : Finset (Cand L)) (h : ZMod 5) (c : Cand L), Z.Nonempty → (∀ z ∈ Z, z.1 = h) →
      c.1 = h + 4 → x * Fintype.card (Voter N L) ≤ below (rk N r L) Z c := by
    intro Z h c hZ hh hc
    have hne : c.1 ≠ h := by rw [hc]; exact (shift_ne h).2.1
    rw [below_group (x := 1) (y := 2) hr hZ hh hne (by rw [hc]; exact (count_rot h).2.2.1)
      (by rw [hc]; exact (count_rot h).2.2.2.1), hn]
    push_cast [Nat.cast_sub hr]
    apply le_of_eq
    linear_combination (L : ℝ) * hxN
  have B3 : ∀ (Z : Finset (Cand L)) (h : ZMod 5) (c : Cand L), Z.Nonempty → (∀ z ∈ Z, z.1 = h) →
      c.1 = h + 3 → (2 * x) * Fintype.card (Voter N L) ≤ below (rk N r L) Z c := by
    intro Z h c hZ hh hc
    have hne : c.1 ≠ h := by rw [hc]; exact (shift_ne h).2.2
    rw [below_group (x := 2) (y := 4) hr hZ hh hne (by rw [hc]; exact (count_rot h).2.2.2.2.1)
      (by rw [hc]; exact (count_rot h).2.2.2.2.2), hn]
    push_cast [Nat.cast_sub hr]
    apply le_of_eq
    linear_combination (2 * L : ℝ) * hxN
  have BP : ∀ c : Cand L, (1 - 1 / (L : ℝ)) * Fintype.card (Voter N L)
      ≤ below (rk N r L) (pre c) c := by
    intro c
    have h1 : ((N * (5 * (L - 1)) : ℕ) : ℝ) ≤ below (rk N r L) (pre c) c := by
      exact_mod_cast below_pre hL c
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h1
    push_cast at h1
    refine le_trans (le_of_eq ?_) h1
    rw [hn]; field_simp
  have T5 : ∀ h : ZMod 5, (1 / 5 : ℝ) * Fintype.card (Voter N L)
      ≤ top (rk N r L) (grp L h) := by
    intro h
    have h1 : ((N * L : ℕ) : ℝ) ≤ top (rk N r L) (grp L h) := by exact_mod_cast top_grp h
    push_cast at h1
    rw [hn]; linarith
  have T0 : ∀ Z : Finset (Cand L), (0 : ℝ) * Fintype.card (Voter N L) ≤ top (rk N r L) Z := by
    intro Z; rw [zero_mul]; exact Nat.cast_nonneg _
  have ne : ∀ c : Cand L, (pre c).Nonempty := fun c => Finset.singleton_nonempty _
  -- the case of `b` in the group of `a`, or one or two groups after it
  have main : ∀ (a b : Cand L) (p : ℝ), 0 ≤ p → p ≤ 1 →
      (b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ b.1 = a.1 + 2) → DistortionAtLeast (rk N r L) a b p D := by
    intro a b p hp hp1 hab
    have g1 : ∀ g : ZMod 5, g = g + 4 + 1 := by decide
    have g2 : ∀ g : ZMod 5, g = g + 1 + 4 := by decide
    have g3 : ∀ g : ZMod 5, g = g + 2 + 3 := by decide
    have g4 : ∀ g : ZMod 5, g + 2 = g + 4 + 3 := by decide
    have tg := top_lt (r := r) hN (grp_nonempty (L := L) (a.1 + 4)) (grp_fst _)
    rcases hab with h | h | h
    · refine distortion_of_fractions _ (grp L (a.1 + 4)) (grp_nonempty _) tg a b p D (1 / 5)
        (1 - x) (1 - x) hp hp1 hD1 (T5 _) (B1 _ _ _ (grp_nonempty _) (grp_fst _) (g1 _))
        (B1 _ _ _ (grp_nonempty _) (grp_fst _) (by rw [h]; exact g1 _)) ?_
      linarith
    · rcases H1 p hp hp1 with h' | h'
      · refine distortion_of_fractions _ (pre a) (ne a) (top_lt hN (ne a) (pre_fst a)) a b p D 0
          (1 - 1 / L) (1 - x) hp hp1 hD1 (T0 _) (BP a) (B1 _ _ _ (ne a) (pre_fst a) h) ?_
        linarith
      · refine distortion_of_fractions _ (pre b) (ne b) (top_lt hN (ne b) (pre_fst b)) a b p D 0
          x (1 - 1 / L) hp hp1 hD1 (T0 _) (B4 _ _ _ (ne b) (pre_fst b) (by rw [h]; exact g2 _))
          (BP b) ?_
        linarith
    · rcases H2 p hp hp1 with h' | h'
      · refine distortion_of_fractions _ (pre b) (ne b) (top_lt hN (ne b) (pre_fst b)) a b p D 0
          (2 * x) (1 - 1 / L) hp hp1 hD1 (T0 _)
          (B3 _ _ _ (ne b) (pre_fst b) (by rw [h]; exact g3 _)) (BP b) ?_
        linarith
      · refine distortion_of_fractions _ (grp L (a.1 + 4)) (grp_nonempty _) tg a b p D (1 / 5)
          (1 - x) (2 * x) hp hp1 hD1 (T5 _) (B1 _ _ _ (grp_nonempty _) (grp_fst _) (g1 _))
          (B3 _ _ _ (grp_nonempty _) (grp_fst _) (by rw [h]; exact g4 _)) ?_
        linarith
  have five : ∀ g g' : ZMod 5, (g' = g ∨ g' = g + 1 ∨ g' = g + 2) ∨
      (g = g' ∨ g = g' + 1 ∨ g = g' + 2) := by decide
  rcases five a.1 b.1 with h | h
  · exact main a b p hp hp1 h
  · have := (main b a (1 - p) (by linarith) (by linarith) h).swap
    rwa [sub_sub_cancel] at this

/-! ### The theorem -/

/-- Two bounds that average, with weights `1 - x₀` and `x₀`, to a number independent of `p`. -/
theorem num_one {x₀ x l δ ε p : ℝ} (hlo : 0.28 < x₀) (hhi : x₀ < 0.29) (hδ : 0 < δ)
    (hε : 40 * δ < ε) (hl0 : 0 ≤ l) (hl : l ≤ δ) (hx1 : x ≤ x₀) (hx2 : x₀ - δ ≤ x)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    3 - 2 * x₀ * (1 - x₀) - ε - 1 ≤ 2 * (p * (1 - l) + (1 - p) * (1 - x)) ∨
      3 - 2 * x₀ * (1 - x₀) - ε - 1 ≤ 2 * (p * x + (1 - p) * (1 - l)) := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have q : 0 ≤ 1 - p := by linarith
  have e1 : p * l ≤ δ := le_trans (mul_le_of_le_one_left hl0 hp1) hl
  have e2 : (1 - p) * l ≤ δ := le_trans (mul_le_of_le_one_left hl0 (by linarith)) hl
  have e3 : p * (x₀ - x) ≤ δ :=
    le_trans (mul_le_of_le_one_left (by linarith) hp1) (by linarith)
  have e4 : 0 ≤ (1 - p) * (x₀ - x) := mul_nonneg q (by linarith)
  have d1 : 2 * (p + (1 - p) * (1 - x₀)) < 2 - 2 * x₀ * (1 - x₀) - ε + 2 * δ := by linarith
  have d2 : 2 * (p * x₀ + (1 - p)) < 2 - 2 * x₀ * (1 - x₀) - ε + 4 * δ := by linarith
  have w1 := mul_pos (show 0 < 1 - x₀ by linarith) (sub_pos.2 d1)
  have w2 := mul_pos (show 0 < x₀ by linarith) (sub_pos.2 d2)
  have w3 : x₀ * δ ≤ δ := mul_le_of_le_one_left hδ.le (by linarith)
  linarith

/-- The same for groups at distance two; here the cubic equation is used. -/
theorem num_two {x₀ x l δ ε p : ℝ} (hroot : 23 * x₀ ^ 3 - 52 * x₀ ^ 2 + 27 * x₀ - 4 = 0)
    (hlo : 0.28 < x₀) (hhi : x₀ < 0.29) (hδ : 0 < δ)
    (hε : 40 * δ < ε) (hl0 : 0 ≤ l) (hl : l ≤ δ) (hx1 : x ≤ x₀) (hx2 : x₀ - δ ≤ x)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    3 - 2 * x₀ * (1 - x₀) - ε - 1 ≤ 2 * (p * (2 * x) + (1 - p) * (1 - l)) ∨
      (3 - 2 * x₀ * (1 - x₀) - ε - 1) * (4 / 5) ≤ 2 * (p * (1 - x) + (1 - p) * (2 * x)) := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have q : 0 ≤ 1 - p := by linarith
  have e2 : (1 - p) * l ≤ δ := le_trans (mul_le_of_le_one_left hl0 (by linarith)) hl
  have e3 : p * (x₀ - x) ≤ δ :=
    le_trans (mul_le_of_le_one_left (by linarith) hp1) (by linarith)
  have e4 : 0 ≤ p * (x₀ - x) := mul_nonneg hp (by linarith)
  have e5 : (1 - p) * (x₀ - x) ≤ δ :=
    le_trans (mul_le_of_le_one_left (by linarith) (by linarith)) (by linarith)
  have d1 : 2 * (p * (2 * x₀) + (1 - p)) < 2 - 2 * x₀ * (1 - x₀) - ε + 6 * δ := by linarith
  have d2 : 2 * (p * (1 - x₀) + (1 - p) * (2 * x₀))
      < (2 - 2 * x₀ * (1 - x₀) - ε) * (4 / 5) + 4 * δ := by linarith
  -- weights that cancel `p`
  have w1 := mul_pos (show 0 < 1 - 3 * x₀ by linarith) (sub_pos.2 d1)
  have w2 := mul_pos (show 0 < 1 - 2 * x₀ by linarith) (sub_pos.2 d2)
  have w3 := mul_nonneg (show 0 ≤ 1 - 3 * x₀ by linarith) (show 0 ≤ ε - 6 * δ by linarith)
  have w4 := mul_nonneg (show 0 ≤ 1 - 2 * x₀ by linarith)
    (show 0 ≤ ε * (4 / 5) - 4 * δ by linarith)
  linarith

/-- **Theorem 1.** Let `x₀` be the root of `23 x³ - 52 x² + 27 x - 4` in `(0.28, 0.29)`. For every
`ε > 0` there is an election in which every lottery on at most two candidates has distortion at
least `3 - 2 x₀ (1 - x₀) - ε`. (`a = b` is allowed.) -/
theorem main (x₀ : ℝ) (hroot : 23 * x₀ ^ 3 - 52 * x₀ ^ 2 + 27 * x₀ - 4 = 0)
    (hlo : 0.28 < x₀) (hhi : x₀ < 0.29) (ε : ℝ) (hε : 0 < ε) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (_ : Nonempty V) (_ : Nonempty C)
      (rank : V → C → ℕ), (∀ v, Function.Injective (rank v)) ∧
      ∀ (a b : C) (p : ℝ), 0 ≤ p → p ≤ 1 →
        DistortionAtLeast rank a b p (3 - 2 * x₀ * (1 - x₀) - ε) := by
  -- it is enough to treat small `ε`
  wlog hε1 : ε ≤ 1 / 10 generalizing ε
  · obtain ⟨V, C, i1, i2, i3, i4, rank, h1, h2⟩ := this (1 / 10) (by norm_num) le_rfl
    refine ⟨V, C, i1, i2, i3, i4, rank, h1, fun a b p hp hp1 => ?_⟩
    obtain ⟨m, k1, k2, o, k3⟩ := h2 a b p hp hp1
    refine ⟨m, k1, k2, o, le_trans ?_ k3⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (k2 o).le
  obtain ⟨M, hM⟩ := exists_nat_gt (40 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMpos : 0 < M := by exact_mod_cast hM0
  have hMε : 1 / (M : ℝ) < ε / 40 := by
    rw [div_lt_div_iff₀ hM0 (by norm_num)]
    rw [div_lt_iff₀ hε] at hM
    linarith
  set δ : ℝ := 1 / (M : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  -- `r / M` approximates `5 x₀ - 1`
  set r : ℕ := ⌊(5 * x₀ - 1) * M⌋₊ with hrdef
  have ht0 : 0 ≤ (5 * x₀ - 1) * M := mul_nonneg (by linarith) hM0.le
  have hr1 : (r : ℝ) ≤ (5 * x₀ - 1) * M := Nat.floor_le ht0
  have hr2 : (5 * x₀ - 1) * M < r + 1 := Nat.lt_floor_add_one _
  have hrM : r ≤ M := by
    have : (r : ℝ) ≤ M := le_trans hr1 (by nlinarith)
    exact_mod_cast this
  set x : ℝ := (1 + r / M) / 5 with hxdef
  have hx1 : x ≤ x₀ := by
    have : (r : ℝ) / M ≤ 5 * x₀ - 1 := by rwa [div_le_iff₀ hM0]
    rw [hxdef]; linarith
  have hx2 : x₀ - δ ≤ x := by
    have : 5 * x₀ - 1 - δ ≤ (r : ℝ) / M := by
      rw [le_div_iff₀ hM0, sub_mul, hδ, one_div, inv_mul_cancel₀ hM0.ne']; linarith
    rw [hxdef]; linarith
  have : NeZero (M + 2) := ⟨by omega⟩
  have hLδ : 1 / ((M + 2 : ℕ) : ℝ) ≤ δ := by
    rw [hδ]; apply one_div_le_one_div_of_le hM0; push_cast; linarith
  have hx0' : x₀ * (1 - x₀) ≤ 0.2059 := by nlinarith
  have hx0'' : 0.2 ≤ x₀ * (1 - x₀) := by nlinarith
  refine ⟨Voter M (M + 2), Cand (M + 2), inferInstance, inferInstance, ⟨(⟨0, hMpos⟩, 0, 0)⟩,
    ⟨(0, 0)⟩, rk M r (M + 2), rk_injective, ?_⟩
  have hl0 : (0 : ℝ) ≤ 1 / ((M + 2 : ℕ) : ℝ) := by positivity
  exact all_pairs hMpos hrM (by omega) _ x hxdef (by linarith) (by linarith)
    (fun p hp hp1 => num_one hlo hhi hδ0 (by linarith) hl0 hLδ hx1 hx2 hp hp1)
    (fun p hp hp1 => num_two hroot hlo hhi hδ0 (by linarith) hl0 hLδ hx1 hx2 hp hp1)

/-- Numerical form: no rule that outputs lotteries on at most two candidates guarantees distortion
below `2.5935`. -/
theorem lower_bound_25935 :
    ∃ (V C : Type) (_ : Fintype V) (_ : Fintype C) (_ : Nonempty V) (_ : Nonempty C)
      (rank : V → C → ℕ), (∀ v, Function.Injective (rank v)) ∧
      ∀ (a b : C) (p : ℝ), 0 ≤ p → p ≤ 1 → DistortionAtLeast rank a b p 2.5935 := by
  have hcont : ContinuousOn (fun x : ℝ => 23 * x ^ 3 - 52 * x ^ 2 + 27 * x - 4)
      (Set.Icc 0.28 0.28376) := by fun_prop
  obtain ⟨x₀, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  have h3' : 23 * x₀ ^ 3 - 52 * x₀ ^ 2 + 27 * x₀ - 4 = 0 := h3
  have hlo : 0.28 < x₀ := lt_of_le_of_ne h1 (by rintro rfl; norm_num at h3')
  have hD : 2.5935 < 3 - 2 * x₀ * (1 - x₀) := by nlinarith
  obtain ⟨V, C, i1, i2, i3, i4, rank, k1, k2⟩ :=
    main x₀ h3' hlo (by linarith) (3 - 2 * x₀ * (1 - x₀) - 2.5935) (by linarith)
  refine ⟨V, C, i1, i2, i3, i4, rank, k1, fun a b p hp hp1 => ?_⟩
  have := k2 a b p hp hp1
  rwa [sub_sub_cancel] at this

end TwoCandidateDistortion

#print axioms TwoCandidateDistortion.main
#print axioms TwoCandidateDistortion.lower_bound_25935
