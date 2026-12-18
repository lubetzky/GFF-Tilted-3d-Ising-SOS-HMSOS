-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # The rooted tree series with exactly one marked node

The proof of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]): "The coefficient of `t` in the connected expansion has one marked node `U`. … Root the tree there. … With a smaller `a` this and the sum
over ordinary branches cost at most `e^{v|S(U)|}` by `lem:rooted-tree`."

This file proves the combinatorial estimate behind those sentences, for general patterns `P` with
supports in `X`, ordinary activities `o` and marked activities `μ`. The marked node is recorded in the
doubled pattern type `P × Bool` (`true` = marked), with activity `λ μ` on marked copies and `o` on
ordinary ones (`markedPairActivity`). A tuple with exactly one marked slot `j` is the doubled tuple
`markedSlotTuple p j`; its tree weight is `λ` times the tree weight with the per-slot activities
`markedSlotActivity o μ p j`. Since every term of the doubled series is nonnegative, the one-marked part
is at most `λ⁻¹` times the full doubled series, which is bounded by the rooted estimate
(`firstTreePatternMarkedSeries_bound`, `firstTreePatternSeries_bound`, i.e. `lem:rooted-tree`) with root
activity `δ_o + λ δ_m`. Choosing `λ δ_m` of order one gives the marked rate `δ_m` (this is the
coefficient-of-`t` estimate of the proof of Proposition 5.46 [`prop:witness-first-integration`], in majorant form).

* `markedSlotSeries_le_of_scaling`: the one-marked series rooted at a point `x` of the marked node is at
  most `λ⁻¹ δ` once the doubled series is at most `δ` at every root;
* `markedPairActivity_rooted_le`: the rooted activity of the doubled type is at most `δ_o + λ δ_m`;
* `markedSlotSeries_le`: the composition with `firstTreePatternSeries_bound`;
* `markedSubsetSeries_le_of_scaling`, `markedSubsetSeries_le`: the same for tuples with an arbitrary set
  of marked slots weighted by `λ^{|S|}` (the absolute majorant of the marked expansion), unrooted, at
  the price of the number of points of a finite `X`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG
open scoped ENNReal BigOperators Classical

noncomputable section

variable {P X : Type*}

/-- The support of a doubled pattern: the support of the underlying pattern. -/
def markedPairSupport (support : P → Finset X) : P × Bool → Finset X := fun q => support q.1

/-- The activity of a doubled pattern: `λ μ` on the marked copy, `o` on the ordinary one. -/
def markedPairActivity (o μ : P → ℝ≥0∞) (lam : ℝ≥0∞) : P × Bool → ℝ≥0∞ :=
  fun q => if q.2 then lam * μ q.1 else o q.1

/-- The doubled tuple whose only marked slot is `j`. -/
def markedSlotTuple {r : ℕ} (p : Fin (r + 1) → P) (j : Fin (r + 1)) : Fin (r + 1) → P × Bool :=
  fun v => (p v, decide (v = j))

/-- The per-slot activities of a tuple whose only marked slot is `j`. -/
def markedSlotActivity {r : ℕ} (o μ : P → ℝ≥0∞) (p : Fin (r + 1) → P) (j : Fin (r + 1)) :
    Fin (r + 1) → ℝ≥0∞ :=
  fun v => if v = j then μ (p v) else o (p v)

/-- The doubled tuple with marked slots `S`. -/
def markedSubsetTuple {r : ℕ} (p : Fin (r + 1) → P) (S : Finset (Fin (r + 1))) :
    Fin (r + 1) → P × Bool :=
  fun v => (p v, decide (v ∈ S))

/-- The tree weight of a tuple equals the tree weight of the identity tuple with the composed supports
and activities. -/
theorem firstTreePatternTupleWeight_comp_id {Q : Type*} {r : ℕ} (support : Q → Finset X)
    (act : Q → ℝ≥0∞) (k : X → X → ℝ≥0∞) (p : Fin (r + 1) → Q) :
    firstTreePatternTupleWeight (fun v => support (p v)) (fun v => act (p v)) k id =
      firstTreePatternTupleWeight support act k p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rfl

/-- Scaling the activity of the slots in `S` by `λ` scales the tree weight by `λ^{|S|}`. -/
theorem firstTreePatternTupleWeight_id_scale_subset {r : ℕ} (support : Fin (r + 1) → Finset X)
    (act : Fin (r + 1) → ℝ≥0∞) (k : X → X → ℝ≥0∞) (lam : ℝ≥0∞) (S : Finset (Fin (r + 1))) :
    firstTreePatternTupleWeight support (fun v => if v ∈ S then lam * act v else act v) k id =
      lam ^ S.card * firstTreePatternTupleWeight support act k id := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← mul_assoc]
  congr 1
  have h (v : Fin (r + 1)) : (if v ∈ S then lam * act v else act v) =
      (if v ∈ S then lam else 1) * act v := by
    split_ifs <;> simp
  simp only [id, h, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Scaling the activity of the slot `j` by `λ` scales the tree weight by `λ`. -/
theorem firstTreePatternTupleWeight_id_scale_slot {r : ℕ} (support : Fin (r + 1) → Finset X)
    (act : Fin (r + 1) → ℝ≥0∞) (k : X → X → ℝ≥0∞) (lam : ℝ≥0∞) (j : Fin (r + 1)) :
    firstTreePatternTupleWeight support (fun v => if v = j then lam * act v else act v) k id =
      lam * firstTreePatternTupleWeight support act k id := by
  have h := firstTreePatternTupleWeight_id_scale_subset support act k lam {j}
  simp only [Finset.mem_singleton, Finset.card_singleton, pow_one] at h
  exact h

/-- The doubled tree weight of the tuple with the single marked slot `j`. -/
theorem markedSlotTuple_weight {r : ℕ} (support : P → Finset X) (o μ : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (lam : ℝ≥0∞) (p : Fin (r + 1) → P) (j : Fin (r + 1)) :
    firstTreePatternTupleWeight (markedPairSupport support) (markedPairActivity o μ lam) k
        (markedSlotTuple p j) =
      lam * firstTreePatternTupleWeight (fun v => support (p v)) (markedSlotActivity o μ p j) k id := by
  rw [← firstTreePatternTupleWeight_comp_id, ← firstTreePatternTupleWeight_id_scale_slot _ _ k lam j]
  congr 1
  funext v
  by_cases hv : v = j <;> simp [markedPairActivity, markedSlotTuple, markedSlotActivity, hv]

/-- The doubled tree weight of the tuple with marked slots `S`. -/
theorem markedSubsetTuple_weight {r : ℕ} (support : P → Finset X) (o μ : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (lam : ℝ≥0∞) (p : Fin (r + 1) → P) (S : Finset (Fin (r + 1))) :
    firstTreePatternTupleWeight (markedPairSupport support) (markedPairActivity o μ lam) k
        (markedSubsetTuple p S) =
      lam ^ S.card * firstTreePatternTupleWeight (fun v => support (p v))
        (fun v => if v ∈ S then μ (p v) else o (p v)) k id := by
  rw [← firstTreePatternTupleWeight_comp_id, ← firstTreePatternTupleWeight_id_scale_subset _ _ k lam S]
  congr 1
  funext v
  by_cases hv : v ∈ S <;> simp [markedPairActivity, markedSubsetTuple, hv]

theorem markedSlotTuple_injective {r : ℕ} :
    Function.Injective (fun q : (Fin (r + 1) → P) × Fin (r + 1) => markedSlotTuple q.1 q.2) := by
  rintro ⟨p, j⟩ ⟨p', j'⟩ h
  have h1 : p = p' := funext fun v => congrArg Prod.fst (congrFun h v)
  have h2 := congrArg Prod.snd (congrFun h j)
  simp only [markedSlotTuple, decide_true, Bool.true_eq, decide_eq_true_eq] at h2
  rw [h1, h2]

theorem markedSubsetTuple_injective {r : ℕ} :
    Function.Injective
      (fun q : (Fin (r + 1) → P) × Finset (Fin (r + 1)) => markedSubsetTuple q.1 q.2) := by
  rintro ⟨p, S⟩ ⟨p', S'⟩ h
  have h1 : p = p' := funext fun v => congrArg Prod.fst (congrFun h v)
  have h2 : S = S' := by
    ext v
    have := congrArg Prod.snd (congrFun h v)
    simpa only [markedSubsetTuple, Bool.decide_iff_dist, decide_eq_decide] using this
  rw [h1, h2]

/-- The one-marked series rooted at a point `x` of the marked node is at most `λ⁻¹ δ`, where `δ` bounds
the doubled rooted series at every root. -/
theorem markedSlotSeries_le_of_scaling (support : P → Finset X) (o μ : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (hk : ∀ a b, k a b = k b a) (x : X) (lam : ℝ≥0∞) (hlam0 : lam ≠ 0)
    (hlam : lam ≠ ⊤) (δ : ℝ≥0∞)
    (hrooted : ∀ z, firstTreePatternSeries (markedPairSupport support) (markedPairActivity o μ lam)
      k z ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r + 1) → P, ∑ j : Fin (r + 1),
      if x ∈ support (p j) then firstTreePatternTupleWeight (fun v => support (p v))
        (markedSlotActivity o μ p j) k id else 0) / ((r + 1).factorial : ℝ≥0∞)) ≤ lam⁻¹ * δ := by
  let leg : X → ℝ≥0∞ := fun z => if z = x then 1 else 0
  have hleg : (∑' z, leg z) = 1 := by simp [leg]
  have hmain := firstTreePatternMarkedSeries_bound (markedPairSupport support)
    (markedPairActivity o μ lam) k hk leg δ hrooted
  rw [hleg, mul_one] at hmain
  let g (r : ℕ) (p' : Fin (r + 1) → P × Bool) : ℝ≥0∞ :=
    firstTreePatternTupleWeight (markedPairSupport support) (markedPairActivity o μ lam) k p' *
      ∑ i, ∑ z ∈ markedPairSupport support (p' i), leg z
  have hstep (r : ℕ) : lam * (∑' p : Fin (r + 1) → P, ∑ j : Fin (r + 1),
      if x ∈ support (p j) then firstTreePatternTupleWeight (fun v => support (p v))
        (markedSlotActivity o μ p j) k id else 0) ≤ ∑' p' : Fin (r + 1) → P × Bool, g r p' := by
    rw [← ENNReal.tsum_mul_left]
    have hpt (p : Fin (r + 1) → P) (j : Fin (r + 1)) :
        lam * (if x ∈ support (p j) then firstTreePatternTupleWeight (fun v => support (p v))
          (markedSlotActivity o μ p j) k id else 0) ≤ g r (markedSlotTuple p j) := by
      split_ifs with hx
      · rw [← markedSlotTuple_weight]
        refine le_mul_of_one_le_right bot_le ?_
        calc (1 : ℝ≥0∞) = ∑ z ∈ markedPairSupport support (markedSlotTuple p j j), leg z := by
              simp [markedPairSupport, markedSlotTuple, leg, Finset.sum_ite_eq', hx]
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ z ∈ markedPairSupport support
              (markedSlotTuple p j i), leg z) (fun _ _ => bot_le) (Finset.mem_univ j)
      · simp
    calc
      _ ≤ ∑' p : Fin (r + 1) → P, ∑ j : Fin (r + 1), g r (markedSlotTuple p j) :=
          ENNReal.tsum_le_tsum fun p => by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ => hpt p j
      _ = ∑' q : (Fin (r + 1) → P) × Fin (r + 1), g r (markedSlotTuple q.1 q.2) := by
          rw [ENNReal.tsum_prod']
          simp only [tsum_fintype]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective markedSlotTuple_injective (g r)
  have hlamS : lam * (∑' r : ℕ, (∑' p : Fin (r + 1) → P, ∑ j : Fin (r + 1),
      if x ∈ support (p j) then firstTreePatternTupleWeight (fun v => support (p v))
        (markedSlotActivity o μ p j) k id else 0) / ((r + 1).factorial : ℝ≥0∞)) ≤ δ := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) hmain
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (hstep r) _
  calc _ = lam⁻¹ * (lam * (∑' r : ℕ, (∑' p : Fin (r + 1) → P, ∑ j : Fin (r + 1),
      if x ∈ support (p j) then firstTreePatternTupleWeight (fun v => support (p v))
        (markedSlotActivity o μ p j) k id else 0) / ((r + 1).factorial : ℝ≥0∞))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam0 hlam, one_mul]
    _ ≤ lam⁻¹ * δ := mul_le_mul_of_nonneg_left hlamS bot_le

/-- The rooted activity of the doubled pattern type is at most `δ_o + λ δ_m`. -/
theorem markedPairActivity_rooted_le (support : P → Finset X) (o μ : P → ℝ≥0∞) (lam u : ℝ≥0∞)
    (δo δm : ℝ≥0∞) (z : X)
    (ho : (∑' Q, if z ∈ support Q then o Q * TiltedIsing.Impl.rootedTreeExpWeight u (support Q)
      else 0) ≤ δo)
    (hm : (∑' Q, μ Q * TiltedIsing.Impl.rootedTreeExpWeight u (support Q)) ≤ δm) :
    (∑' q : P × Bool, if z ∈ markedPairSupport support q then
      markedPairActivity o μ lam q * TiltedIsing.Impl.rootedTreeExpWeight u
        (markedPairSupport support q) else 0) ≤ δo + lam * δm := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_bool, markedPairSupport, markedPairActivity, Bool.false_eq_true, ite_false,
    ite_true]
  rw [ENNReal.tsum_add]
  refine add_le_add ?_ ?_
  · refine le_trans (ENNReal.tsum_le_tsum fun Q => ?_) ho
    split_ifs <;> simp
  · calc _ ≤ ∑' Q, lam * (μ Q * TiltedIsing.Impl.rootedTreeExpWeight u (support Q)) :=
          ENNReal.tsum_le_tsum fun Q => by
            split_ifs
            · rw [mul_assoc]
            · exact bot_le
      _ = lam * ∑' Q, μ Q * TiltedIsing.Impl.rootedTreeExpWeight u (support Q) :=
          ENNReal.tsum_mul_left
      _ ≤ lam * δm := mul_le_mul_of_nonneg_left hm bot_le

/-- The one-marked series rooted at `x`, bounded through `lem:rooted-tree`: with ordinary rooted rate
`δ_o` at every root and marked rate `δ_m`, it is at most `λ⁻¹ δ'/(1 - 4Gδ'/u)`, `δ' = δ_o + λ δ_m`. -/
theorem markedSlotSeries_le [Countable X] (support : P → Finset X) (o μ : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (hk : ∀ a b, k a b = k b a) (x : X) (u : ℝ) (hu : 0 < u) (G δo δm : ℝ≥0∞)
    (hrow : ∀ a, (∑' b, k a b) ≤ G)
    (ho : ∀ z, (∑' Q, if z ∈ support Q then
      o Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support Q) else 0) ≤ δo)
    (hm : (∑' Q, μ Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support Q)) ≤ δm)
    (lam : ℝ≥0∞) (hlam0 : lam ≠ 0) (hlam : lam ≠ ⊤) :
    (∑' r : ℕ, (∑' p : Fin (r + 1) → P, ∑ j : Fin (r + 1),
      if x ∈ support (p j) then firstTreePatternTupleWeight (fun v => support (p v))
        (markedSlotActivity o μ p j) k id else 0) / ((r + 1).factorial : ℝ≥0∞)) ≤
      lam⁻¹ * ((δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u))) :=
  markedSlotSeries_le_of_scaling support o μ k hk x lam hlam0 hlam _ fun z =>
    firstTreePatternSeries_bound (markedPairSupport support) (markedPairActivity o μ lam) k u hu G
      (δo + lam * δm) hrow
      (fun z => markedPairActivity_rooted_le support o μ lam _ δo δm z (ho z) hm) z

/-- Tuples with an arbitrary set `S` of marked slots, weighted by `λ^{|S|}`, summed without a root:
at most `δ |X|` when the doubled series is at most `δ` at every root and every support is nonempty. -/
theorem markedSubsetSeries_le_of_scaling [Fintype X] (support : P → Finset X)
    (hne : ∀ Q, (support Q).Nonempty) (o μ : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (hk : ∀ a b, k a b = k b a) (lam : ℝ≥0∞) (δ : ℝ≥0∞)
    (hrooted : ∀ z, firstTreePatternSeries (markedPairSupport support) (markedPairActivity o μ lam)
      k z ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r + 1) → P, ∑ S : Finset (Fin (r + 1)),
      lam ^ S.card * firstTreePatternTupleWeight (fun v => support (p v))
        (fun v => if v ∈ S then μ (p v) else o (p v)) k id) / ((r + 1).factorial : ℝ≥0∞)) ≤
      δ * (Fintype.card X : ℝ≥0∞) := by
  let leg : X → ℝ≥0∞ := fun _ => 1
  have hleg : (∑' z, leg z) = Fintype.card X := by simp [leg]
  have hmain := firstTreePatternMarkedSeries_bound (markedPairSupport support)
    (markedPairActivity o μ lam) k hk leg δ hrooted
  rw [hleg] at hmain
  refine le_trans (ENNReal.tsum_le_tsum fun r => ENNReal.div_le_div_right ?_ _) hmain
  let g (p' : Fin (r + 1) → P × Bool) : ℝ≥0∞ :=
    firstTreePatternTupleWeight (markedPairSupport support) (markedPairActivity o μ lam) k p' *
      ∑ i, ∑ z ∈ markedPairSupport support (p' i), leg z
  have hpt (p : Fin (r + 1) → P) (S : Finset (Fin (r + 1))) :
      lam ^ S.card * firstTreePatternTupleWeight (fun v => support (p v))
        (fun v => if v ∈ S then μ (p v) else o (p v)) k id ≤ g (markedSubsetTuple p S) := by
    rw [← markedSubsetTuple_weight]
    refine le_mul_of_one_le_right bot_le ?_
    obtain ⟨z, hz⟩ := hne (p 0)
    calc (1 : ℝ≥0∞) ≤ ∑ z ∈ markedPairSupport support (markedSubsetTuple p S 0), leg z := by
          simp only [leg, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ z ∈ markedPairSupport support
          (markedSubsetTuple p S i), leg z) (fun _ _ => bot_le) (Finset.mem_univ 0)
  calc
    _ ≤ ∑' p : Fin (r + 1) → P, ∑ S : Finset (Fin (r + 1)), g (markedSubsetTuple p S) :=
        ENNReal.tsum_le_tsum fun p => Finset.sum_le_sum fun S _ => hpt p S
    _ = ∑' q : (Fin (r + 1) → P) × Finset (Fin (r + 1)), g (markedSubsetTuple q.1 q.2) := by
        rw [ENNReal.tsum_prod']
        simp only [tsum_fintype]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective markedSubsetTuple_injective _

/-- The unrooted majorant with arbitrary marked slots, through `lem:rooted-tree`. -/
theorem markedSubsetSeries_le [Fintype X] (support : P → Finset X)
    (hne : ∀ Q, (support Q).Nonempty) (o μ : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (hk : ∀ a b, k a b = k b a) (u : ℝ) (hu : 0 < u) (G δo δm : ℝ≥0∞)
    (hrow : ∀ a, (∑' b, k a b) ≤ G)
    (ho : ∀ z, (∑' Q, if z ∈ support Q then
      o Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support Q) else 0) ≤ δo)
    (hm : (∑' Q, μ Q * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support Q)) ≤ δm)
    (lam : ℝ≥0∞) :
    (∑' r : ℕ, (∑' p : Fin (r + 1) → P, ∑ S : Finset (Fin (r + 1)),
      lam ^ S.card * firstTreePatternTupleWeight (fun v => support (p v))
        (fun v => if v ∈ S then μ (p v) else o (p v)) k id) / ((r + 1).factorial : ℝ≥0∞)) ≤
      (δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u)) *
        (Fintype.card X : ℝ≥0∞) :=
  markedSubsetSeries_le_of_scaling support hne o μ k hk lam _ fun z =>
    firstTreePatternSeries_bound (markedPairSupport support) (markedPairActivity o μ lam) k u hu G
      (δo + lam * δm) hrow
      (fun z => markedPairActivity_rooted_le support o μ lam _ δo δm z (ho z) hm) z

end

end TiltedIsing.Impl.Transfer
