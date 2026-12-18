-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumDatum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Summing the field-free marked-slot assignments -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

private theorem witnessEndpoint_tsum_wordProduct {X : Type*} {r : ℕ}
    (A : Fin r → X → ℝ≥0∞) :
    (∑' z : Fin r → X, ∏ i, A i (z i)) = ∏ i, ∑' t, A i t := by
  induction r with
  | zero => simp
  | succ r ih =>
    let E := Fin.consEquiv (fun _ : Fin (r + 1) => X)
    calc
      _ = ∑' p : X × (Fin r → X), A 0 p.1 * ∏ i, A i.succ (p.2 i) := by
        rw [← E.tsum_eq (fun z => ∏ i, A i (z i))]
        apply tsum_congr
        intro p
        rw [Fin.prod_univ_succ]
        rfl
      _ = _ := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private def witnessEndpoint_vacuumWordsEquiv (r : ℕ) :
    (Σ f : Fin r → ℕ, (i : Fin r) → Fin (f i + 2) → Bool) ≃
      (Fin r → Σ k : ℕ, Fin (k + 2) → Bool) where
  toFun w i := ⟨w.1 i, w.2 i⟩
  invFun z := ⟨fun i => (z i).1, fun i => (z i).2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun z => funext fun i => by
    change (⟨(z i).1, (z i).2⟩ : Σ k : ℕ, Fin (k + 2) → Bool) = z i
    cases z i
    rfl

/-- At any order the actual nonempty vacuum assignments sum below the
product of the total one-slot row budgets. Complete input degrees and
colour words constitute independent slots. Empty retained sets add no
multiplicity (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_vacuumAssignment_sum_le (r : ℕ)
    (ordinary marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ≥0∞) :
    (∑' z : SourceRGVacuumColorDatum r × {M : Finset (Fin r) // M.Nonempty},
      ∏ i, if i ∈ z.2.val then marked ⟨z.1.degree i, z.1.color i⟩
        else ordinary ⟨z.1.degree i, z.1.color i⟩) ≤
      (∑' w, (marked w + ordinary w)) ^ r := by
  let X := Σ k : ℕ, Fin (k + 2) → Bool
  let I := SourceRGVacuumColorDatum r × {M : Finset (Fin r) // M.Nonempty}
  let F (z : (Fin r → X) × Finset (Fin r)) :=
    ∏ i, if i ∈ z.2 then marked (z.1 i) else ordinary (z.1 i)
  let G := witnessEndpoint_vacuumWordsEquiv r
  let E (z : I) : (Fin r → X) × Finset (Fin r) :=
    (G ⟨z.1.degree, z.1.color⟩, z.2.val)
  have hinj : Function.Injective E := by
    intro a b h
    exact Prod.ext
      (witnessEndpoint_vacuumDegreeColor_injective r (G.injective (congrArg Prod.fst h)))
      (Subtype.ext (congrArg Prod.snd h))
  change (∑' z : I, F (E z)) ≤ _
  refine (ENNReal.tsum_comp_le_tsum_of_injective hinj F).trans_eq ?_
  rw [ENNReal.tsum_prod']
  have hsets (z : Fin r → X) :
      (∑' M : Finset (Fin r), F (z, M)) = ∏ i, (marked (z i) + ordinary (z i)) := by
    rw [tsum_fintype, Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro M _
    change (∏ i, if i ∈ M then marked (z i) else ordinary (z i)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ M),
      show Finset.univ.filter (· ∈ M) = M by ext i; simp,
      show Finset.univ.filter (· ∉ M) = Mᶜ by ext i; simp]
    rw [Finset.prod_congr rfl (fun i hi => ite_eq_left hi),
      Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_compl.mp hi))]
  simp_rw [hsets]
  rw [witnessEndpoint_tsum_wordProduct (fun (_ : Fin r) (t : X) => marked t + ordinary t)]
  simp [X]

/-- Only one word has a marked mass in the differentiated scalar sum.
At each order its position contributes one factor of the arity, and
every other slot contributes the ordinary mass (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_vacuumSingletonAssignment_sum_le (r : ℕ)
    (ordinary marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ≥0∞) :
    (∑' z : SourceRGVacuumColorDatum r × {M : Finset (Fin r) // M.card = 1},
      ∏ i, if i ∈ z.2.val then marked ⟨z.1.degree i, z.1.color i⟩
        else ordinary ⟨z.1.degree i, z.1.color i⟩) ≤
      (r : ℝ≥0∞) * ((∑' w, marked w) * (∑' w, ordinary w) ^ (r - 1)) := by
  let X := Σ k : ℕ, Fin (k + 2) → Bool
  let I := SourceRGVacuumColorDatum r × {M : Finset (Fin r) // M.card = 1}
  let root (M : {M : Finset (Fin r) // M.card = 1}) := (Finset.card_eq_one.mp M.property).choose
  have hroot (M : {M : Finset (Fin r) // M.card = 1}) : M.val = {root M} :=
    (Finset.card_eq_one.mp M.property).choose_spec
  let G := witnessEndpoint_vacuumWordsEquiv r
  let E (z : I) : Fin r × (Fin r → X) := (root z.2, G ⟨z.1.degree, z.1.color⟩)
  have hinj : Function.Injective E := by
    intro a b h
    have hr : root a.2 = root b.2 := congrArg Prod.fst h
    exact Prod.ext
      (witnessEndpoint_vacuumDegreeColor_injective r (G.injective (congrArg Prod.snd h)))
      (Subtype.ext (by rw [hroot a.2, hroot b.2, hr]))
  let F (z : Fin r × (Fin r → X)) :=
    ∏ i, if i = z.1 then marked (z.2 i) else ordinary (z.2 i)
  refine le_trans (le_of_eq ?_) ((ENNReal.tsum_comp_le_tsum_of_injective hinj F).trans_eq ?_)
  · apply tsum_congr
    intro z
    change _ = ∏ i, if i = root z.2 then marked ⟨z.1.degree i, z.1.color i⟩
      else ordinary ⟨z.1.degree i, z.1.color i⟩
    rw [hroot z.2]
    simp only [Finset.mem_singleton]
  rw [ENNReal.tsum_prod']
  have hpoint (j : Fin r) : (∑' w : Fin r → X, F (j, w)) =
      (∑' w, marked w) * (∑' w, ordinary w) ^ (r - 1) := by
    change (∑' w : Fin r → X, ∏ i, (fun k t => if k = j then marked t else ordinary t) i (w i)) = _
    rw [witnessEndpoint_tsum_wordProduct (fun (k : Fin r) (t : X) =>
      if k = j then marked t else ordinary t), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [ite_true]
    congr 1
    have he : (∏ i ∈ Finset.univ.erase j, ∑' t, if i = j then marked t else ordinary t) =
        ∏ _ ∈ Finset.univ.erase j, ∑' t, ordinary t := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  simp only [hpoint, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A common order factor and the vacuum word budgets give one absolute
series over all orders, all degrees, colours and nonempty affine
slot assignments. The one-vertex term is retained with its empty tree. -/
theorem witnessEndpoint_vacuumAllOrders_summable_of_wordMass
    (ordinary marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ)
    (ho : ∀ w, 0 ≤ ordinary w) (hm : ∀ w, 0 ≤ marked w)
    (s lam L : ℝ) (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hsmall : lam * (L / 2) < 1)
    (hmass : (∑' w, ENNReal.ofReal (marked w + ordinary w)) ≤ ENNReal.ofReal L) :
    let D (j : ℕ) := SourceRGVacuumColorDatum (j + 1) ×
      {M : Finset (Fin (j + 1)) // M.Nonempty}
    ∀ C : (Σ j, D j) → ℂ,
      (∀ (j : ℕ) (z : D j), ‖C ⟨j, z⟩‖ ≤
        (if j = 0 then s ^ 2 else s ^ 2 * lam ^ j / 2 ^ (j + 1)) *
          ∏ i, if i ∈ z.2.val then marked ⟨z.1.degree i, z.1.color i⟩
            else ordinary ⟨z.1.degree i, z.1.color i⟩) →
      Summable (fun i => ‖C i‖) := by
  intro D C hC
  let B (j : ℕ) := if j = 0 then s ^ 2 * L else s ^ 2 * (L / 2) * (lam * (L / 2)) ^ j
  have hB₀ (j : ℕ) : 0 ≤ B j := by dsimp [B]; split_ifs <;> positivity
  have hB : Summable B := by
    have hnon : 0 ≤ lam * (L / 2) := by positivity
    have hgeo := summable_geometric_of_norm_lt_one (x := lam * (L / 2))
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hnon])
    apply (summable_nat_add_iff 1).mp
    simpa only [B, Nat.add_one_ne_zero, ite_false, pow_succ (lam * (L / 2))] using
      ((hgeo.mul_right (lam * (L / 2))).mul_left (s ^ 2 * (L / 2)))
  have horder (j : ℕ) : (∑' z : D j, ENNReal.ofReal ‖C ⟨j, z⟩‖) ≤ ENNReal.ofReal (B j) := by
    let a := if j = 0 then s ^ 2 else s ^ 2 * lam ^ j / 2 ^ (j + 1)
    have ha : 0 ≤ a := by dsimp [a]; split_ifs <;> positivity
    let W (z : D j) (i : Fin (j + 1)) :=
      if i ∈ z.2.val then marked ⟨z.1.degree i, z.1.color i⟩ else ordinary ⟨z.1.degree i, z.1.color i⟩
    let P (z : D j) := ∏ i, ENNReal.ofReal (W z i)
    have hw (z : D j) (i) : 0 ≤ W z i := by dsimp [W]; split_ifs <;> first | apply hm | apply ho
    have hpoint (z : D j) : ENNReal.ofReal ‖C ⟨j, z⟩‖ ≤ ENNReal.ofReal a * P z := by
      refine (ENNReal.ofReal_le_ofReal (hC j z)).trans_eq ?_
      rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_prod_of_nonneg (fun i _ => hw z i)]
    have hP : (∑' z : D j, P z) ≤ (ENNReal.ofReal L) ^ (j + 1) := by
      have h := witnessEndpoint_vacuumAssignment_sum_le (j + 1)
        (fun w => ENNReal.ofReal (ordinary w)) (fun w => ENNReal.ofReal (marked w))
      simp only [← ENNReal.ofReal_add (hm _) (ho _)] at h
      apply le_trans _ (pow_le_pow_left' hmass _)
      refine le_of_eq ?_ |>.trans h
      apply tsum_congr
      intro z
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z.2.val <;> simp only [W, hi, ite_true, ite_false]
    have hBform : ENNReal.ofReal a * (ENNReal.ofReal L) ^ (j + 1) = ENNReal.ofReal (B j) := by
      rw [← ENNReal.ofReal_pow hL, ← ENNReal.ofReal_mul ha]
      congr 1
      by_cases hj : j = 0
      · simp [B, a, hj]
      · simp only [B, a, hj, ite_false, mul_pow lam, div_pow, pow_succ' L j, pow_succ' (2 : ℝ) j]
        ring
    calc
      _ ≤ ∑' z, ENNReal.ofReal a * P z := ENNReal.tsum_le_tsum hpoint
      _ = ENNReal.ofReal a * (∑' z, P z) := ENNReal.tsum_mul_left
      _ ≤ _ := (mul_le_mul_of_nonneg_left hP bot_le).trans_eq hBform
  have habs : (∑' i : Σ j, D j, ENNReal.ofReal ‖C i‖) < ⊤ := by
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum horder).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hB₀ hB]
    exact ENNReal.ofReal_lt_top
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal habs.ne

end TiltedIsing.Impl.Transfer
