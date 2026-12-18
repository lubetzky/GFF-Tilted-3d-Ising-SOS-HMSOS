-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineColorEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRootEnvelope

/-! # Common sine child profiles from the prescribed local budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem item4_sineColorMass_le_of_activity
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (κ b s radius m : ℝ)
    (hb : 0 < b) (hs : 0 < s) (hr : 0 ≤ radius) (hm : 0 ≤ m)
    (h : (∑ u : sineAddressComponents i, D.sineInputActivity H R i u κ b s radius) ≤ ENNReal.ofReal m)
    (n : ℕ) (c : Fin (n + 2) → Bool) :
    (∑ u : sineAddressComponents i, ∑ l : Fin (n + 2) → JetLeg,
      if jetKernelOneStepWordColorMask c l then sineBranchDegreeWeight b s (n + 2) *
        D.sineInputChargedSlice H R i u κ s radius l else 0) ≤ m := by
  let f (u : sineAddressComponents i) (l : Fin (n + 2) → JetLeg) :=
    sineBranchDegreeWeight b s (n + 2) * D.sineInputChargedSlice H R i u κ s radius l
  have hf u l : 0 ≤ f u l :=
    mul_nonneg (by unfold sineBranchDegreeWeight; positivity)
      (D.sineInputChargedSlice_nonneg H R i u κ s radius hr l)
  have hf' u : ENNReal.ofReal (∑ l, f u l) ≤ D.sineInputActivity H R i u κ b s radius := by
    change ENNReal.ofReal (∑ l, f u l) ≤
      wickSineLabelActivity b s (fun _ => D.sineInputChargedSlice H R i u κ s radius)
    rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg b s _ hb hs
      (fun _ l => D.sineInputChargedSlice_nonneg H R i u κ s radius hr l)]
    simpa only [f, Finset.mul_sum] using
      (ENNReal.le_tsum (f := fun n => ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2) *
        ∑ l : Fin (n + 2) → JetLeg, D.sineInputChargedSlice H R i u κ s radius l)) n)
  have hle (u : sineAddressComponents i) (l : Fin (n + 2) → JetLeg) :
      (if jetKernelOneStepWordColorMask c l then f u l else 0) ≤ f u l := by
    split_ifs <;> first | exact le_rfl | exact hf u l
  apply (ENNReal.ofReal_le_ofReal_iff hm).mp
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (fun u _ =>
    Finset.sum_le_sum (fun l _ => hle u l)))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg (fun l _ => hf u l))]
  exact (Finset.sum_le_sum (fun u _ => hf' u)).trans h

private theorem item4_slopeSlice_vanishes_of_ne_two {n : ℕ} (hn : n ≠ 0)
    (w : Fin 2) (z : ℂ) (l : Fin (n + 2) → JetLeg) :
    wickSineSlopeLabelSlice w z l = 0 := by
  unfold wickSineSlopeLabelSlice
  apply ite_eq_right
  rintro ⟨e, _⟩
  have h : n + 2 = 2 := by simpa using Fintype.card_congr e
  omega

private theorem item4_labelBudget_eq_zero_of_value_zero {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) {n : ℕ} (l : Fin (n + 2) → JetLeg)
    (h : ∀ x, K.value (n + 2) l x = 0) :
    wickChildLabelBudget K κ s l = 0 := by
  simp only [wickChildLabelBudget, wickChildLabelSlice, JetKernel.rescaleJets, h, mul_zero,
    norm_zero, ENNReal.ofReal_zero, tsum_zero, ENNReal.toReal_zero]

/-- The actual three local sine inputs have only their prescribed
degrees. Each complete colour in a local address is bounded by the
dimensionless local cost, with the signed displacement already charged. -/
theorem KernelChart.item4_sineLocalColors_le_of_cost (D : KernelChart) {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p) (κ b radius M L : ℝ)
    (hb : 0 < b) (hr : 0 ≤ radius) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hRadius : radius ≤ M * infraredScale D.shell (j + 1))
    (hCost : M * D.oldUnitWeightedLocalCost b (H (Fin.last (j + 1))).1 (KernelChart.z H) ≤ L) :
    let s := infraredScale D.shell (j + 1)
    ∀ (i : Unit ⊕ Unit ⊕ Unit) (n : ℕ) (c : Fin (n + 2) → Bool),
      let a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix :=
        match i with
        | .inl u => .inl u
        | .inr (.inl u) => .inr (.inl u)
        | .inr (.inr u) => .inr (.inr (.inl u))
      (∑ u : sineAddressComponents a, ∑ l : Fin (n + 2) → JetLeg,
        if jetKernelOneStepWordColorMask c l then sineBranchDegreeWeight b s (n + 2) *
          D.sineInputChargedSlice H R a u κ s radius l else 0) ≤
          if n = (match i with | .inl _ => 2 | .inr _ => 0) then L else 0 := by
  intro s i n c a
  let R₀ : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
  let a₀ : Unit ⊕ Unit ⊕ Unit ⊕ Empty :=
    match i with
    | .inl u => .inl u
    | .inr (.inl u) => .inr (.inl u)
    | .inr (.inr u) => .inr (.inr (.inl u))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsmall := D.sineInputActivity_sum_le_of_joined H R₀ κ b radius M hb hr hM
    hRadius (fun h => h.elim)
  have hsmall' : (∑ u : sineAddressComponents a₀, D.sineInputActivity H R₀ a₀ u κ b s radius) ≤
      ENNReal.ofReal L := by
    refine (ENNReal.le_tsum (f := fun i : Unit ⊕ Unit ⊕ Unit ⊕ Empty =>
      ∑ u : sineAddressComponents i, D.sineInputActivity H R₀ i u κ b s radius) a₀).trans ?_
    refine hsmall.trans ?_
    change (∑' _i : Empty, _) + _ ≤ _
    simpa only [tsum_empty, zero_add] using ENNReal.ofReal_le_ofReal hCost
  by_cases hn : n = (match i with | .inl _ => 2 | .inr _ => 0)
  · have h := item4_sineColorMass_le_of_activity D H R₀ a₀ κ b s radius L hb hs hr hL hsmall' n c
    rw [ite_eq_left hn]
    rcases i with i | i | i <;> exact h
  · rw [ite_eq_right hn]
    have hz (u : sineAddressComponents a) (l : Fin (n + 2) → JetLeg) :
        D.sineInputChargedSlice H R a u κ s radius l = 0 := by
      rcases i with i | i | i
      · have he : n + 2 ≠ 4 := by change n ≠ 2 at hn; omega
        simp only [a, KernelChart.sineInputChargedSlice, KernelChart.sineInputSlopeComponent,
          KernelChart.sineComponentLabelBudget, Option.isSome_none, Bool.false_eq_true, ite_false,
          one_mul, KernelChart.sineInputComponent]
        apply item4_labelBudget_eq_zero_of_value_zero
        intro x
        simp only [jetLocalQuartic, JetKernel.onsite, dite_eq_right he]
      · change n ≠ 0 at hn
        simp only [a, KernelChart.sineInputChargedSlice, KernelChart.sineInputSlopeComponent,
          KernelChart.sineComponentLabelBudget, Option.isSome_some, ite_true,
          item4_slopeSlice_vanishes_of_ne_two hn, mul_zero]
      · change n ≠ 0 at hn
        rcases u with w | wa
        · have he : n + 2 ≠ 2 := by omega
          simp only [a, KernelChart.sineInputChargedSlice, KernelChart.sineInputSlopeComponent,
            KernelChart.sineComponentLabelBudget, Option.isSome_none, Bool.false_eq_true, ite_false,
            one_mul, KernelChart.sineInputComponent]
          apply item4_labelBudget_eq_zero_of_value_zero
          intro x
          simp only [jetLocalQuadratic, JetKernel.onsite, dite_eq_right he]
        · simp only [a, KernelChart.sineInputChargedSlice, KernelChart.sineInputSlopeComponent,
            KernelChart.sineComponentLabelBudget, Option.isSome_some, ite_true,
            item4_slopeSlice_vanishes_of_ne_two hn, mul_zero]
    simp only [hz, mul_zero, ite_self, Finset.sum_const_zero, le_refl]

/-- Combine the three prescribed local profiles with the common
complete-colour partition at every inherited address. The factor
sixteen bounds the finite colour count of a local degree. -/
theorem KernelChart.item4_sinePreparedColorEnvelope_of_joined
    (D : KernelChart) {j : ℕ} {I Y : Type} (U : Set Y)
    (H : Y → Hist (j + 1)) (K : I → Y → JetKernel D.p) (tag : I → Bool)
    (κ b radius M L : ℝ) (hb : 0 < b) (hr : 0 ≤ radius) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hRadius : radius ≤ M * infraredScale D.shell (j + 1))
    (hCost : ∀ y ∈ U, M * D.oldUnitWeightedLocalCost b (H y (Fin.last (j + 1))).1
      (KernelChart.z (H y)) ≤ L)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m : ℝ) (hm : 0 ≤ m)
    (hMass : (∑' i, ENNReal.ofReal (w i)) ≤ ENNReal.ofReal m)
    (hK : ∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ b (infraredScale D.shell (j + 1)) ≤
      ENNReal.ofReal (w i)) :
    let s := infraredScale D.shell (j + 1)
    let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
    let A := Unit ⊕ Unit ⊕ Unit ⊕ I
    ∃ (C : (i : A) → (n : ℕ) → (Fin (n + 2) → Bool) → ℝ) (v : A → ℝ),
      (∀ i n c, 0 ≤ C i n c) ∧ (∀ i, 0 ≤ v i) ∧
      (∀ i n, (∑ c, C i n c) ≤ v i) ∧
      (∑' i, ENNReal.ofReal (v i)) ≤ ENNReal.ofReal (m + 48 * L) ∧
      ∀ y ∈ U, ∀ i n c, (∑ u : sineAddressComponents i,
        ∑ l : Fin (n + 2) → JetLeg,
          if jetKernelOneStepWordColorMask c l then
            sineBranchDegreeWeight b s (n + 2) *
              D.sineInputChargedSlice (H y) (R y) i u κ s radius l else 0) ≤ C i n c := by
  intro s R A
  let C (i : A) (n : ℕ) (c : Fin (n + 2) → Bool) : ℝ :=
    match i with
    | .inl _ => if n = 2 then L else 0
    | .inr (.inl _) | .inr (.inr (.inl _)) => if n = 0 then L else 0
    | .inr (.inr (.inr k)) => item4ColorProfile n c * w k
  let a := 16 * L
  have ha : 0 ≤ a := mul_nonneg (by norm_num) hL
  let v : A → ℝ := Sum.elim (fun _ => a) (Sum.elim (fun _ => a) (Sum.elim (fun _ => a) w))
  have hC (i : A) (n : ℕ) (c : Fin (n + 2) → Bool) : 0 ≤ C i n c := by
    rcases i with i | i | i | i
    · by_cases hn : n = 2 <;> simp [C, hn, hL]
    · by_cases hn : n = 0 <;> simp [C, hn, hL]
    · by_cases hn : n = 0 <;> simp [C, hn, hL]
    · exact mul_nonneg (item4ColorProfile_nonneg _ _) (hw i)
  have hlocal (n d : ℕ) (hd : d ≤ 2) :
      (∑ _ : Fin (n + 2) → Bool, if n = d then L else 0) ≤ a := by
    by_cases hn : n = d
    · subst n
      rw [Finset.sum_const, Finset.card_univ, if_pos rfl, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hcard : (2 : ℝ) ^ (d + 2) ≤ 16 := by
        exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (by omega : d + 2 ≤ 4)).trans_eq (by norm_num)
      push_cast
      exact mul_le_mul_of_nonneg_right hcard hL
    · simp [hn, ha]
  refine ⟨C, v, hC, ?_, ?_, ?_, ?_⟩
  · rintro (i | i | i | i)
    · exact ha
    · exact ha
    · exact ha
    · exact hw i
  · intro i n
    rcases i with i | i | i | i
    · exact hlocal n 2 le_rfl
    · exact hlocal n 0 (by omega)
    · exact hlocal n 0 (by omega)
    · change (∑ c, item4ColorProfile n c * w i) ≤ w i
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (item4ColorProfile_sum_le n) (hw i)).trans_eq (one_mul _)
  · have hws : Summable w :=
      (ENNReal.summable_toReal (hMass.trans_lt ENNReal.ofReal_lt_top).ne).congr
        (fun i => ENNReal.toReal_ofReal (hw i))
    have hv : ∀ i, 0 ≤ v i := by
      rintro (i | i | i | i)
      · exact ha
      · exact ha
      · exact ha
      · exact hw i
    have h := item4_positiveCarry_sum w hws a 1
    simp only [one_mul] at h
    change Summable v ∧ (∑' i, v i) = 3 * a + ∑' i, w i at h
    rw [← ENNReal.ofReal_tsum_of_nonneg hv h.1, h.2, ENNReal.ofReal_add (by positivity) (tsum_nonneg hw),
      ENNReal.ofReal_tsum_of_nonneg hw hws]
    refine (add_le_add_right hMass _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 3 * a) hm]
    congr 1
    dsimp only [a]
    ring
  · intro y hy i n c
    rcases i with i | i | i | i
    · exact D.item4_sineLocalColors_le_of_cost (H y) (R y) κ b radius M L hb hr hM hL
        hRadius (hCost y hy) (.inl i) n c
    · exact D.item4_sineLocalColors_le_of_cost (H y) (R y) κ b radius M L hb hr hM hL
        hRadius (hCost y hy) (.inr (.inl i)) n c
    · exact D.item4_sineLocalColors_le_of_cost (H y) (R y) κ b radius M L hb hr hM hL
        hRadius (hCost y hy) (.inr (.inr i)) n c
    · have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      change (∑ u : Unit, ∑ l : Fin (n + 2) → JetLeg,
        if jetKernelOneStepWordColorMask c l then
          sineBranchDegreeWeight b s (n + 2) *
            D.sineInputChargedSlice (H y) (R y) (.inr (.inr (.inr i))) u κ s radius l else 0) ≤ _
      rw [Fintype.sum_unique]
      simpa only [ KernelChart.sineInputChargedSlice,
        KernelChart.sineInputSlopeComponent, KernelChart.sineComponentLabelBudget, Option.isSome_none,
        Bool.false_eq_true, ite_false, one_mul, KernelChart.sineInputComponent, R, C] using
        item4_sineOrdinaryColorMass_le_of_joined (K i y) κ b s hb hs _ (hw i) (hK y hy i) n c

end TiltedIsing.Impl.RG.Packet3
