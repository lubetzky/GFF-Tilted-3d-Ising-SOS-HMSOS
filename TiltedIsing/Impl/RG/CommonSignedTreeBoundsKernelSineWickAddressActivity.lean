-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSplitReserve

import Mathlib.Tactic

/-! # Dimensionless child activities after paying the signed slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Dimensionless activity of a family of positive child label slices.
The field factorial is the original input degree factorial. -/
@[expose] noncomputable def wickSineLabelActivity
    (b s : ℝ) (A : (f : ℕ) → (Fin f → JetLeg) → ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ENNReal)⁻¹ * ∑ l, ENNReal.ofReal (A (n + 2) l)

/-- The actual ordinary slices reconstruct the full joined kernel mass
in dimensionless units. Summability follows from the same incoming
joined mass bound. -/
theorem wickSineLabelActivity_child_eq_joinedNormAt_of_finite {p}
    (K : JetKernel p) (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hK : wickJoinedNormAt K κ b s < ⊤) :
    wickSineLabelActivity b s (fun _ => wickChildLabelBudget K κ s) =
      wickJoinedNormAt K κ b s := by
  unfold wickSineLabelActivity wickJoinedNormAt
  apply tsum_congr
  intro n
  congr 1
  simp only [wickChildLabelBudget]
  have hs' (l : Fin (n + 2) → JetLeg) :
      ENNReal.ofReal (wickChildLabelSlice K κ s l).toReal = wickChildLabelSlice K κ s l :=
    ENNReal.ofReal_toReal (wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top K κ b s hb hs hK n l).ne
  simp_rw [hs']
  rw [wickChildLabelSlice_sum K κ s hs.le]
  unfold wickJoinedRelativeMass
  simp only [tsum_fintype (f := fun l : Fin (n + 2) → JetLeg => _)]
  apply Finset.sum_congr rfl
  intro l _
  apply tsum_congr
  intro x
  exact mul_comm _ _

/-- A slope's extra factor is paid once at its moved contracted slot.
Its two orientations cancel the quadratic degree factorial. The
dimensionless activity costs b² times the ratio of the displacement
radius to the shell scale, times the slope coefficient mass. -/
theorem wickSineLabelActivity_slope_le
    (b s radius : ℝ) (hs : 0 < s) (hr : 0 ≤ radius) (w : Fin 2) (c : ℂ) :
    wickSineLabelActivity b s (fun _ l => radius * wickSineSlopeLabelSlice w c l) ≤
      ENNReal.ofReal (b ^ 2 * (radius / s) * ‖c‖) := by
  unfold wickSineLabelActivity
  rw [tsum_eq_single 0]
  · have he (l : Fin 2 → JetLeg) : 0 ≤ wickSineSlopeLabelSlice w c l := by
      unfold wickSineSlopeLabelSlice
      split_ifs <;> positivity
    have hmass :
        (∑ l : Fin 2 → JetLeg, ENNReal.ofReal (radius * wickSineSlopeLabelSlice w c l)) ≤
          ENNReal.ofReal (radius * (2 * ‖c‖)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg hr (he l)), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (wickSineSlopeLabelSlice_sum_le 2 w c) hr)
    refine (mul_le_mul_right hmass _).trans_eq ?_
    norm_num only [zero_add, Nat.cast_ofNat, show (2 : ℝ) / 2 - 2 = -1 by norm_num,
      Real.rpow_neg_one, show Nat.factorial 2 = 2 by decide]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · intro n hn
    have hz (l : Fin (n + 2) → JetLeg) : wickSineSlopeLabelSlice w c l = 0 := by
      unfold wickSineSlopeLabelSlice
      apply if_neg
      rintro ⟨e, _⟩
      apply hn
      have ht : n + 2 = 2 := by simpa using Fintype.card_congr e
      omega
    simp [hz]

/-- The activity charged to one actual component by its ordinary label
slices or by the signed displacement of its slope. -/
@[expose] noncomputable def KernelChart.sineInputActivity
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i) (κ b s radius : ℝ) : ENNReal :=
  wickSineLabelActivity b s (fun _ l =>
    (if (D.sineInputSlopeComponent H R i u).isSome then radius else 1) *
      D.sineComponentLabelBudget H R i u κ s l)

/-- Ordinary components are charged at their actual joined mass. -/
theorem KernelChart.sineInputActivity_eq_joined_of_none
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (κ b s radius : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤)
    (hn : D.sineInputSlopeComponent H R i u = none) :
    D.sineInputActivity H R i u κ b s radius =
      wickJoinedNormAt (D.sineInputComponent H R i u) κ b s := by
  unfold KernelChart.sineInputActivity
  simp only [KernelChart.sineComponentLabelBudget, hn, Option.isSome_none, Bool.false_eq_true,
    if_false, one_mul]
  exact wickSineLabelActivity_child_eq_joinedNormAt_of_finite _ κ b s hb hs
    (D.sineInputComponent_joinedNormAt_of_none H R κ b s hs hR i u hn)

/-- A slope is charged in dimensionless units after paying one radius
factor, with the coefficient of its original occurrence. -/
theorem KernelChart.sineInputActivity_le_of_some
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (κ b s radius : ℝ) (hs : 0 < s) (hr : 0 ≤ radius)
    (wa : Fin 2 × Fin 2) (c : ℂ) (hd : D.sineInputSlopeComponent H R i u = some (wa, c)) :
    D.sineInputActivity H R i u κ b s radius ≤ ENNReal.ofReal (b ^ 2 * (radius / s) * ‖c‖) := by
  unfold KernelChart.sineInputActivity
  simp only [KernelChart.sineComponentLabelBudget, hd, Option.isSome_some, ite_true]
  exact wickSineLabelActivity_slope_le b s radius hs hr wa.1 c

/-- The activity sum of the actual incoming address components is
bounded by the joined remainder plus the local budget. The two slope
addresses remain separate throughout. The displacement radius may be
a fixed multiple of the shell scale. -/
theorem KernelChart.sineInputActivity_sum_le_of_joined
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b radius M : ℝ) (hb : 0 < b) (hr : 0 ≤ radius) (hM : 1 ≤ M) :
    let s := infraredScale D.shell (j + 1)
    let c := (H (Fin.last (j + 1))).1
    let z := KernelChart.z H
    radius ≤ M * s →
    (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
    (∑' i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents i,
      D.sineInputActivity H R i u κ b s radius) ≤
      (∑' i, wickJoinedNormAt (R.term i) κ b s) +
        ENNReal.ofReal (M * D.oldUnitWeightedLocalCost b c z) := by
  intro s c z hrad hR
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hrad' : radius / s ≤ M := (div_le_iff₀ hs).2 hrad
  let F (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :=
    ∑ u : sineAddressComponents i, D.sineInputActivity H R i u κ b s radius
  let w₄ := b ^ 4 * ‖(1 + z) ^ 2 * c.2.2‖
  let wν := b ^ 2 * ∑ w, ‖c.1 w‖
  let wo := b ^ 2 * ∑ wa : Fin 2 × Fin 2, ‖c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖
  let wk := b ^ 2 * ∑ wa : Fin 2 × Fin 2, ‖z * D.unitJet wa.1 wa.2‖
  have hnone i u (he : D.sineInputSlopeComponent H R i u = none) :
      D.sineInputActivity H R i u κ b s radius =
        wickJoinedNormAt (D.sineInputComponent H R i u) κ b s :=
    D.sineInputActivity_eq_joined_of_none H R i u κ b s radius hb hs hR he
  have hslope i u wa v (he : D.sineInputSlopeComponent H R i u = some (wa, v)) :
      D.sineInputActivity H R i u κ b s radius ≤ ENNReal.ofReal (M * (b ^ 2 * ‖v‖)) := by
    refine (D.sineInputActivity_le_of_some H R i u κ b s radius hs hr wa v he).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (radius / s) * (b ^ 2 * ‖v‖) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hrad' (by positivity)
  have hq : F (.inl ()) ≤ ENNReal.ofReal (M * w₄) := by
    change (∑ u : Unit, D.sineInputActivity H R (.inl ()) u κ b s radius) ≤ _
    rw [Fintype.sum_unique]
    change D.sineInputActivity H R (.inl ()) () κ b s radius ≤ _
    rw [hnone (.inl ()) () rfl]
    exact (wickJoinedNormAt_jetLocalQuartic_le _ _ κ b s hs).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hM))
  have hzK : F (.inr (.inl ())) ≤ ENNReal.ofReal (M * wk) := by
    change (∑ u : Fin 2 × Fin 2, D.sineInputActivity H R (.inr (.inl ())) u κ b s radius) ≤ _
    dsimp only [wk]
    rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun v _ => by positivity)]
    apply Finset.sum_le_sum
    intro wa _
    simpa only [norm_neg] using hslope (.inr (.inl ())) wa wa (-(z * D.unitJet wa.1 wa.2)) rfl
  have hlocal : F (.inr (.inr (.inl ()))) ≤ ENNReal.ofReal (M * wν) + ENNReal.ofReal (M * wo) := by
    change (∑ u : Fin 2 ⊕ (Fin 2 × Fin 2), D.sineInputActivity H R (.inr (.inr (.inl ()))) u κ b s radius) ≤ _
    rw [Fintype.sum_sum_type]
    apply add_le_add
    · dsimp only [wν]
      rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun v _ => by positivity)]
      apply Finset.sum_le_sum
      intro w _
      rw [hnone (.inr (.inr (.inl ()))) (.inl w) rfl]
      exact (wickJoinedNormAt_jetLocalMass_le D.p w (c.1 w) κ b s hs).trans
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hM))
    · dsimp only [wo]
      rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun v _ => by positivity)]
      apply Finset.sum_le_sum
      intro wa _
      exact hslope (.inr (.inr (.inl ()))) (.inr wa) wa (c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2) rfl
  have hrem i : F (.inr (.inr (.inr i))) = wickJoinedNormAt (R.term i) κ b s := by
    change (∑ u : Unit, D.sineInputActivity H R (.inr (.inr (.inr i))) u κ b s radius) = _
    rw [Fintype.sum_unique]
    change D.sineInputActivity H R (.inr (.inr (.inr i))) () κ b s radius = _
    rw [hnone (.inr (.inr (.inr i))) () rfl]
    rfl
  have he : (∑' i, F i) =
      F (.inl ()) + (F (.inr (.inl ())) + (F (.inr (.inr (.inl ()))) +
        ∑' i, wickJoinedNormAt (R.term i) κ b s)) := by
    simp only [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype (f := fun u : Unit => _),
      Fintype.sum_unique, hrem]
  change (∑' i, F i) ≤ _
  rw [he]
  refine (add_le_add hq (add_le_add hzK (add_le_add hlocal le_rfl))).trans_eq ?_
  rw [show D.oldUnitWeightedLocalCost b c z = w₄ + wk + (wν + wo) by
    simp only [KernelChart.oldUnitWeightedLocalCost, w₄, wk, wν, wo, Finset.sum_add_distrib, mul_add]
    ac_rfl]
  have hn₄ : 0 ≤ M * w₄ := by dsimp only [w₄]; positivity
  have hnk : 0 ≤ M * wk := by dsimp only [wk]; positivity
  have hnν : 0 ≤ M * wν := by dsimp only [wν]; positivity
  have hno : 0 ≤ M * wo := by dsimp only [wo]; positivity
  rw [mul_add, mul_add, mul_add, ENNReal.ofReal_add (add_nonneg hn₄ hnk) (add_nonneg hnν hno),
    ENNReal.ofReal_add hn₄ hnk, ENNReal.ofReal_add hnν hno]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
