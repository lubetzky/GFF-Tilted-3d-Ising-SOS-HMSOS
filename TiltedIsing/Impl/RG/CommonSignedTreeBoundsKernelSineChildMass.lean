-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAnchors
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler

import Mathlib.Tactic

/-! # The grouped coefficient of a pinned sine child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- The relative coordinates of the center of an oriented sine leaf,
at one fixed complete label word. -/
@[expose] def sineChildCenter (l : Fin 2 → JetLeg) (pivot : Fin 2) :
    {y : Fin 2 → JetLeg × Pt // (y pivot).2 = 0} :=
  ⟨fun i => (l i, 0), rfl⟩

/-- The centered coefficient carries the exterior and moving-slot
signs. The signed site weights are used in the covariance instead. -/
@[expose] noncomputable def sineChildCenteredCoefficient
    (l : Fin 2 → JetLeg) (pivot : Fin 2) (π : Equiv.Perm (Fin 2))
    (moveBlack : Bool) (c : ℂ) : {y : Fin 2 → JetLeg × Pt // (y pivot).2 = 0} → ℂ :=
  fun y => if y = sineChildCenter l pivot then
    c * (Equiv.Perm.sign π : ℂ) * (if moveBlack then -Complex.I else Complex.I) else 0

/-- A matched, masked sine child in the actual rescaled Wick input has
zero jet order. Its coefficient is the centered coefficient times the
signed displacement weight, in either occurrence ordering. -/
theorem sineSlope_rescaleJets_value_at_wickSite (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
    (hπ : l ∘ π = jetQuadraticWord w JetMultiIndex.zero) (moveBlack b : Bool)
    (hx : x (π (if moveBlack then 0 else 1)) =
      sineWickSite (some a) (x (π (if moveBlack then 1 else 0))) b)
    (s : ℝ) (c : ℂ) :
    let pivot := π (if moveBlack then 1 else 0)
    (((sineSlope p w a).smul c).rescaleJets s).value 2 l x =
      sineChildCenteredCoefficient l pivot π moveBlack c (sineChildCenter l pivot) *
        (sineWickWeight (some a) b : ℂ) := by
  intro pivot
  have hz : jetWordOrder l = 0 := by
    unfold jetWordOrder
    rw [← Equiv.sum_comp π (fun i => (l i).2.order)]
    change (∑ i, ((l ∘ π) i).2.order) = 0
    rw [hπ]
    simp [jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.order]
  simp only [JetKernel.rescaleJets, JetKernel.smul, hz, pow_zero, one_mul,
    sineChildCenteredCoefficient, ite_true]
  rw [sineSlope_value_at_wickSite p w a l x π hπ moveBlack b hx]
  simp only [mul_assoc]

/-- The absolute position mass supplied to the weighted Wick theorem
is exactly the slope coefficient norm at a fixed complete label.
The collapsed relative positions contribute a spatial factor of one. -/
theorem sineChildCenteredCoefficient_spatialMass (l : Fin 2 → JetLeg) (pivot : Fin 2)
    (π : Equiv.Perm (Fin 2)) (moveBlack : Bool) (c : ℂ) (κ s : ℝ) (hs : 0 ≤ s) :
    let A (y : {y : Fin 2 → JetLeg × Pt // (y pivot).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun i => (y.val i).2))) *
        ‖sineChildCenteredCoefficient l pivot π moveBlack c y‖
    Summable A ∧ (∑' y, A y) = ‖c‖ := by
  classical
  intro A
  let y₀ := sineChildCenter l pivot
  have h0 : wickSpatialLength (wickSpatialSites s (fun i => (y₀.val i).2)) = 0 := by
    rw [wickSpatialLength_sites_eq_of_degree_le_four (by decide) s hs]
    simp [y₀, sineChildCenter, jetPositionDiameter, rgIntegerDisplacement]
  have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hi : ‖(if moveBlack then -Complex.I else Complex.I)‖ = 1 := by
    cases moveBlack <;> simp
  have he (y) : A y = if y = y₀ then ‖c‖ else 0 := by
    by_cases hy : y = y₀
    · subst y
      unfold A sineChildCenteredCoefficient
      rw [ite_eq_left (show y₀ = sineChildCenter l pivot from rfl), h0,
        mul_zero, Real.exp_zero, one_mul, norm_mul, norm_mul, hsign, hi, mul_one, mul_one,
        ite_eq_left rfl]
    · simp [A, sineChildCenteredCoefficient, show y ≠ sineChildCenter l pivot from hy, hy]
  have hf : HasSum A ‖c‖ := by
    apply (hasSum_ite_eq y₀ ‖c‖).congr_fun
    intro y
    by_cases hy : y = y₀ <;> simpa [hy] using he y
  exact ⟨hf.summable, hf.tsum_eq⟩

end TiltedIsing.Impl.RG.Packet3
