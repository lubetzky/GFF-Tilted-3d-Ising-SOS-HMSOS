-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingExternalBudgets
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatSelection
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatRows

/-! # Actual degree costs of the moving external support tree

An interior selected column gains a factor of the cutoff scale,
whereas every residual column uses at most three shifted rows
(Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers
open scoped Classical

/-- The external norm on the reserved exponent is at most the norm
on the full class exponent. -/
theorem torusFirstTrees_weightedRow_mono
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] {a b : ℝ} (hab : a ≤ b)
    (f : HexCoord ⧸ Γ → ℂ) :
    firstStepTorusWeightedNorm Γ a f ≤ firstStepTorusWeightedNorm Γ b f := by
  unfold firstStepTorusWeightedNorm
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) (norm_nonneg _)

/-- The actual moving exterior row has the class mass on white slots,
the scale-improved mass on interior black slots, and the stencil
mass on the remaining black slots. -/
theorem torusFirstTrees_movingPatchExternalRow_mass_le_of_class
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    {q : ℝ} (hq : q ≤ C.externalExponent) (x : FirstTreePatchLabel n) :
    let Γ := torusFirstStepModePeriodLattice T
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let A v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T K.weights y)
    firstStepTorusWeightedNorm Γ q
      (torusFirstTreesMovingPatchExternalRow ST A y (K.externalMultiplier p) x) ≤
        if x.2 then C.externalMass else
        if (S x.1.1).patch x.1.2 = none then C.externalMass else
        if (S x.1.1).IsWhiteInterior x.1.2 then C.externalMass * C.scale
        else 3 * Real.exp C.externalExponent * C.externalMass := by
  classical
  intro Γ ST A
  let v := x.1.1
  let j := x.1.2
  let M := torusFirstStepModeQuotientEquiv T
  let f := torusFirstStepMovingPeriodicRow T y (K.externalMultiplier p)
  have hmass := (torusFirstTrees_moving_weightedRows_le T y F K p hfast hsmall hprofile).2
  refine (torusFirstTrees_weightedRow_mono Γ hq _).trans ?_
  by_cases hx : x.2 = true
  · have hrow : torusFirstTreesMovingPatchExternalRow ST A y (K.externalMultiplier p) x = f := by
      funext i
      simp only [torusFirstTreesMovingPatchExternalRow, hx, ite_true, f]
    rw [hrow, ite_eq_left hx]
    exact hmass
  have hx' := Bool.eq_false_iff.mpr hx
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  let z := torusFirstTreesFatColumnCentre (ST v) j
  have hp : (ST v).patch j = (S v).patch j := rfl
  by_cases hn : (S v).patch j = none
  · have hn' : (ST v).patch j = none := hp.trans hn
    have hrow : torusFirstTreesMovingPatchExternalRow ST A y (K.externalMultiplier p) x = f := by
      funext u
      simp only [torusFirstTreesMovingPatchExternalRow, hx', Bool.false_eq_true, ite_false]
      change (∑ i, A v i j * f (u + M z - M ((ST v).black i).val.1)) = f u
      rw [Finset.sum_eq_single j]
      · have hz : z = ((ST v).black j).val.1 := ite_eq_left hn'
        simp [A, rgTorusPatchMatrix, hn', hz]
      · intro i _ hi
        by_cases hNone : (ST v).patch i = none
        · simp [A, rgTorusPatchMatrix, hNone, hi]
        · simp [A, rgTorusPatchMatrix, hNone, Ne.symm hNone, hn']
      · simp
    rw [hrow, ite_eq_right hx, ite_eq_left hn]
    exact hmass
  have hnorm : firstStepTorusWeightedNorm Γ C.externalExponent
      (torusFirstTreesMovingPatchExternalRow ST A y (K.externalMultiplier p) x) =
    firstStepTorusWeightedNorm Γ C.externalExponent (fun u =>
      ∑ i, A v i j * (torusFirstStepModeGauge y * f (u + M z - M ((ST v).black i).val.1))) := by
    unfold firstStepTorusWeightedNorm
    apply Finset.sum_congr rfl
    intro u _
    simp only [torusFirstTreesMovingPatchExternalRow, hx', Bool.false_eq_true, ite_false, f, z, M, v, j]
    have heq : (∑ i, A v i j * (torusFirstStepModeGauge y * f (u + M z - M ((ST v).black i).val.1))) =
        torusFirstStepModeGauge y *
          ∑ i, A v i j * f (u + M z - M ((ST v).black i).val.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq, norm_mul, hg, one_mul]
  rw [hnorm]
  rw [ite_eq_right hx, ite_eq_right hn]
  by_cases hi : (S v).IsWhiteInterior j
  · rw [ite_eq_left hi]
    obtain ⟨hp, hslots⟩ := torusFirstTrees_movingFatSelection_interior T (a v) (b v) (P v)
      (S v) (hB v) (hW v) j hi
    have hz : z = ((ST v).white j).val.1 := ite_eq_right hp
    have hbase : (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
        (torusFirstStepModeCoordinates (honeycombOffset 2))) = 0 := by
      rw [show torusFirstStepModeCoordinates (honeycombOffset 2) = (0 : HexCoord) from rfl, map_zero]
    rw [hz]
    simpa only [hbase, sub_zero] using
      torusFirstTrees_movingFatInteriorExternal_mass_le_of_profile (ST v) y hy₀ hy₁ hy₂ j
        hp hslots K p hsmall hprofile
  · rw [ite_eq_right hi]
    have hy (i : Fin 3) : ‖y i‖ = 1 := by
      fin_cases i
      · simp [hy₀]
      · exact hy₁
      · exact hy₂
    exact (torusFirstTrees_movingFatPatchColumn_weightedMass_le (ST v) K.weights y hy j
      (K.externalMultiplier p) C.externalExponent C.externalExponent_pos.le).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))

end TiltedIsing.Impl.RG
