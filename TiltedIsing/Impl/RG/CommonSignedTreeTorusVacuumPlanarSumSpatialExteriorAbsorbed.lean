-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import Mathlib.Tactic

/-! # Apply the exterior plateau on the actual two-cutoff band -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory Lozenge Transfer Weak51
open scoped Topology

/-- At an active absorbed line, the translated physical momentum
is in the outer cutoff. The exterior multiplier can be removed at
this momentum after the spatial sums have been exhausted. -/
theorem vacuumPlanarSpatial_absorbedExterior_plateau
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hF : F.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d)
    (hboundary : 2 * d < firstIntegrationBoundaryScale w)
    (hsep : 6 * d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (j a : Fin 2) (q : ℝ × ℝ) (hq : ‖q‖ < Real.pi)
    (hB : physicalTorusUVLocalCorrection (sourceFastSetup F z) O j a q ≠ 0) :
    firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2*d) (O.shell.p a + q) = 1 := by
  let k := O.shell.p a + q
  let P := sourceFastSetup F z
  have houter : adaptedInfraredCutoff O 0 q ≠ 0 := by
    intro h
    have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q = 0 := by
      by_contra! hn
      exact zero_ne_one (h.symm.trans (movingNativeChart_outer_plateau O _ _ hn))
    exact hB (by simp [physicalTorusUVLocalCorrection, h, hn])
  have hp : O.shell.p = physicalDispersionPointCoordinates P := hO.2.1
  have hx : |q.1| < Real.pi := (by simpa [Real.norm_eq_abs] using norm_fst_le q : |q.1| ≤ ‖q‖).trans_lt hq
  have hy : |q.2| < Real.pi := (by simpa [Real.norm_eq_abs] using norm_snd_le q : |q.2| ≤ ‖q‖).trans_lt hq
  have hchart : physicalTorusChartDifference k (physicalDispersionPointCoordinates P a) = q := by
    rw [← hp]
    exact physicalTorusChartDifference_add_interior_source _ _ (abs_lt.mp hx).1 (abs_lt.mp hx).2
      (abs_lt.mp hy).1 (abs_lt.mp hy).2
  have hactive : physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k (physicalDispersionPointCoordinates P a)) ≠ 0 := by
    rw [hchart, ← physicalTorusUVOuterCutoff_eq_of_physicalChart F z O hO]
    exact houter
  have hχ : physicalDispersionCutoff P k ≠ 0 := by
    have hdisj := witnessMovingCutoff_chartDisjoint F z k
    change physicalDispersionAdaptedCutoff P (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 0)) +
      physicalDispersionAdaptedCutoff P (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 1)) ≠ 0
    fin_cases a
    · rw [hdisj.resolve_left hactive, add_zero]
      exact hactive
    · rw [hdisj.resolve_right hactive, zero_add]
      exact hactive
  exact vacuumPlanarSection_external_eq_one_of_movingSupport F z w d hd hF hscale hboundary hsep k hχ

/-- With both physical flavours included, the absorbed cutoff
pulled back through the actual smeared legs converges to the
original plane site row. The fast row is unchanged. -/
theorem vacuumPlanarSpatial_movingAbsorbedExterior_tendsto_of_chart
    {C : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hF : F.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (j : Fin 2)
    (K : (a : Fin 2) → (V : Finset (ℤ × ℤ)) → V → V → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hK : ∀ a V x y, ‖K a V x y‖ ≤ M) :
    let B (a : Fin 2) := physicalTorusUVLocalCorrection (sourceFastSetup F z) O j a
    let e (a : Fin 2) (t : ℤ × ℤ) :=
      Complex.exp (Complex.I * (momentumPairing (O.shell.p a) (rgIntegerDisplacement t) : ℂ))
    let v (a : Fin 2) (t : ℤ × ℤ) := shellInverseFourierInterpolation (B a) (rgIntegerDisplacement t)
    (∀ a, Integrable (B a) (volume.prod volume)) →
    (∀ a q, B a q ≠ 0 → ‖O.shell.p a‖ + ‖q‖ < Real.pi) →
    (∀ a x, ‖v a x‖ ≤ M) →
    (∀ a x y, Tendsto
      (fun V : Finset (ℤ × ℤ) => if hx : x ∈ V then if hy : y ∈ V then
        K a V ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0) atTop (𝓝 (v a (x-y)))) →
    ∀ x y, Tendsto (fun V : Finset (ℤ × ℤ) =>
      dressedSourceFastSpatialMatrixElement F z (x-y) +
        ∑ a : Fin 2, ∑ b : V, ∑ w : V, D.externalKernel z (x-b.val) * e a b.val *
          K a V b w * (D.externalKernel z (w.val-y) * e a (-w.val))) atTop
      (𝓝 (physicalVacuumNativeLatticeRow F z O j (x-y))) := by
  intro B e v hB hsum hv hlim x y
  have hband (a : Fin 2) (q : ℝ × ℝ) (h : B a q ≠ 0) :
      |(O.shell.p a + q).1| ≤ Real.pi ∧ |(O.shell.p a + q).2| ≤ Real.pi := by
    have hn := (norm_add_le (O.shell.p a) q).trans (hsum a q h).le
    exact ⟨by simpa [Real.norm_eq_abs] using (norm_fst_le (O.shell.p a + q)).trans hn,
      by simpa [Real.norm_eq_abs] using (norm_snd_le (O.shell.p a + q)).trans hn⟩
  have hplateau (a : Fin 2) (q : ℝ × ℝ) (h : B a q ≠ 0) :
      D.externalMultiplier z (O.shell.p a + q) = 1 := by
    rw [hprofile]
    exact vacuumPlanarSpatial_absorbedExterior_plateau F z O hO D.weights C.scale C.scale_pos hF
      hscale hboundary hsep j a q ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt (hsum a q h)) h
  have h (a : Fin 2) :=
    vacuumPlanarSpatial_movingExterior_tendsto_of_plateau D z hboundary hprofile
      (O.shell.p a) (B a) (hB a) (hband a) (hplateau a) (K a) M hM (hK a) (hv a) (hlim a) x y
  exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ (fun a _ => h a))

end TiltedIsing.Impl.RG.Packet3

