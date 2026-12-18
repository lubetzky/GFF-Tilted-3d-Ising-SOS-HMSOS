-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MatchedAssembly
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
public import TiltedIsing.Impl.RG.FirstStepFamilyMovingSupport
import TiltedIsing.Impl.RG.CoefficientRgScaledDressedSymbol
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial
import Mathlib.Tactic

/-! # Common jets across full-scale C3 moving charts

§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]. The constants use only the common
support bound and the bare Kasteleyn Gevrey estimate. The chart
equalities identify the moving dispersion and the adaptation.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell
open scoped ContDiff

/-- Uniform momentum data for the fixed correction on the actual moving
Kasteleyn charts. The positive smallness threshold, inverse bound and
jets precede the weights, witnesses and moving parameters. -/
theorem movingC3Correction_physicalJets_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ I M S A R E Q : ℝ,
      0 < I ∧ 0 < M ∧ 0 < S ∧ 0 < A ∧ 0 < R ∧ 0 < E ∧ 0 < Q ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart.D = kasteleynBareDispersion w →
        F.source.chart.chi = unitProfile →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          ‖O.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖O.A.toContinuousLinearMap‖ ≤ M ∧
          (∀ n q, ‖iteratedFDeriv ℝ (n+2) O.shell.D q‖ ≤
            E * (Q / O.shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2) ∧
          ∀ ν, ShellRescaledGevreyJets (movingNativeCorrectionSymbol O ν)
            (infraredScale O.shell 0) A R := by
  let I := 8 * B
  let M := 2 * B
  let T := min 1 (Real.pi / (8 * I))
  have hI : 0 < I := by dsimp [I]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : 0 < T := lt_min one_pos (div_pos Real.pi_pos (by positivity))
  let Index := {i : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    i.2.1.source.chart.D = kasteleynBareDispersion i.1 ∧
    i.2.1.source.chart.chi = unitProfile ∧
    firstStepFamilyMovingSupportConstant i.2.1.source ≤ B ∧ i.2.1.s₀.val ≤ T ∧
    S2PhysicalChart i.2.1 i.2.2.1 i.2.2.2}
  let P (i : Index) := sourceFastSetup i.val.2.1 i.val.2.2.1
  let D (i : Index) := i.val.2.2.2
  have hPhysical (i : Index) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (D i) :=
    i.property.2.2.2.2
  have hchart (i : Index) : (D i).A =
      dressedSourceAdaptedCoordinateEquiv i.val.2.1.toSmall i.val.2.2.1 := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [(hPhysical i).2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup i.val.2.1.toSmall.toSourceFamily
          (i.val.2.1.toSmall.sourceParameter i.val.2.2.1)) q =
      dressedSourceAdaptedCoordinateMap i.val.2.1.toSmall i.val.2.2.1 q
    rw [show i.val.2.1.toSmall.sourceParameter i.val.2.2.1 = i.val.2.2.1 from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hmatrix (i : Index) : (dressedSourceChartControl i.val.2.1.source).matrixBound ≤ B :=
    (le_add_of_nonneg_right (dressedSourcePointEstimate i.val.2.1.source).pointBound_pos.le).trans
      i.property.2.2.1
  have hforward (i : Index) : ‖(D i).A.toContinuousLinearMap‖ ≤ M := by
    rw [hchart i]
    exact (i.val.2.1.toSmall.adaptedCoordinateEquiv_norm_le i.val.2.2.1).trans
      (mul_le_mul_of_nonneg_left (hmatrix i) (by norm_num))
  have hinverse (i : Index) : ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [hchart i]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le _ _).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl i.val.2.1.source).matrixBound) ≤ 8 * B
    linarith only [hmatrix i]
  have hprofile (i : Index) : (P i).chi = unitProfile := i.property.2.1
  have hbare (i : Index) : (P i).mu = kasteleynSymbol i.val.1 := by
    funext q
    change i.val.2.1.source.chart.D.μ (physicalPlaneToComplex q) = _
    rw [i.property.1]
    exact kasteleynBareDispersion_plane i.val.1 q
  have hsmall (i : Index) : (P i).s0.val ≤ 1 ∧ 4 * I * (P i).s0.val < Real.pi := by
    have ht : (P i).s0.val ≤ Real.pi / (8 * I) :=
      i.property.2.2.2.1.trans (min_le_right _ _)
    refine ⟨i.property.2.2.2.1.trans (min_le_left _ _), ?_⟩
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * I)).mp ht, Real.pi_pos]
  have hparam (i : Index) : physicalChartParameterNorm (P i).y ≤ (P i).s0.val := by
    change physicalChartParameterNorm i.val.2.2.1.val ≤ i.val.2.1.s₀.val
    exact i.val.2.2.1.property.trans
      (mul_le_of_le_one_left i.val.2.1.s₀.property.le
        (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  obtain ⟨Bμ, Rμ, hBμ, hRμ, jets⟩ := kasteleynSymbol_gevrey_uniform
  obtain ⟨E, Q, hE, hQ, hjets⟩ := coefficientRgDressedSymbol_scaledHigherDerivatives P
    unitProfile TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
    (fun q hq => by
      unfold unitProfile
      apply theta_zero width_pos width_le_half_pi
      unfold width
      nlinarith [mul_le_mul_of_nonneg_left hq.le (show 0 ≤ Real.pi / 3 by positivity)]) hprofile (fun i => (D i).A)
    hM hI hBμ hRμ hforward hinverse
    (fun i => i.val.2.1.source.bareMomentumGevreyTwo.1)
    (fun i n q => by rw [hbare i]; exact jets i.val.1 n q)
    (fun i q => ((hPhysical i).2.2.2.2.1 q).symm) hsmall hparam
  have hDisp (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n+2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 := by
    rw [funext (hPhysical i).2.2.1, (hPhysical i).1]
    exact hjets i n q
  obtain ⟨S, A, R, hS, hA, hR, hscaled⟩ :=
    movingNativeCorrection_uniformJets_of_scaledHigherDerivatives D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
      (fun i => (funext (hPhysical i).2.2.2.2.2).trans (hprofile i))
      hM hI hE hQ hforward hinverse hDisp
  refine ⟨I, M, min T S, A, R, E, Q, hI, hM, lt_min hT hS, hA, hR, hE, hQ, ?_⟩
  intro w F hw hχ hsupport hs z O hO
  let i : Index := ⟨⟨w, F, z, O⟩, hw, hχ, hsupport, hs.trans (min_le_left _ _), hO⟩
  have hscale : (D i).shell.dStar.val ≤ S := by
    change O.shell.dStar.val ≤ S
    rw [hO.1]
    exact hs.trans (min_le_right _ _)
  exact ⟨hinverse i, hforward i, hDisp i, hscaled i hscale⟩

end TiltedIsing.Impl.RG.Packet3

