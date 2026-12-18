-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSource
public import TiltedIsing.Impl.RG.MovingFirstIntegrationEndpointNorm
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
import Mathlib.Tactic

/-! # The signed zero-source endpoint on the symmetric HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Filter Dimers Lozenge
open scoped ComplexConjugate ENNReal

private theorem hmsosEqualWeight_fastKernel_real
    {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c)
    (y : DressedSourceParameter A.s.val A.b) (x : ℤ × ℤ) :
    conj (A.data.covariance.kernel y x) = A.data.covariance.kernel y x := by
  let F := kasteleynMovingFastFamilyOf honeycombUnitWeights A.witness A.s A.b
    A.b_pos A.s_fast A.b_fast
  have hm (k : ℝ × ℝ) :
      movingFastCovarianceSymbol (sourceFastSetup F y) (-k) =
        conj (movingFastCovarianceSymbol (sourceFastSetup F y) k) := by
    have hcut : physicalDispersionCutoff (sourceFastSetup F y) (-k) =
        physicalDispersionCutoff (sourceFastSetup F y) k := F.physicalCutoff_even y k
    unfold movingFastCovarianceSymbol
    rw [hcut]
    have hμ : (sourceFastSetup F y).mu = kasteleynSymbol honeycombUnitWeights :=
      kasteleynMovingFastFamilyOf_mu honeycombUnitWeights A.witness A.s A.b
        A.b_pos A.s_fast A.b_fast y
    simp only [hμ, firstIntegration_symbol_conj]
    by_cases hz : kasteleynSymbol honeycombUnitWeights k = 0
    · simp [hz]
    · have hz' : conj (kasteleynSymbol honeycombUnitWeights k) ≠ 0 := by simpa using hz
      simp [hz, hz']
  rw [A.fast_rows y x]
  change conj (dressedSourceFastSpatialMatrixElement F y x) =
    dressedSourceFastSpatialMatrixElement F y x
  have h := firstIntegrationNormalizedInverse_real hm x
  have he := firstStepFamilyMoving_normalizedInverse F y x
  exact (congrArg conj he).trans (h.trans he.symm)

/-- The signed zero-source first integration of the equal-weight HMSOS
family has one spatial reserve, prefactor and decay rate. These control
the actual anchored coefficients and the ordered endpoint at the same
outer scale. The same coefficients are continuous on the moving chart
and real in position space. Packing witnesses can be selected later
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosEqualWeight_signedEndpoint_of_externalInputs
    [LinearOrder FieldOccurrence]
    (ε : ConditionalRGDegreeParameter)
    (A : HmsosEqualWeightMovingSourceClass (4 / ε.val))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ (a κ : {u : ℝ // 0 < u}) (η Cd cd : ℝ),
      0 < η ∧ 2 * κ.val * Real.sqrt A.s.val + η ≤ a.val ∧ 0 < Cd ∧ 0 < cd ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (hmsosEqualWeightFamily.slice β).betaRange),
        ∀ (Q : RGCoefficientSplitCertificate (hmsosEqualWeightFamily.slice β) β hβ () trivial)
          (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)),
        let U := movingFirstStepSignedKernel Q A.data L T 1 sites
        let δ := ENNReal.ofReal (Cd * Real.exp (-cd * Real.rpow β (2 / 5 : ℝ)))
        (∀ y, anchoredKernelNorm (U y) a ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩ ≤ δ) ∧
        (∀ y p, conditionalRGInfraredEndpointNorm ε A.s κ
          (initialEndpoint_fermiKernel (U y) p) ≤ δ) ∧
        (∀ S, Continuous fun y => U y S) ∧
        (∀ y S, conj (U y S) = U y S) := by
  let F := kasteleynMovingFastFamilyOf honeycombUnitWeights A.witness A.s A.b
    A.b_pos A.s_fast A.b_fast
  have hfast (x : ℤ × ℤ) : Continuous fun y => A.data.covariance.kernel y x := by
    simp only [A.fast_rows]
    exact F.fastFixedSpatialContinuity x
  let y₀ : DressedSourceParameter A.s.val A.b := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg A.b_pos.le A.s.property.le⟩
  have hext (y : DressedSourceParameter A.s.val A.b) :
      A.data.externalMultiplier y = A.data.externalMultiplier y₀ := by
    ext k
    rw [A.external_profile, A.external_profile]
  have hmargin : firstStepFamilyExternalCostConstant A.constants (2 * Real.exp 1 * (4 / ε.val)) *
      Real.sqrt A.constants.scale ≤ freeDimerPressure A.data.weights / 32 := by
    rw [A.weight]
    exact A.exterior_margin
  have hc : 0 ≤ 4 / ε.val := (div_pos (by norm_num) ε.property.1).le
  have hquant := firstStepFamilyCanonicalSourceCoefficients_of_smallScale_and_externalInputs
    hexistence hparity A.data (hmsosEqualWeightFamily.slice 0) y₀ _ hc hmargin hfast hext
  obtain ⟨a, κ, η, E, E₀, cd, L₀, T₀, hη, ha, hE, hE₀, hcd, hdata⟩ :=
    movingFirstStepAnchoredEndpointNorm_of_quantitativeCoefficients
      A.data (hmsosEqualWeightFamily.slice 0) ε A.s A.s_le_one hquant
  let Cd := max E E₀
  refine ⟨a, κ, η, Cd, cd, hη, ha, hE.trans_le (le_max_left _ _), hcd, ?_⟩
  filter_upwards [hdata] with β hβdata
  intro hβ Q L T sites U δ
  have hpacking y : U y = movingFirstStepSignedKernel Q A.data L₀ T₀ 1 sites y :=
    movingFirstStepSignedKernel_packing_independent Q A.data L₀ L T₀ T 1 sites y
  obtain ⟨hEnd, hAnchored, hcont⟩ := hβdata hβ () trivial Q sites
  have hrate (C : ℝ) (hC : C ≤ Cd) :
      ENNReal.ofReal (C * Real.exp (-cd * Real.rpow β (2 / 5 : ℝ))) ≤ δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  refine ⟨fun y => ?_, fun y p => ?_, fun S => ?_, fun y S => ?_⟩
  · rw [hpacking y]
    exact (hAnchored y).trans (hrate E₀ (le_max_right _ _))
  · rw [hpacking y]
    exact (hEnd y p).trans (hrate E (le_max_left _ _))
  · exact (hcont S).congr (fun y => congrFun (hpacking y).symm S)
  · apply movingFirstStepSignedKernel_real_of_kernels Q A.data y
    · exact hmsosEqualWeight_fastKernel_real A y
    · intro x
      rw [A.data.external_fourier]
      rw [show A.data.externalMultiplier y =
        firstStepFamilyPeriodicExternal honeycombUnitWeights firstParametersProfile.toFun
          (2 * A.constants.scale) from funext (A.external_profile y)]
      apply movingFirstStepExternalKernel_real honeycombUnitWeights (by positivity [A.constants.scale_pos])
      linarith [A.boundary_margin, firstIntegrationBoundaryScale_pos honeycombUnitWeights]

/-! ## Statement

The signed (U_{\beta,y}) in Lemma 5.27 [`lem:moving-first-integration`] is `U`, built from the
actual HMSOS coefficient split and the selected moving Kasteleyn class.
The degree weight is `4 / ε.val` and the outer scale is `A.s`.
The stretched-exponential prefactor and rate, and the endpoint and
anchored spatial reserves, are fixed before temperature and the
moving parameter. The two bounds and both coefficient properties
concern this same signed series. This is a specialization of the
first-integration estimates with the free-law and parity inputs.
-/

end TiltedIsing.Impl.RG
