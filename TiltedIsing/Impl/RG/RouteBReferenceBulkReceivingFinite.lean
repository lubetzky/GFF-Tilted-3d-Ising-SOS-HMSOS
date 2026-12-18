-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4BulkOneNorm
import TiltedIsing.Impl.Reference.W4FirstShellPretrimFinite
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra

/-! # Ordinary bulk finiteness before and after the receiving trim -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem irrelevantFlow_finiteAt_of_input [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (A : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) (κ ρ : ℝ)
    (h : (A.flowInput D H V₀ j).FiniteAt κ ρ (infraredScale D j)) :
    (A.irrelevantFlow D H V₀ j).FiniteAt κ ρ (infraredScale D j) := by
  let s := infraredScale D j
  let L := JetKernel.localize p s (H.localCoefficients j)
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt p κ ρ s (H.localCoefficients j)
  have hs : 0 ≤ s := div_nonneg D.dStar.property.le (by positivity)
  have he : (A.flowInput D H V₀ j).add (L.smul (-1)) = A.irrelevantFlow D H V₀ j := by
    apply JetKernel.ext_value
    funext n a x
    change (L.value n a x + (A.irrelevantFlow D H V₀ j).value n a x) +
      (-1 : ℂ) * L.value n a x = _
    ring
  exact he ▸ h.add (hL.smul (-1)) hs

/-- The incoming and outgoing sampled bulk bounds give both pretrim
norms and the trimmed norm at the next shell. -/
theorem routeB_bulk_integration_finiteAt_succ_of_bounds
    (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) (j : ℕ)
    (κ ρ c₁ cΓ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/96)
    (hReserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 →
      (2 * ‖ζ‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (S : JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j))
      κ (infraredScale D.shell j) c₁ cΓ)
    (hIn : (bulk D ν g j).FiniteAt κ ρ (infraredScale D.shell j))
    (hOut : (bulk D ν g (j+1)).FiniteAt κ ρ (infraredScale D.shell (j+1)))
    (hSmall : (c₁ / cΓ) * ((bulk D ν g j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let K := (sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)).integration j
      (bulk D ν g j)
    let ζ := nativeDivisor D g (j+1)
    let s := infraredScale D.shell (j+1)
    K.FiniteAt κ ρ s ∧ (K.normalize ζ).FiniteAt κ ρ s ∧
      ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κ ρ s := by
  intro sampling K ζ s
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  let z := nativeStepRatio D g
  let shells := criticalComplexShells D z true
  let line k := sourceRGShellPairing D (shells k)
  let A := sourceRGIntegration D shells
  let H := packet7C3NativeOrdinaryHistory D g
  let V₀ := packet7C3SampledOrdinarySeed D (ν g) (1 + z 0)
  let r := infraredScale D.shell j
  have hb (k : ℕ) : bulk D ν g k = A.flowInput D.shell H V₀ k := bulk_eq_flowInput_reference D ν g k
  have hV : (A.flowInput D.shell H V₀ j).FiniteAt κ ρ r := hb j ▸ hIn
  have hI := irrelevantFlow_finiteAt_of_input A D.shell H V₀ j κ ρ hV
  have hI' := irrelevantFlow_finiteAt_of_input A D.shell H V₀ (j+1) κ ρ (hb (j+1) ▸ hOut)
  let x := ((A.flowInput D.shell H V₀ j).normAt κ ρ r).toReal
  let i := ((A.irrelevantFlow D.shell H V₀ j).normAt κ ρ r).toReal
  have hx : (A.flowInput D.shell H V₀ j).normAt κ ρ r ≤ ENNReal.ofReal x :=
    (ENNReal.ofReal_toReal hV.ne).ge
  have hi : (A.irrelevantFlow D.shell H V₀ j).normAt κ ρ r ≤ ENNReal.ofReal i :=
    (ENNReal.ofReal_toReal hI.ne).ge
  have hsmall : (c₁ / cΓ) * x ≤ 1 := by
    dsimp only [x, r]
    rw [← hb j]
    exact hSmall
  letI := S.normedGroup
  letI := S.innerSpace
  have hr : 0 < r := div_pos D.shell.dStar.property (by positivity)
  have hFin (u : ℂ) (hu : ‖u - 1‖ ≤ 1/96) : (K.normalize u).FiniteAt κ ρ s := by
    have hEst := jetKernelCanonicalIntegration_oneStepEstimate line j S.left S.right κ ρ r c₁ cΓ
      (1/96) u hρ hκ.le hr hc₁ hcΓ le_rfl S.gram S.left_bound S.right_bound S.line_summable S.line_bound
    have hh := canonicalIntegration_normalize_finiteAt_half line D.shell H V₀ j κ ρ c₁ cΓ
      jetKernelOneStepSelfConstant (1/96) i x u hκ hρ (div_nonneg hc₁.le hcΓ.le) le_rfl hu
      (hReserve u hu) hEst hi hx hsmall ENNReal.toReal_nonneg
    change ((A.integration j (A.flowInput D.shell H V₀ j)).normalize u).FiniteAt κ ρ (r/2) at hh
    change ((A.integration j (bulk D ν g j)).normalize u).FiniteAt κ ρ (infraredScale D.shell (j+1))
    rw [infraredScale_succ, hb j]
    exact hh
  have hζ : ‖ζ - 1‖ ≤ 1/96 := by
    dsimp only [ζ]
    rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
    exact hz
  have hn : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  refine ⟨hn ▸ hFin 1 (by simp), hFin ζ hζ, ?_⟩
  have hN : ζ = H.normalization j := by
    rw [show ζ = nativeDivisor D g (j+1) from rfl, nativeDivisor_eq_one_add_stepRatio]
    rfl
  change (@JetKernel.trim (jetF54SamplingKernel D) _ (K.normalize ζ) D.shell (j+1)).FiniteAt κ ρ s
  rw [← coefficientRgReferenceSampler_trim D]
  rw [JetKernelIntegration.irrelevantFlow_succ] at hI'
  change (((A.integration j (A.flowInput D.shell H V₀ j)).normalize (H.normalization j)).trim
    D.shell (j+1)).FiniteAt κ ρ s at hI'
  simpa only [← hN, ← hb j] using hI'

end TiltedIsing.Impl.Reference.Packet7R1
