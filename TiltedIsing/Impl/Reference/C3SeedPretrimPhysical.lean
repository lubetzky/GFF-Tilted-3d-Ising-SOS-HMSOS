-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPretrimMoment
public import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import all TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound
import Mathlib.Tactic

/-! # The normalized pretrim budget in the physical chart -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A common bound on the scaled position map pays the physical endpoint
weight, including the degree reserve for field normalization. This gives
the pretrim finiteness needed for comparison at every supplied chart
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem packet7C3NormalizedPretrim_finiteAt_of_planeMass
    (σ T κ ρ : ℝ) (hσ : 0 < σ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ η a : ℝ, 0 < η ∧ 0 < a ∧
      ∀ (G : AdaptedInfraredCutoffData), infraredScale G.shell 0 = σ →
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ T →
        ∀ (ν : (f : ℕ) → (Fin f → Bool × Bool) →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (ζ : ℂ),
        (∀ α, ν 0 α = 0) →
        (∀ f α, IsFiniteMeasure (ν f α).variation) →
        (∀ n α, ∀ᵐ x ∂(ν (n+2) α).variation, x (.inl 0) = 0) →
        ‖ζ⁻¹‖ ≤ 2 →
        (∑' f, ENNReal.ofReal (a^f) *
          ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) < ⊤ →
        ((o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).normalize ζ).FiniteAt
          η ρ σ := by
  classical
  let sampling : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨C,c₀,hC,hc₀,H⟩ := @packet7C3_sampledPretrim_normAt_le_of_endpointMass sampling
  let L := max 1 (T/σ)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let ξ := min (κ / Real.sqrt L) (c₀ * Real.sqrt σ / 4)
  have hξ : 0 < ξ := lt_min (div_pos hκ (Real.sqrt_pos.mpr hL')) (by positivity)
  let η := ξ / Real.sqrt σ
  have hη : 0 < η := div_pos hξ (Real.sqrt_pos.mpr hσ)
  let B := (2 + 48 / (c₀ * Real.sqrt σ / 2)^4) * C
  have hB : 0 < B := by dsimp only [B]; positivity
  let a := (2 * (ρ*2) * Real.sqrt σ) * B
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨η,a,hη,ha,?_⟩
  intro G hscale hnorm ν ζ hz hfin hpin hζ hMass
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  have heNorm : ‖e.toContinuousLinearMap‖ ≤ L := by
    have he : (packet7C3ScaledPhysicalPosition G).toContinuousLinearMap =
        σ • e.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      change infraredScale G.shell 0 • e x = σ • e x
      rw [hscale]
    rw [he, norm_smul, Real.norm_of_nonneg hσ.le] at hnorm
    exact ((le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hnorm)).trans (le_max_right _ _)
  have hξκ : Real.sqrt L * ξ ≤ κ := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hL')).mp (min_le_left _ _)
  have hηξ : η * Real.sqrt σ = ξ :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hσ).ne'
  let N := packet7C3OrdinaryPhysicalCoefficients G ν
  have hMarks := physicalEndpoint_finitePinned G ν hfin hpin
  have hBound := H G.shell (coefficientRgReferenceSampler_valid G 0) ξ hξ.le
    (by rw [hscale]; exact min_le_right _ _) η (ρ*2) hη (by positivity)
    (by rw [hscale, mul_assoc, hηξ]) G.shell.p 0 N (fun n α => (hMarks n α).1)
    (fun n α => (hMarks n α).2)
  rw [hscale] at hBound
  let K := o4PretrimEndpoint G N
  have hk : sampling.kernel G.shell 0 = (jetF54SamplingKernel G).kernel G.shell 0 :=
    coefficientRgReferenceSampler_kernel G 0
  have hPretrim :
      JetKernel.ofRelative G.shell.p (referencePlanar_markRelative 0
        (sampling.kernel G.shell 0) (referencePlanar_endpointMarks N)) = K := by
    rw [hk]
    rfl
  dsimp only at hBound
  rw [hPretrim] at hBound
  have hRaw : K.normAt η (ρ*2) σ < ⊤ := by
    apply lt_of_le_of_lt hBound
    have haE : ENNReal.ofReal (2*(ρ*2)*Real.sqrt σ) * ENNReal.ofReal B = ENNReal.ofReal a :=
      (ENNReal.ofReal_mul (by positivity)).symm
    change ENNReal.ofReal (2+48/η^4) * (ENNReal.ofReal (σ^(-2 : ℝ)) *
      ∑' f, (ENNReal.ofReal (2*(ρ*2)*Real.sqrt σ) * ENNReal.ofReal B)^f *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight ξ x ∂(N f α).variation) < ⊤
    rw [haE]
    let V f α := ν f (packet7C3SeedLabelEquiv G f α)
    have hWeight := referencePlanar_positionMap_degreeSum_le e ξ κ hξ.le L hL heNorm hξκ
      (ENNReal.ofReal a) V (fun α => hz _)
    have hRelabel : (∑' f, ENNReal.ofReal a ^ f *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f α).variation) =
        ∑' f, ENNReal.ofReal (a^f) *
          ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
      apply tsum_congr
      intro f
      rw [ENNReal.ofReal_pow ha.le]
      congr 1
      exact (packet7C3SeedLabelEquiv G f).sum_comp
        (fun α => ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation)
    rw [hRelabel] at hWeight
    have hTail := lt_of_le_of_lt hWeight
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass.ne))
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTail.ne))
  exact (Packet3.normalize_normAt_le_of_degree_reserve K ζ hρ.le hσ.le (by norm_num) hζ).trans_lt hRaw

end TiltedIsing.Impl.Reference
