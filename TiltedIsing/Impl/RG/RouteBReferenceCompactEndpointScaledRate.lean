-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactEndpointFixedRate
public import TiltedIsing.Impl.RG.RouteBScaledSamplingCaps

/-! # Both source orders at the scaled endpoint rate -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- Both initial source orders admit the same scaled sampling rate. -/
theorem routeBSelected_initialSourceMass_of_compactUV_of_scaledRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    {lo hi : ℝ} (hlo : 0 < lo) (hs1 : s.val / 2 ≤ 1) :
    ∀ (η : ℝ), 0 < η →
    2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose →
    2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose →
    2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose →
    2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose →
    2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose →
    ∀ (u : ℝ), 0 < u →
    24*u ≤ min jetCircularSampling_row_bound.choose_spec.choose
      (η / Real.sqrt (max 1 (4*support))) →
    ∀ {κ d : ℝ}, 0 ≤ κ → κ ≤ u → 0 < d →
      ∃ γ > 0, ∃ B₁ B₂ : ℝ≥0∞, B₁ ≠ ⊤ ∧ B₂ ≠ ⊤ ∧
        ∀ i : W.weights × DressedSourceParameter s.val b,
          let D := packet7C3SelectedChart P i
          let A := movingNativeChart (P.O i.1 i.2)
          let σ := infraredScale D.shell 0
          let width := packet7InitialRadius D / 2
          ∀ (_ : width ∈ Icc lo hi) (V : RouteBReferenceOrders) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
            (hfin : ∀ f m hf χ α, (∑' r,
              (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
          ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
          ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 →
          (∀ f m hf χ α r, ∀ᵐ x ∂(V f m hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0) →
          (∀ f m hf χ α r E,
            ViaUV D 0 (fun L hL M =>
              let hT := mul_pos (packet7C3PositionScale_pos D) hL
              letI : Fact (0 < width * L) := ⟨hT⟩
              nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
                ⟨1, by norm_num⟩ 0 M r χ α (.inl ⟨0, by omega⟩) E) (V f m hf χ α r E)) →
          ∀ (amp : ℝ≥0∞) (ρ : ℝ),
          (∀ l (t : Bool),
            ‖c l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
              ((σ : ℂ) * packet9InitialDensity D g (if t then 1 else -1))‖ₑ ≤ amp) →
          item5EndpointMass (Item5Expansion.positiveWords
            (packet8RouteBReferencePhaseZeroTaylorRun A 1 g c V hfin).initial) κ d σ ρ ≤
            B₁ * ENNReal.ofReal ρ * amp + B₂ * ENNReal.ofReal (ρ^2) * amp^2 := by
  intro η hη hshell htf htt hbf hbt u hu hc
  obtain ⟨hτ, hτcap, hrate⟩ := routeB_scaledSamplingCaps support s.val u
    jetCircularSampling_row_bound.choose_spec.choose η s.property hs1 hu hc
  exact routeBSelected_initialSourceMass_of_compactUV_of_sampleRate P hlo
    (by norm_num : (0 : ℝ) < 1) (by linarith [Real.pi_gt_three])
    η hη hshell htf htt hbf hbt u (6*u*Real.sqrt (s.val/2)) hu hτ hτcap hrate

end TiltedIsing.Impl.RG.Packet3
