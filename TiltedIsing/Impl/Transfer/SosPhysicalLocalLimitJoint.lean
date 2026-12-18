-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMoments
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity

/-! # SOS physical joint convergence and tails

§6.4 [`sec:sos-physical-limit`]. Once decoding supplies a physical
local limit and the finite-volume component bound has been transported
through the Palm cylinder, all remaining limit and moment bounds follow.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ENNReal

noncomputable section

/-- For each winding sequence on which the finite estimate holds
eventually, the reconstructed law has a unique physical local limit, the
full integer tail, and every stated moment at that same law. -/
theorem sosPhysicalJoint_of_localLimit_and_finiteTail
    (θ₁ θ₂ C c cstar : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC : 0 < C) (hc : 0 < c) (hcstar : 0 < cstar) :
    ∃ Cp : ℝ → ℝ, (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
      ∀ β : ℝ, 1 ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂),
        (∀ᶠ k in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ cstar * (n k : ℕ) →
          sosPhysicalTripleMeasure β (n k) (Θ₁ k) (Θ₂ k) (sosPhysicalDisplacementTailEvent 0 r) ≤
            ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r)) →
        ∀ μ : ProbabilityMeasure SosPhysicalTriple, SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
          (∀ ν : ProbabilityMeasure SosPhysicalTriple,
            SosPhysicalTripleLocalLimit β θ₁ θ₂ ν → ν = μ) ∧
          (∀ r : ℕ, 1 ≤ r → (μ : Measure SosPhysicalTriple) (sosPhysicalDisplacementTailEvent 0 r) ≤
            ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r)) ∧
          ∀ p : ℝ, 0 < p →
            Integrable (fun a => (sosPhysicalDisplacementMagnitude a 0 : ℝ) ^ p)
              (μ : Measure SosPhysicalTriple) ∧
            (∫ a, (sosPhysicalDisplacementMagnitude a 0 : ℝ) ^ p ∂(μ : Measure SosPhysicalTriple)) ≤
              Cp p * Real.exp (-(c / 2) * β ^ ((2 : ℝ) / 5)) := by
  classical
  have hm (p : {p : ℝ // 0 < p}) :=
    sosPhysicalDisplacement_moments_of_limit_tail C c p.1 hC hc p.2
  choose Cp hCp hmoment using hm
  let Ctotal (p : ℝ) := if hp : 0 < p then Cp ⟨p, hp⟩ else 1
  refine ⟨Ctotal, fun p hp => ?_, ?_⟩
  · simpa only [Ctotal, dif_pos hp] using hCp ⟨p, hp⟩
  intro β hβ n Θ₁ Θ₂ hw hfinite μ hlocal
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  have htail := sosPhysicalDisplacementTail_limit_of_finiteVolume
    β θ₁ θ₂ C c cstar hβpos hcstar n Θ₁ Θ₂ hw μ hlocal hfinite
  refine ⟨fun ν hν => ?_, htail, fun p hp => ?_⟩
  · exact sosPhysicalTripleLocalLimit_unique β θ₁ θ₂ hβpos hθ₁ hθ₂ ν μ hν hlocal
  · simpa only [Ctotal, dif_pos hp] using hmoment ⟨p, hp⟩ β hβ μ htail

end
end TiltedIsing.Impl.Transfer
end
