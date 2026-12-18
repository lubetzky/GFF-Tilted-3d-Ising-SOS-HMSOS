-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorActiveReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorOperator
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorFixedBilinear
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import Mathlib.Tactic

/-! # The next-shell marked Taylor operator on the common sampler -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. For the common sampler on every adapted
chart, the quadratic marked coefficient minus its local jet is
represented on the next active fields by four differentiated rows.
The input mass is measured with the preceding shell length and the
output uses the next shell length with the same spatial exponent.
Fixing the spatial exponent after the sampler constants precedes all
charts, tori, twists, anchors and coefficients. -/
theorem witnessEndpoint_sampledTaylorFixedOperator :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ (D : AdaptedInfraredCutoffData) (k : ℕ)
        (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∃ lift : Q[Γ] → ℤ × ℤ,
        (∀ p, (lift p : Q[Γ]) = p) ∧
        (∀ p, ‖rgIntegerDisplacement (lift p)‖ = finiteVolumeJetDistance Γ p) ∧
        ∀ (α : Fin 2 → Fin 4) (anchor : Q[Γ]) {d : ℕ}
          (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d),
          let q (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
            finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
          (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D (k + 1)) →
          ∀ (m : (Fin 2 → Q[Γ]) → ℂ),
          let z (p : Fin 2 → Q[Γ]) (i : Fin 2) := lift (p i)
          let row := @witnessEndpointSampledTaylorBilinearRows lastMode_commonF54SamplingKernel
            D.shell (k + 1) Γ _ τ α z m
          let word (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :=
            ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
              finiteVolumeBBFSiteField Γ τ ψ (α i) (ν i) (anchor + p i))
          let G p := ∏ l, witnessEndpointSampledLiftGauge τ (α l) (z p l)
          let ν₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
          let s := infraredScale D.shell
          let W j (p : Fin 2 → Q[Γ]) :=
            ENNReal.ofReal (Real.exp (κ * Real.sqrt (s j * finiteVolumeJetDiameter Γ (Fin.cons 0 p))))
          ((∑ p, m p • word ν₀ p) - (∑ p, m p * (G p)⁻¹) • word ν₀ 0 =
            ∑ i : Fin 2, ∑ a : Fin 2, ∑ p, row i a p •
              word (Function.update ν₀ i (JetMultiIndex.unit a)) p) ∧
          ∀ i a,
            (∑ p, (ENNReal.ofReal (s (k + 1)) * W (k + 1) p) * ‖row i a p‖ₑ) ≤
              ENNReal.ofReal (B * (128 / κ ^ 2)) * ∑ p, W k p * ‖m p‖ₑ := by
  obtain ⟨B, c, hB, hc, hmass⟩ :=
    @witnessEndpoint_sampledTaylorBilinearNextShell_mass_le lastMode_commonF54SamplingKernel
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k Γ _ τ hτ
  choose lift hlift hdist using finiteVolumeJetDistance_attained Γ
  refine ⟨lift, hlift, fun p => (hdist p).symm, ?_⟩
  intro α anchor d ψ q hψ m z row word G ν₀ s W
  have hvalid := (lastMode_commonF54SamplingKernel_eq_on_chart D (k + 1)).2.2.mpr
    (jetF54SamplingKernel_valid D (k + 1))
  constructor
  · simp only [row, sampledTaylorBilinearRows_common_eq]
    exact witnessEndpoint_sampledTaylorBilinearRows_activeReadout D (k + 1) Γ τ hτ α anchor ψ z
      (fun p i => hlift (p i)) m hψ
  · exact hmass κ hκ hκc D.shell k hvalid Γ τ hτ α z
      (fun p i => hlift (p i)) (fun p i => (hdist (p i)).symm) m

end TiltedIsing.Impl.Transfer
