-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorActiveReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import Mathlib.Tactic

/-! # The uniform quadratic remainder operator on the matched sampler -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledTaylorBilinearRows_common_eq
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (α : Fin 2 → Fin 4)
    (z : (Fin 2 → Q[Γ]) → Fin 2 → ℤ × ℤ) (m : (Fin 2 → Q[Γ]) → ℂ)
    (i a : Fin 2) (x : Fin 2 → Q[Γ]) :
    @witnessEndpointSampledTaylorBilinearRows lastMode_commonF54SamplingKernel
      D.shell k Γ _ τ α z m i a x =
    @witnessEndpointSampledTaylorBilinearRows (jetF54SamplingKernel D)
      D.shell k Γ _ τ α z m i a x := by
  have hrow (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :
      @witnessEndpointSampledTaylorQuotientRow lastMode_commonF54SamplingKernel
        D.shell k Γ τ (α i) (z p i) y =
      @witnessEndpointSampledTaylorQuotientRow (jetF54SamplingKernel D)
        D.shell k Γ τ (α i) (z p i) y := by
    unfold witnessEndpointSampledTaylorQuotientRow jetTaylorSampling
    rw [(lastMode_commonF54SamplingKernel_eq_on_chart D k).1]
  simp only [witnessEndpointSampledTaylorBilinearRows, hrow]

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the same sampler used for the matched
ordinary history, every derivative-free quadratic marked coefficient
has an exact active remainder after subtracting its phase-weighted
jet. Its four derivative rows are controlled by the incoming first
moment. The constants are chosen before the adapted chart, torus,
twist, anchor, field table and insertion. Shortest lifts are chosen
once for each relative position, and are independent of the coefficients. -/
theorem witnessEndpoint_sampledTaylorOperator :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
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
          (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D k) →
          ∀ (m : (Fin 2 → Q[Γ]) → ℂ) (κ : ℝ), 0 ≤ κ → κ ≤ c →
          let z (p : Fin 2 → Q[Γ]) (i : Fin 2) := lift (p i)
          let row := @witnessEndpointSampledTaylorBilinearRows lastMode_commonF54SamplingKernel
            D.shell k Γ _ τ α z m
          let word (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :=
            ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
              finiteVolumeBBFSiteField Γ τ ψ (α i) (ν i) (anchor + p i))
          let G p := ∏ l, witnessEndpointSampledLiftGauge τ (α l) (z p l)
          let ν₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
          let s := infraredScale D.shell k
          let W (κ' : ℝ) (p : Fin 2 → Q[Γ]) :=
            ENNReal.ofReal (Real.exp (κ' * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 p))))
          ((∑ p, m p • word ν₀ p) - (∑ p, m p * (G p)⁻¹) • word ν₀ 0 =
            ∑ i : Fin 2, ∑ a : Fin 2, ∑ p, row i a p •
              word (Function.update ν₀ i (JetMultiIndex.unit a)) p) ∧
          ∀ i a,
            (∑ p, (ENNReal.ofReal s * W (κ / 2) p) * ‖row i a p‖ₑ) ≤
              ENNReal.ofReal B * ∑ p, (ENNReal.ofReal (s * finiteVolumeJetDistance Γ (p i)) *
                W κ p) * ‖m p‖ₑ := by
  obtain ⟨B, c, hB, hc, hmass⟩ :=
    @witnessEndpoint_sampledTaylorBilinearRows_mass_le lastMode_commonF54SamplingKernel
  refine ⟨B, c, hB, hc, ?_⟩
  intro D k Γ _ τ hτ
  choose lift hlift hdist using finiteVolumeJetDistance_attained Γ
  refine ⟨lift, hlift, fun p => (hdist p).symm, ?_⟩
  intro α anchor d ψ q hψ m κ hκ hκc z row word G ν₀ s W
  have hvalid := (lastMode_commonF54SamplingKernel_eq_on_chart D k).2.2.mpr
    (jetF54SamplingKernel_valid D k)
  constructor
  · simp only [row, sampledTaylorBilinearRows_common_eq]
    exact witnessEndpoint_sampledTaylorBilinearRows_activeReadout D k Γ τ hτ α anchor ψ z
      (fun p i => hlift (p i)) m hψ
  · exact hmass D.shell k hvalid κ hκ hκc Γ τ hτ α z
      (fun p i => hlift (p i)) (fun p i => (hdist (p i)).symm) m

end TiltedIsing.Impl.Transfer
