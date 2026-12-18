-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite

/-! # Zero-coupling frame endpoint

At zero rescaled coupling the unshifted frame series reduces to its first
coefficient. Its cutoff limit therefore follows from the order-one endpoint.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The zero-coupling frame sum is exactly its first coefficient. -/
theorem referencePlanar_zeroFrameSum_eq_first {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ)
    (h : (∑' n, ((0 : ℂ)^n • μ n).variation univ) ≠ ⊤) :
    referenceUV_sumCoefficients (fun n => (0 : ℂ)^n • μ n) h = μ 0 := by
  ext S hS
  change (∑' n, ((0 : ℂ)^n • μ n) S) = μ 0 S
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- The zero-coupling width frame sum has the same weighted cutoff limit
as the first-order coefficient, including collision mass. -/
theorem referencePlanar_widthZeroFrame_endpoint
    (width ε : ℝ) (hw : 0 < width) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool),
      ∃ μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ N : ℕ,
        let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
        let U := ((ENNReal.ofReal γ)^1 * (ENNReal.ofReal ρ)^0 *
          (ENNReal.ofReal ε⁻¹)^f)⁻¹
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ -
          referenceUV_sumCoefficients
            (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
              width Fin.elim0 α 0 N j)
            (referencePlanar_widthSeries_zero_summable width ε hw hε hsmall f hf α N)).variation) ≤
          (2 * B * U) * (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_widthEndpointCoefficient_limit width hw ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro f hf α
  obtain ⟨μ, _, hμ⟩ := H f 0 hf 1 Fin.elim0 α
  refine ⟨μ, fun N => ?_⟩
  dsimp only
  rw [referencePlanar_zeroFrameSum_eq_first]
  exact hμ N

end TiltedIsing.Impl.RG
