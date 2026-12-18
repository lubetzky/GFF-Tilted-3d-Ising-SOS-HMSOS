-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameMajorant
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointEvaluation

/-! # Width-frame endpoint assembled from joint bounds -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The canonical first slot agrees with the explicit left injection. -/
theorem referencePlanar_firstSlot_eq (f : ℕ) (hf : 2 ≤ f) :
    (finSumFinEquiv.symm ⟨0, by omega⟩ : Fin f ⊕ Fin 0) = Sum.inl ⟨0, by omega⟩ :=
  finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩

/-- At nonzero coupling the joint cutoff estimates supply the actual
unshifted frame endpoint, without a separate convergence assumption. -/
theorem referencePlanar_widthFrame_endpoint_of_jointBounds
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (hg0 : g ≠ 0) (hg : ‖g‖ₑ * γ⁻¹ < 1) :
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
        MeasurableSet S → Filter.Tendsto
          (fun N => referenceUV_sumCoefficients
            (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
              width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
            (by
              rw [← referencePlanar_firstSlot_eq f hf.1]
              exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε
                hsmall γ B hγ hγt hBt N (hB N) f hf α g hg) S)
          Filter.atTop (nhds (W f α S)) := by
  obtain ⟨μ, _, hlim, he, _⟩ :=
    referencePlanar_widthEndpoint_evaluate_sourceFree_of_jointBounds width κ ε ρ hκ hε hρ
      γ B hγ hγt hBt hB hΔ g 0 hg (by simp)
  refine ⟨fun f α => g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • μ f α n) (he f α), ?_⟩
  intro f hf α S hS
  have hu : ∀ N, (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    intro N
    rw [← referencePlanar_firstSlot_eq f hf.1]
    exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε hsmall
      γ B hγ hγt hBt N (hB N) f hf α g hg
  have hs : ∀ N, (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    intro N
    rw [← referencePlanar_firstSlot_eq f hf.1]
    exact referencePlanar_widthSeries_shifted_of_jointBound width κ ε ρ hκ hε
      γ B hγ hγt hBt N (hB N) f hf α g hg
  have hl : ∀ n N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ f α n -
      referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
        (Sum.inl ⟨0, by omega⟩)).variation) ≤
      (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(n+1)))*(3/4 : ℝ≥0∞)^N*
        (1-3/4 : ℝ≥0∞)⁻¹ := by
    intro n N
    rw [← referencePlanar_firstSlot_eq f hf.1]
    exact hlim f hf α n N
  exact referencePlanar_widthFrameLimit_of_jointBound width κ ε ρ hκ hε γ B hγ hγt hBt hB
    f hf α g hg0 hg (μ f α) hu hs (he f α) hl S hS

end TiltedIsing.Impl.RG
