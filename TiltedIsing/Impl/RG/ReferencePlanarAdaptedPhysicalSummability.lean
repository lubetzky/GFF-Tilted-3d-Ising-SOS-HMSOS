-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameSummability
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroJointEndpoint

/-! # Summability of the adapted physical coefficient series -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The physical series is summable whenever the rescaled frame series is
summable. This uses the finite-order transport and does not require an
endpoint or weighted budget. -/
theorem referencePlanar_adaptedPhysical_summable_of_frame
    (s Δ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (hs : 0 < s) (hΔ : 0 < Δ) (hc : ∀ ω, c ω ≠ 0)
    (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) N
    (hframe : (∑' n, (((g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation Set.univ) ≠ ⊤) :
    (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α (Sum.inl ⟨0, by omega⟩) A c).variation Set.univ) ≠ ⊤ := by
  have H := referencePlanar_adaptedCoupling_summable_of_frame
    (fun n => referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
      Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
    ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
    (c false) (c true) g (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹ hframe
  apply referencePlanar_adaptedSeries_physical_summable_of_transported
    s Δ hs hΔ α (Sum.inl ⟨0, by omega⟩) A c hc g N
  simpa only [div_eq_mul_inv, ← smul_assoc, Complex.real_smul,
    Complex.ofReal_pow, smul_eq_mul, mul_assoc] using H

/-- For each positive width there is a coupling disc on which the
physical series is summable uniformly in the ultraviolet cutoff. -/
theorem referencePlanar_adaptedPhysical_summable_smallCoupling
    (s Δ ε : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : AdaptedInfraredCutoffData) (c : Bool → ℂ)
      (g : ℂ), (∀ ω, c ω ≠ 0) →
      ‖g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
        (c false * c true)‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
        (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
          s Δ 0 N Fin.elim0 α (Sum.inl ⟨0, by omega⟩) A c).variation Set.univ) ≠ ⊤ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, habs, hdiff⟩ :=
    referencePlanar_widthEndpoint_jointBounds (s / Real.sqrt Δ)
      (div_pos hs (Real.sqrt_pos.2 hΔ)) ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro A c g hc hg f hf α N
  apply referencePlanar_adaptedPhysical_summable_of_frame s Δ A c g hs hΔ hc f hf.1 α N
  exact referencePlanar_adaptedFrame_summable_of_jointBound s Δ κ ε ρ A c g
    hs hΔ hκ.le hε hsmall (ENNReal.ofReal γ) B
    (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top hB habs hg f hf α N

/-- In the same disc, the physical coefficient series has a setwise UV
endpoint obtained from the width-frame endpoint. -/
theorem referencePlanar_adaptedPhysical_endpoint_smallCoupling
    (s Δ ε : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : AdaptedInfraredCutoffData) (c : Bool → ℂ)
      (g : ℂ), (∀ ω, c ω ≠ 0) →
      ‖g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
        (c false * c true)‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
      ∃ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hp : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
          (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
            s Δ 0 N Fin.elim0 α (Sum.inl ⟨0, by omega⟩) A c).variation Set.univ) ≠ ⊤),
        ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
          MeasurableSet S → Filter.Tendsto
            (fun N => referenceUV_sumCoefficients
              (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
                s Δ 0 N Fin.elim0 α (Sum.inl ⟨0, by omega⟩) A c)
              (hp f hf α N) S) Filter.atTop (nhds (ν f α S)) := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, habs, hdiff⟩ :=
    referencePlanar_widthEndpoint_jointBounds (s / Real.sqrt Δ)
      (div_pos hs (Real.sqrt_pos.2 hΔ)) ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro A c g hc hg
  let hframe := referencePlanar_adaptedFrame_summable_of_jointBound s Δ κ ε ρ A c g
    hs hΔ hκ.le hε hsmall (ENNReal.ofReal γ) B
    (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top hB habs hg
  let hp := fun f hf α N => referencePlanar_adaptedPhysical_summable_of_frame
    s Δ A c g hs hΔ hc f hf.1 α N (hframe f hf α N)
  obtain ⟨W, hW⟩ := referencePlanar_widthFrame_endpoint_all_of_jointBounds
    (s / Real.sqrt Δ) κ ε ρ (div_pos hs (Real.sqrt_pos.2 hΔ)) hκ.le hε hρ
    hsmall (ENNReal.ofReal γ) B (ne_of_gt (ENNReal.ofReal_pos.mpr hγ))
    ENNReal.ofReal_ne_top hB habs hdiff _ hg
  refine ⟨fun f α => (((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
    (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W f α, hp, ?_⟩
  intro f hf α S hS
  simpa only [VectorMeasure.smul_apply, smul_eq_mul] using
    (referencePlanar_adaptedSeries_tendsto_of_frame_summable s Δ hs hΔ α
      (Sum.inl ⟨0, by omega⟩) A c hc g (hp f hf α) (hframe f hf α) (W f α)
      (hW f hf α) S hS)

end TiltedIsing.Impl.RG
