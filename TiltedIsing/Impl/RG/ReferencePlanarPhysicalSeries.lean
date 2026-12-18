-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalOrder
import Mathlib.Tactic

/-! # Convergence of the physical connected series -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The physical coefficient is the volume limit of the actual connected
readout with the reciprocal position Jacobian and the normalized potential. -/
theorem referencePlanar_p115_physicalCoefficient_torus_tendsto
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (r N : ℕ) {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
    let hΔ : 0 < Δ := abs_pos.mpr (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero
    let J := s^2 / Δ
    let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
    let a := (J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)
    Tendsto (fun k => (referencePlanar_p115_physicalCoefficient D r N α j -
      a • referencePlanar_p115_finiteConnectedOrder s Δ hs hΔ D c α j N r k).variation univ)
      atTop (𝓝 0) := by
  intro s Δ hs hΔ J c a
  have hj : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (sq_pos_of_pos hs) hΔ).ne'
  have hc (ω : Bool) : c ω ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero _ hj
    apply inv_ne_zero
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
    split <;> simp [Complex.I_ne_zero]
  rw [referencePlanar_p115_physicalCoefficient_transport D hχ]
  change Tendsto (fun k => (a • referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N
    Fin.elim0 α j D c -
      a • referencePlanar_p115_finiteConnectedOrder s Δ hs hΔ D c α j N r k).variation univ)
    atTop (𝓝 0)
  have H := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ)
    (referencePlanar_p115_finiteConnectedOrder_tendsto s Δ hs hΔ D c hc α j N r)
    (Or.inr enorm_ne_top)
  simpa only [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul, enorm_eq_nnnorm, mul_zero] using H

/-- The genuine source-free coefficients supply the absolute-summability
and UV-convergence clauses at sufficiently small physical coupling. The
coupling radius uses the fixed scale and determinant of the dressed model. -/
theorem referencePlanar_p115_physicalSeries_smallCoupling
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let D := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    ∃ γ : ℝ, 0 < γ ∧ ∀ g : ℂ,
      ‖g / (Δ : ℂ)‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
      ∃ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hp : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
          (∑' r, (g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α
            (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤),
        ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
          MeasurableSet S → Tendsto
            (fun N => referenceUV_sumCoefficients
              (fun r => g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α
                (Sum.inl ⟨0, by omega⟩))
              (hp f hf α N) S) atTop (𝓝 (ν f α S)) := by
  intro D s Δ
  let J := s^2 / Δ
  let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
  have hs := (referencePlanar_dressed_scale_det_pos y).1
  have hΔ := (referencePlanar_dressed_scale_det_pos y).2
  have hj : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (sq_pos_of_pos hs) hΔ).ne'
  have hc (ω : Bool) : c ω ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero _ hj
    apply inv_ne_zero
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
    split <;> simp [Complex.I_ne_zero]
  have hχ := referencePlanar_honeycomb_adapted_profile y
  obtain ⟨γ, hγ, H⟩ := referencePlanar_adaptedPhysical_endpoint_smallCoupling s Δ ε
    hs hΔ hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro g hg
  let g' := g * ((J : ℂ)⁻¹)^3
  let a : ℂ := (J : ℂ)^2
  have ht : g' * (J : ℂ)^2 * (c false * c true) =
      g * (J : ℂ)⁻¹ * (c false * c true) := by
    dsimp [g']
    field_simp
  have hcprod : c false * c true = (J : ℂ)^2 / (s : ℂ)^2 := by
    change (((s : ℂ) * -Complex.I)⁻¹ * (J : ℂ)) *
      (((s : ℂ) * Complex.I)⁻¹ * (J : ℂ)) = _
    have hI : ((s : ℂ) * -Complex.I) * ((s : ℂ) * Complex.I) = (s : ℂ)^2 := by
      calc
        _ = -(s : ℂ)^2 * Complex.I^2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    calc
      _ = (((s : ℂ) * -Complex.I) * ((s : ℂ) * Complex.I))⁻¹ * (J : ℂ)^2 := by
        rw [mul_inv_rev]
        ring
      _ = _ := by rw [hI, div_eq_mul_inv, mul_comm]
  have ht' : g * (J : ℂ)⁻¹ * (c false * c true) = g / (Δ : ℂ) := by
    rw [hcprod]
    have hJ : (J : ℂ) = (s : ℂ)^2 / (Δ : ℂ) := by push_cast [J]; rfl
    rw [hJ]
    have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hΔ₀ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    field_simp [hs₀, hΔ₀]
  have hg' : ‖g' * (J : ℂ)^2 * (c false * c true)‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 := by
    rw [ht, ht']
    exact hg
  obtain ⟨ν, hp, hν⟩ := H D c g' hc hg'
  have he (f : ℕ) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) (N r : ℕ) :
      g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α j =
        a • (g'^(r+1) • referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N
          Fin.elim0 α j D c) := by
    rw [referencePlanar_p115_physicalCoefficient_transport D hχ]
    simp only [smul_smul, g', mul_pow]
    congr 1
    ring
  have hsum (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N :
      (∑' r, (g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α
        (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    have hvar (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
        (a • μ).variation univ = ‖a‖ₑ * μ.variation univ := by
      rw [VectorMeasure.variation_smul, Measure.smul_apply]
      rfl
    simp_rw [he f α, hvar]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top enorm_ne_top (hp f hf α N)
  refine ⟨fun f α => a • ν f α, hsum, ?_⟩
  intro f hf α S hS
  refine ((hν f hf α S hS).const_mul a).congr (fun N => ?_)
  change a * (∑' r, (g'^(r+1) • referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N
    Fin.elim0 α (Sum.inl ⟨0, by omega⟩) D c) S) =
      ∑' r, (g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α
        (Sum.inl ⟨0, by omega⟩)) S
  simp_rw [he f α, smul_apply, smul_eq_mul]
  exact tsum_mul_left.symm

end TiltedIsing.Impl.RG
