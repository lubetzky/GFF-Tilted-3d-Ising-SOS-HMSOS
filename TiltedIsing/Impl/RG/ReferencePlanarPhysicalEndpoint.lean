-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound
import Mathlib.Tactic

/-! # Physical endpoint identification -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Inverse dual coordinate map, returning to the physical chart. -/
@[expose] noncomputable def referencePlanar_p115_positionInverse (D : AdaptedInfraredCutoffData) :
    (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (referencePlanar_dualPositionEquiv D (infraredScale D.shell 0)
    (div_pos D.shell.dStar.property (by positivity))).symm

/-- The connected coefficient on the original physical position chart. -/
@[expose] noncomputable def referencePlanar_p115_chartCoefficient
    (D : AdaptedInfraredCutoffData) (r N : ℕ) {f : ℕ}
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  (referencePlanar_p115_physicalCoefficient D r N α j).map
    (fun x => referencePlanar_p115_positionInverse D ∘ x)

/-- Convergence of the absolutely summable physical series on the pinned
chart in every retained degree. -/
@[expose] def ReferencePlanarP115Endpoint (D : AdaptedInfraredCutoffData) (g : ℂ)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : Prop :=
  ∃ hp : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
    (∑' r, (g^(r+1) • referencePlanar_p115_chartCoefficient D r N α
      (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤,
  ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
    MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun r => g^(r+1) • referencePlanar_p115_chartCoefficient D r N α
          (Sum.inl ⟨0, by omega⟩)) (hp f hf α N) S) atTop (nhds (ν f α S))

/-- The covariance and potential normalization rescale the physical
coupling to (g/\Delta), with the retained chiral factors explicit. -/
theorem referencePlanar_p115_physicalCoefficient_rescaled
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (r N : ℕ) {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) (g : ℂ) :
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let J := s^2 / Δ
    let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
    let t := g / (Δ : ℂ)
    let d := (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹
    g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α j =
      ((J : ℂ) * t * d) • (t^r • referencePlanar_widthCoefficient (r := r+1)
        (s / Real.sqrt Δ) Fin.elim0 α 0 N j) := by
  intro s Δ J c t d
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hΔ : 0 < Δ := abs_pos.mpr (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero
  have hs₀ := Complex.ofReal_ne_zero.mpr hs.ne'
  have hΔ₀ := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hj := Complex.ofReal_ne_zero.mpr (div_pos (sq_pos_of_pos hs) hΔ).ne'
  have hc (ω : Bool) : c ω ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero _ hj
    apply inv_ne_zero
    apply mul_ne_zero hs₀
    split <;> simp [Complex.I_ne_zero]
  have hcp : c false * c true = (J : ℂ) / (Δ : ℂ) := by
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
      _ = _ := by
        rw [hI, show (J : ℂ) = (s : ℂ)^2 / (Δ : ℂ) by push_cast [J]; rfl]
        field_simp
  haveI : Nonempty (Fin (r+1+0)) := ⟨⟨0, by omega⟩⟩
  rw [referencePlanar_p115_physicalCoefficient_transport D hχ]
  change g^(r+1) • (((J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)) •
    referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N Fin.elim0 α j D c) = _
  rw [referencePlanar_adaptedCoefficient_transport s Δ hs hΔ N 0 N
    (by omega) (by omega) Fin.elim0 α j D c hc]
  have hfactor : g^(r+1) * ((J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)) *
      (J : ℂ)^(2*(r+1)-1) * ((c false*c true)^(r+1) * d) = (J : ℂ)*t*d*t^r := by
    rw [hcp]
    have hpow : (J : ℂ)^(2*(r+1)-1) = (J : ℂ) * ((J : ℂ)^2)^r := by
      rw [← pow_mul, ← pow_succ']
      congr 1
    rw [hpow]
    simp only [t, div_eq_mul_inv, mul_pow, pow_succ', inv_pow, ← pow_mul]
    field_simp
    ring_nf
    have hcancel : (J : ℂ)^r * ((J : ℂ)⁻¹)^r = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hj, one_pow]
    linear_combination (g * g^r * (J : ℂ) * d) * hcancel
  simp only [Nat.add_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [show (c false*c true)^(r+1) /
    (∏ i, if (α i).2 then c (α i).1 else 1) = (c false*c true)^(r+1) * d by
      rw [div_eq_mul_inv]]
  let V := referencePlanar_widthCoefficient (r := r+1)
    (s / Real.sqrt Δ) Fin.elim0 α 0 N j
  change g^(r+1) •
    (((J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)) •
      (J^(2*(r+1)-1) • (((c false*c true)^(r+1) * d) • V))) =
    ((J : ℂ)*t*d) • (t^r • V)
  ext S hS
  simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  calc
    _ = (g^(r+1) * ((J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)) *
        (J : ℂ)^(2*(r+1)-1) * ((c false*c true)^(r+1) * d)) * V S := by ring
    _ = _ := by rw [hfactor]; ring

end TiltedIsing.Impl.RG
