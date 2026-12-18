-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalSelected
public import TiltedIsing.Impl.RG.ReferencePlanarEndpoint
import Mathlib.Tactic

/-! # Physical order coefficients

The dual position change of variables and the normalized potential determine
the scalar conversion from the existing width-frame summability estimate.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Source-free order `r+1` before symmetrization, built from the physical
Fourier covariance and normalized positions. -/
@[expose] noncomputable def referencePlanar_p115_physicalOrderedCoefficient
    (D : AdaptedInfraredCutoffData) (r N : ℕ) {f : ℕ}
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ := by
  classical
  let s := infraredScale D.shell 0
  let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
  let J := s^2 / Δ
  let B := referencePlanar_dualPosition D s
  let v := fun x => (J : ℂ) * referencePlanar_widthPotential (s / Real.sqrt Δ) (B x)
  let K := fun (ω : Bool) (x : ℝ × ℝ) =>
    ∑ k ∈ Finset.range N, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ p, Complex.exp (Complex.I * (momentumPairing p (-x) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (0 + 1 + (k : ℤ)) p : ℂ) /
          linearDispersion D.shell (if ω then 0 else 1) p)
  let χ : Fin 0 → Bool := Fin.elim0
  exact ((((r+1).factorial : ℂ) * (Nat.factorial 0 : ℂ))⁻¹) •
    ∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections (r+1) 0 f} =>
        referenceUV_bareRetainedWord χ t = α),
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
        (fun x => referencePlanar_barePotential v x *
          (referencePlanar_bareSelection χ t j).bandLogDensity K x)).map
        (fun x => referenceUV_reanchor j (fun i => B (x (referenceUV_bareOutputSite t i))))

/-- Project the physical order onto the alternating fermion coefficients. -/
@[expose] noncomputable def referencePlanar_p115_physicalCoefficient
    (D : AdaptedInfraredCutoffData) (r N : ℕ) {f : ℕ}
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun _ => referencePlanar_p115_physicalOrderedCoefficient D r N) Fin.elim0 α j

/-- The new position and vertex factors multiply each ordered coefficient
by a scalar independent of the retained labels and the pin. -/
theorem referencePlanar_p115_physicalOrderedCoefficient_transport
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (r N : ℕ) {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let J := s^2 / Δ
    let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
    referencePlanar_p115_physicalOrderedCoefficient D r N α j =
      ((J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)) •
        referencePlanar_adaptedOrderedCoefficient (r := r+1) s Δ 0 N Fin.elim0 α j D c := by
  classical
  intro s Δ J c
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hΔ : 0 < Δ := abs_pos.mpr (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero
  have hJ : 0 < J := div_pos (sq_pos_of_pos hs) hΔ
  have hj : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
  unfold referencePlanar_p115_physicalOrderedCoefficient referencePlanar_adaptedOrderedCoefficient
  dsimp only
  let a : ℂ := (J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)
  rw [smul_comm a ((↑(r + 1).factorial * ↑(Nat.factorial 0) : ℂ)⁻¹)]
  apply congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    ((↑(r + 1).factorial * ↑(Nat.factorial 0) : ℂ)⁻¹) • μ)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have H := referencePlanar_p115_physical_selectedMeasure (r := r+1) D hχ N 0 N le_rfl
    (by simp) (Fin.elim0 : Fin 0 → Bool) t j
  have H' := referencePlanar_physicalWidth_chiral_selectedMeasure (r := r+1)
    s Δ hs hΔ N 0 N le_rfl (by simp) (Fin.elim0 : Fin 0 → Bool) t j D c
  refine H.trans (?_ : _ = a • _)
  refine Eq.trans ?_ (congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    a • μ) H').symm
  let m := 2*(r+1)-1
  let d := ∏ i, c ((referencePlanar_bareSelection Fin.elim0 t j).blackChirality i)
  let V := referencePlanar_widthSelectedLog (s / Real.sqrt Δ) Fin.elim0 t j 0 N
  change d • ((J : ℂ)^(r+1) • ((Δ / s^2)^m • V)) =
    a • (d • (J^m • V))
  have hi : ((Δ / s^2 : ℝ) : ℂ) = (J : ℂ)⁻¹ := by
    unfold J
    rw [← Complex.ofReal_inv, inv_div]
  have hfactor : (J : ℂ)^(r+1) * ((J : ℂ)⁻¹)^m = a * (J : ℂ)^m := by
    calc
      _ = (J : ℂ)^(r+1) / (J : ℂ)^m := by rw [div_eq_mul_inv, inv_pow]
      _ = (J : ℂ)^(2+m) / (J : ℂ)^(3*(r+1)) := by
        apply (div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ hj)).2
        rw [← pow_add, ← pow_add]
        congr 1
        dsimp [m]
        omega
      _ = _ := by
        simp only [a, div_eq_mul_inv, pow_add _ 2 m, pow_mul _ 3, inv_pow]
        ring
  ext S hS
  simp only [smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_pow, hi]
  calc
    _ = d * (((J : ℂ)^(r+1) * ((J : ℂ)⁻¹)^m) * V S) := by ring
    _ = _ := by rw [hfactor]; ring

/-- The scalar conversion survives the complete fermion projection. -/
theorem referencePlanar_p115_physicalCoefficient_transport
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (r N : ℕ) {f : ℕ} (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let J := s^2 / Δ
    let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
    referencePlanar_p115_physicalCoefficient D r N α j =
      ((J : ℂ)^2 * (((J : ℂ)⁻¹)^3)^(r+1)) •
        referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N Fin.elim0 α j D c := by
  intro s Δ J c
  unfold referencePlanar_p115_physicalCoefficient referencePlanar_adaptedCoefficient
  unfold referenceUV_symmetrizeCoefficient
  simp only [referencePlanar_p115_physicalOrderedCoefficient_transport D hχ,
    Finset.smul_sum, VectorMeasure.map_smul]
  simp only [smul_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Subsingleton.elim ((Fin.elim0 : Fin 0 → Bool) ∘ t.symm) Fin.elim0]
  congr 1
  ring

end TiltedIsing.Impl.RG
