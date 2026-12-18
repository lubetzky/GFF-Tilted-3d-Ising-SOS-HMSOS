-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLocalization
public import TiltedIsing.Impl.RG.JetKernelLocalWords
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import Mathlib.Tactic

/-! # Checkerboard coordinates for the GMT17 bare endpoint

Equations (2.22), (2.30)–(2.31), (2.43)–(2.44), and (2.52).
The cell basis is `(1,1), (1,-1)`, with representatives `0, e₁`.
In each chirality the two charged fields are the sum and the imaginary
difference of the corresponding Majoranas. At a given site (2.22)
uses exactly the charge belonging to that site's checkerboard parity.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- Physical displacement of a checkerboard cell. -/
def chartCellDisplacement (y : Position) : Position := (y.1 + y.2, y.1 - y.2)

/-- Parity of the checkerboard sublattice, as the integer zero or one. -/
def chartSiteParity (x : Position) : ℤ := (x.1 + x.2) % 2

/-- Decode a cell and the black or white charge in a pair-ordered label. -/
def chartCellSite (γ : Fin 4) (y : Position) : Position :=
  chartCellDisplacement y + (((γ.val % 2 : ℕ) : ℤ), 0)

/-- Encode the cell of an arbitrary physical site. -/
def chartSiteCell (x : Position) : Position :=
  ((x.1 + x.2) / 2, (x.1 - x.2) / 2)

theorem chartCellSite_parity (γ : Fin 4) (y : Position) :
    chartSiteParity (chartCellSite γ y) = ((γ.val % 2 : ℕ) : ℤ) := by
  fin_cases γ <;> cases y <;> simp [chartSiteParity, chartCellSite, chartCellDisplacement] <;> omega

theorem chartSiteCell_cellSite (γ : Fin 4) (y : Position) :
    chartSiteCell (chartCellSite γ y) = y := by
  fin_cases γ <;> cases y <;>
    simp [chartSiteCell, chartCellSite, chartCellDisplacement, Prod.mk.injEq] <;> omega

theorem chartCellSite_siteCell {γ : Fin 4} {x : Position}
    (hγ : chartSiteParity x = ((γ.val % 2 : ℕ) : ℤ)) :
    chartCellSite γ (chartSiteCell x) = x := by
  cases x
  simp only [chartSiteParity, chartCellSite, chartSiteCell, chartCellDisplacement,
    Prod.mk_add_mk] at *
  apply Prod.ext <;> dsimp <;> omega

theorem chartCellSite_add (γ : Fin 4) (x t : Position) :
    chartCellSite γ (x + t) = chartCellSite γ x + chartCellDisplacement t := by
  rcases x with ⟨x₁, x₂⟩
  rcases t with ⟨t₁, t₂⟩
  simp only [chartCellSite, chartCellDisplacement, Prod.mk_add_mk]
  apply Prod.ext <;> dsimp <;> ring

/-- The cell Fermi points of the two chiralities. The second point is the
pullback of `(π,0)` by the checkerboard basis. -/
noncomputable def chartCellFermi (ω : Fin 2) : ℝ × ℝ :=
  if ω = 0 then 0 else (Real.pi, Real.pi)

/-- The coefficient of the native site field on its charged sublattice.
The first Majorana of each chirality is the coefficient of the charged sum. -/
noncomputable def chartCellWeight (γ : Fin 4) (y : Position) : ℂ :=
  constantSiteVector (chartCellSite γ y) ((infraredLabelFlavor γ).castLE (by decide))

theorem chartCellWeight_add (γ : Fin 4) (y t : Position) :
    chartCellWeight γ (y + t) =
      chartCellWeight γ y *
        renormalizedLatticeCharacter
          (infraredSignedMomentum γ (chartCellFermi (infraredLabelFlavor γ))) t := by
  rw [chartCellWeight, chartCellSite_add, constantSiteVector, fermiPhase_add, ← mul_assoc]
  congr 1
  fin_cases γ <;> rcases t with ⟨t₁, t₂⟩ <;>
    simp [fermiPhase, fermiPoint, positionCharacter, chartCellFermi, chartCellDisplacement,
      infraredLabelFlavor, infraredSignedMomentum, renormalizedLatticeCharacter,
      sourceMomentumDot, rgIntegerDisplacement] <;>
    push_cast
  · ring_nf
  · have h (s : ℤ) : Complex.exp
        (Complex.I * (-((Real.pi : ℂ) * s))) = Complex.exp ((Real.pi : ℂ) * s * Complex.I) := by
      have he := Complex.exp_int_mul_two_pi_mul_I s
      have he' : Complex.exp (((Real.pi : ℂ) * s * Complex.I) -
          Complex.I * (-((Real.pi : ℂ) * s))) = 1 := by
        convert he using 1 <;> ring
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at he'
      exact he'.symm
    convert (h (t₁ + t₂)).symm using 1 <;> push_cast <;> ring

/-- A determinant of site matches, with the signs and factorial for
an ordered coefficient in (6.5). -/
noncomputable def chartWordGeometry {n : ℕ} (p x : Fin n → Position) : ℂ :=
  (n.factorial : ℂ)⁻¹ * (Matrix.of fun i j => if p i = x j then (1 : ℂ) else 0).det

theorem chartWordGeometry_translate {n : ℕ} (p x : Fin n → Position) (t : Position) :
    chartWordGeometry (fun i => p i + t) (fun i => x i + t) = chartWordGeometry p x := by
  simp [chartWordGeometry]

theorem chartWordGeometry_perm {n : ℕ} (p x : Fin n → Position)
    (σ : Equiv.Perm (Fin n)) :
    chartWordGeometry p (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * chartWordGeometry p x := by
  have h := Matrix.det_permute' σ (Matrix.of fun i j => if p i = x j then (1 : ℂ) else 0)
  unfold chartWordGeometry
  change _ * (Matrix.of fun i j => if p i = x (σ j) then (1 : ℂ) else 0).det = _
  change (Matrix.of fun i j => if p i = x (σ j) then (1 : ℂ) else 0).det = _ at h
  rw [h]
  ring

theorem chartWordGeometry_match {n : ℕ} {p x : Fin n → Position}
    (h : chartWordGeometry p x ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, p (σ j) = x j := by
  classical
  have hd := right_ne_zero_of_mul h
  rw [Matrix.det_apply'] at hd
  by_contra! hn
  apply hd
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j, hj⟩ := hn σ
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

/-- Restoring the column phases of (6.5) gives the spatial determinant
times the exact site-vector entries of (2.22). -/
theorem planeBareWordKernel_eq_chartWordGeometry {n : ℕ} (p : Fin n → Position)
    (w : Fin n → Leg) :
    planeBareWordKernel p w =
      chartWordGeometry p (fun i => (w i).1) * ∏ i, fermiPrefactor (w i).2 := by
  have hmat : (Matrix.of fun i j => if p i = (w j).1 then constantSiteVector (p i) (w j).2
      else 0) = Matrix.of fun i j => constantSiteVector (w j).1 (w j).2 *
        (Matrix.of fun i j => if p i = (w j).1 then (1 : ℂ) else 0) i j := by
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h <;> simp [h]
  rw [planeBareWordKernel, hmat, Matrix.det_mul_row, chartWordGeometry]
  simp only [constantSiteVector, Finset.prod_mul_distrib]
  have hphase : (∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) *
      (∏ i, fermiPhase (w i).2 (w i).1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  calc
    _ = ((∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) * (∏ i, fermiPhase (w i).2 (w i).1)) *
        ((n.factorial : ℂ)⁻¹ * (Matrix.of fun i j =>
          if p i = (w j).1 then (1 : ℂ) else 0).det * ∏ i, fermiPrefactor (w i).2) := by ring
    _ = _ := by rw [hphase, one_mul]

end TiltedIsing.Impl.Reference.GMT17Native
