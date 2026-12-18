-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
public import TiltedIsing.Impl.Reference.GMT17NativePlaneReadoutChecks
public import TiltedIsing.Impl.RG.CommonSignedTreeStep
import all TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # Field units for the native side of the two-shell comparison

The doubled chart fields are paired by chirality and ordered
black–white. Their change-of-basis determinant relative to the native
Majorana ordering is four. Thus the quartic and beta per physical
site divide by four, and the relative kinetic ratio is invariant.
A checkerboard cell contains two physical sites, so adding both
plaquette starts counts twice that density.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

/-- The ordered doubled charge basis has determinant four, including
the sign that changes Majorana order to pair order. -/
theorem chartMajoranaEntry_det :
    (Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ).det = 4 := by
  have hm : (Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ) =
      !![1, 0, Complex.I, 0; 1, 0, -Complex.I, 0;
         0, 1, 0, Complex.I; 0, 1, 0, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hm, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Fin.predAbove]
  all_goals ring_nf
  all_goals norm_num [Complex.I_mul_I, Complex.I_sq]

/-- The constant coefficient row of the site field written in the
checkerboard charge basis. -/
noncomputable def chartConstantSiteVector (x : Position) (α : Fin 4) : ℂ :=
  if chartSiteParity x = ((α.val % 2 : ℕ) : ℤ) then
    chartCellWeight α (chartSiteCell x) else 0

private theorem chartMajoranaLabel_parity (w : Leg) :
    chartSiteParity w.1 = ((chartMajoranaLabel w).val % 2 : ℕ) := by
  exact (congrArg chartSiteParity (chartCellSite_chartMajoranaLabel w)).symm.trans
    (chartCellSite_parity _ _)

theorem chartConstantSiteVector_reconstruct (x : Position) (γ : Fin 4) :
    (∑ α : Fin 4, chartConstantSiteVector x α * chartMajoranaEntry α γ) =
      constantSiteVector x γ := by
  let p := chartMajoranaLabel (x, γ)
  have hf : (infraredLabelFlavor p).val = γ.val % 2 :=
    chartMajoranaLabel_flavor (x, γ)
  have hp : chartSiteParity x = ((p.val % 2 : ℕ) : ℤ) :=
    chartMajoranaLabel_parity (x, γ)
  rw [Finset.sum_eq_single p]
  · rw [chartConstantSiteVector, if_pos hp, chartCellWeight_mul_chartMajoranaEntry _ _ _ hf,
      chartCellSite_chartMajoranaLabel (x, γ)]
  · intro α _ hne
    by_cases hpa : chartSiteParity x = ((α.val % 2 : ℕ) : ℤ)
    · have hfa : (infraredLabelFlavor α).val ≠ γ.val % 2 := by
        intro hfa
        apply hne
        apply Fin.ext
        have hh : α.val % 2 = p.val % 2 := by exact_mod_cast hpa.symm.trans hp
        change α.val / 2 = γ.val % 2 at hfa
        change p.val / 2 = γ.val % 2 at hf
        omega
      simp [chartMajoranaEntry, hfa]
    · rw [chartConstantSiteVector, if_neg hpa, zero_mul]
  · simp

/-- The full signed zero-momentum determinant of one plaquette in
the doubled cell field units, for either origin parity. -/
theorem chartConstantPlaquette_det (x : Position) :
    (Matrix.of fun i α : Fin 4 => chartConstantSiteVector (x + plaquetteOffset i) α).det = -4 := by
  let S := Matrix.of fun i α : Fin 4 => chartConstantSiteVector (x + plaquetteOffset i) α
  let A := Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ
  have h : S * A = Matrix.of fun i γ : Fin 4 => constantSiteVector (x + plaquetteOffset i) γ := by
    ext i γ
    exact chartConstantSiteVector_reconstruct (x + plaquetteOffset i) γ
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, bare_plaquette_det] at hd
  change S.det * (Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ).det = -16 at hd
  rw [chartMajoranaEntry_det] at hd
  linear_combination hd / 4

/-- The sum of the two plaquette starts in a cell, divided by the cell
area, is the native bare quartic density in doubled field units. -/
theorem chartConstantPlaquette_density (a : ℝ) :
    (2 * plaquetteActivity (bareCoordinate a) *
      ((Matrix.of fun i α : Fin 4 => chartConstantSiteVector (plaquetteOffset i) α).det +
       (Matrix.of fun i α : Fin 4 => chartConstantSiteVector (e₁ + plaquetteOffset i) α).det)) / 2 =
      (bareCoordinate a : ℂ) / 4 := by
  have h := chartConstantPlaquette_det 0
  simp only [zero_add] at h
  rw [h, chartConstantPlaquette_det e₁, plaquetteActivity]
  ring

/-- Quartic normalization and beta commute with the doubled-field
conversion and the same independently read relative ratio. -/
theorem chartQuarticIncrement_div_four (l z w : ℂ) :
    quarticIncrement (l / 4) z (w / 4) = quarticIncrement l z w / 4 := by
  unfold quarticIncrement
  ring

/-- The two native outputs in doubled field units, stated on the
generated potentials. The index-one ratio is read from the first
output and used in the second native preparation and covariance. -/
theorem HasPlaneTrajectory.chartNative_first_two_of_trajectory {a : ℝ} {w : ℕ → ℝ}
    (h : HasPlaneTrajectory a w) :
    let B := planeBare a
    let R₁ := planeFastContribution 0 B
    let U₁ := B + R₁
    let R₂ := planeGroupedFastContribution (fun j => if j = 0 then B else U₁) 1
    let U₂ := planePrepared U₁ + R₂
    (planeNormalizedQuartic U₁ / 4, planeRatio U₁) = ((w 1 : ℂ) / 4, planeRatio R₁) ∧
    (planeNormalizedQuartic U₂ / 4, planeRatio U₂) = ((w 2 : ℂ) / 4, planeRatio R₂) := by
  obtain ⟨h₁, h₂, hw₁, hw₂⟩ := h.first_two_readouts
  dsimp only at h₁ h₂ hw₁ hw₂ ⊢
  have hz₁ := congrArg (fun p : ℂ × ℂ => p.2) h₁
  have hz₂ := congrArg (fun p : ℂ × ℂ => p.2) h₂
  exact ⟨Prod.ext (congrArg (fun t : ℂ => t / 4) hw₁.symm) hz₁,
    Prod.ext (congrArg (fun t : ℂ => t / 4) hw₂.symm) hz₂⟩

/-- The first generated increment in doubled field units has the same
outgoing divisor and one quarter of the native numerator. -/
theorem HasPlaneTrajectory.chartNative_first_increment_of_trajectory {a : ℝ} {w : ℕ → ℝ}
    (h : HasPlaneTrajectory a w) :
    let R := planeFastContribution 0 (planeBare a)
    let z := planeRatio R
    (w 1 : ℂ) / 4 - (bareCoordinate a : ℂ) / 4 =
      ((planeEll R - (bareCoordinate a : ℂ) * (2 * z + z ^ 2)) / 4) / (1 + z) ^ 2 := by
  have hi := h.first_increment
  dsimp only at hi ⊢
  calc
    _ = ((w 1 : ℂ) - (bareCoordinate a : ℂ)) / 4 := by ring
    _ = _ := by rw [hi]; ring

end TiltedIsing.Impl.Reference.GMT17Native
