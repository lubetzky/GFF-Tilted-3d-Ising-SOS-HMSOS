-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import Mathlib.Tactic

/-! # Independence of the signed planar vacuum from its Gram normalization -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped Classical

private theorem vacuumCovarianceProduct_smul {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (a : ℂ) (h : ContractionHistory q r) :
    contractionCovarianceProduct (a • C) h = a^r * contractionCovarianceProduct C h := by
  induction r generalizing q with
  | zero => simp [contractionCovarianceProduct]
  | succ r ih =>
    cases q with
    | zero => exact nomatch h
    | succ q =>
      rcases h with ⟨i, j, h⟩
      change (a • C) i j * contractionCovarianceProduct ((a • C).submatrix i.succAbove j.succAbove) h = _
      rw [show (a • C).submatrix i.succAbove j.succAbove = a • C.submatrix i.succAbove j.succAbove from
        by ext; rfl, ih]
      simp only [contractionCovarianceProduct, Matrix.smul_apply, smul_eq_mul, pow_succ]
      ring

private theorem vacuumCumulant_smul {r q n : ℕ}
    (U : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)) (hU : ∀ i, Even (U.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (a : ℂ) :
    renormalizedVertexCumulant U (a • C) = a^q * renormalizedVertexCumulant U C := by
  rw [renormalizedVertexCumulant_eq_sum_sourceRGWickHistory U hU,
    renormalizedVertexCumulant_eq_sum_sourceRGWickHistory U hU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  let S := h.1.val
  let b := U.blackVertex
  let w := U.whiteVertex
  let H := h.2.val
  change sourceRGWickHistorySign U h * sourceShellHistoryValue S b w H (a • C) =
    a^q * (sourceRGWickHistorySign U h * sourceShellHistoryValue S b w H C)
  rw [sourceShellHistoryValue, sourceShellHistoryValue, vacuumCovarianceProduct_smul,
    referencePlanar_residualIntegral_smul]
  rw [show a^q = a^S.toList.length * a^(q - S.toList.length) by
    rw [← pow_add, Nat.add_sub_of_le (contractionHistory_le H)]]
  ring

private theorem vacuumUnitPairing_gram
    {s c d : ℝ} (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    {q : ℕ} (z : Fin (q+q) → JetLeg × (ℤ × ℤ)) :
    jetKernelOneStepCovariance (jetKernelOneStepUnitPairing s c g) z =
      ((d : ℂ) / (c : ℂ)) • jetKernelOneStepCovariance (jetKernelOneStepUnitPairing s d g) z := by
  ext i j
  simp only [jetKernelOneStepCovariance, jetKernelOneStepUnitPairing, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hc.ne',
    Complex.ofReal_ne_zero.mpr hd.ne']

private theorem vacuumColour_gram
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) {ρ s c d : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (degree : Fin (r+1) → ℕ)
    (heven : ∀ i, Even (degree i + 2))
    (col : (i : Fin (r+1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r+1) → JetKernel p) :
    witnessLastModePlanarVacuumColour D g ρ s c degree col bulk =
      witnessLastModePlanarVacuumColour D g ρ s d degree col bulk := by
  let slot := (jetKernelOneStepInputEnum (fun i => degree i + 2)).symm
  let role := firstTreeChoiceRole (fun j => col (slot j).1 (slot j).2) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => degree i + 2))
      (firstTreeBalancedRoleEnum role hb)
    have hlen (i : Fin (r+1)) : (a.words i).length = degree i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    have hA (i : Fin (r+1)) : Even (a.words i).length := hlen i ▸ heven i
    unfold witnessLastModePlanarVacuumColour
    dsimp only [role, slot, q] at hb
    simp only [dite_eq_left hb]
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro z
    rw [vacuumUnitPairing_gram hs hc hd, vacuumCumulant_smul _ hA]
    have hfac : ((c : ℂ) / (ρ : ℂ)^2)^q * ((d : ℂ) / (c : ℂ))^q =
        ((d : ℂ) / (ρ : ℂ)^2)^q := by
      rw [← mul_pow, show (c : ℂ) / (ρ : ℂ)^2 * ((d : ℂ) / (c : ℂ)) =
        (d : ℂ) / (ρ : ℂ)^2 by field_simp [Complex.ofReal_ne_zero.mpr hρ.ne',
          Complex.ofReal_ne_zero.mpr hc.ne']]
    rw [← hfac]
    ring
  · dsimp only [role, slot, q] at hb
    simp only [witnessLastModePlanarVacuumColour, dite_eq_right hb]

/-- The ordinary contribution at each vacuum order is independent of the
positive Gram constant. The covariance factor at each contracted pair cancels
its matching factor outside the signed cumulant before any sum is taken.
This permits the planar and finite-torus estimates to use separate valid
Gram majorants without changing the bulk normalization (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalT3_nativePlanarVacuumOrder_gram (D : AdaptedInfraredCutoffData)
    (g : Fin 2 → ℝ × ℝ → ℂ) {ρ s c d : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    {p : Fin 2 → ℝ × ℝ} (r : ℕ) (V : JetKernel p) :
    witnessLastModePlanarVacuumOrder D g ρ s c r V =
      witnessLastModePlanarVacuumOrder D g ρ s d r V := by
  unfold witnessLastModePlanarVacuumOrder
  apply tsum_congr
  intro degree
  unfold witnessLastModePlanarVacuumDegrees
  split
  · rename_i heven
    exact Finset.sum_congr rfl fun col _ => vacuumColour_gram D g hρ hs hc hd degree heven col _
  · rfl

end TiltedIsing.Impl.RG.Packet3
