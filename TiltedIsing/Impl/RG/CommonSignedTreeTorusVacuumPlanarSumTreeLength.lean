-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedGram
import Mathlib.Tactic

/-! # The spatial reserve on the actual selected tree lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Add the length of each selected line in a contraction history.
The row and column deletions are exactly those in the covariance product. -/
@[expose] noncomputable def vacuumPlanarContractionLength :
    {r q : ℕ} → Matrix (Fin q) (Fin q) ℝ → ContractionHistory q r → ℝ
  | 0, _, _, _ => 0
  | _+1, 0, _, h => nomatch h
  | _+1, _+1, d, (i,j,h) =>
      d i j + vacuumPlanarContractionLength (d.submatrix i.succAbove j.succAbove) h

private theorem vacuumPlanarContractionLength_nonneg {r q : ℕ}
    (d : Matrix (Fin q) (Fin q) ℝ) (h : ContractionHistory q r)
    (hd : ∀ i j, 0 ≤ d i j) : 0 ≤ vacuumPlanarContractionLength d h := by
  induction r generalizing q with
  | zero => simp [vacuumPlanarContractionLength]
  | succ r ih =>
    cases q with
    | zero => exact Empty.elim h
    | succ q =>
      rcases h with ⟨i,j,h⟩
      exact add_nonneg (hd i j) (ih _ h (fun a b => hd (i.succAbove a) (j.succAbove b)))

private theorem vacuumPlanar_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- The sum of the lengths can be large even when each line is short.
The product of the line reserves pays the square root of that sum,
without changing any entry of the residual determinant. -/
theorem vacuumPlanar_contractionLength_weight_le_weightedProduct
    {r q : ℕ} (C : Matrix (Fin q) (Fin q) ℂ)
    (d : Matrix (Fin q) (Fin q) ℝ) (h : ContractionHistory q r)
    (hd : ∀ i j, 0 ≤ d i j) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let weighted : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => (Real.exp (κ * Real.sqrt (s*d i j)) : ℂ) * C i j
    Real.exp (κ * Real.sqrt (s * vacuumPlanarContractionLength d h)) *
      ‖contractionCovarianceProduct C h‖ ≤ ‖contractionCovarianceProduct weighted h‖ := by
  induction r generalizing q with
  | zero => simp [vacuumPlanarContractionLength, contractionCovarianceProduct]
  | succ r ih =>
    cases q with
    | zero => exact Empty.elim h
    | succ q =>
      rcases h with ⟨i,j,h⟩
      let ds := d.submatrix i.succAbove j.succAbove
      let Cs := C.submatrix i.succAbove j.succAbove
      have hds (a b) : 0 ≤ ds a b := hd _ _
      have hR := ih Cs ds h hds
      let R := Real.exp (κ * Real.sqrt (s * vacuumPlanarContractionLength ds h))
      let L := Real.exp (κ * Real.sqrt (s * d i j))
      have hsum : Real.exp (κ * Real.sqrt (s * (d i j + vacuumPlanarContractionLength ds h))) ≤ L*R := by
        rw [← Real.exp_add, ← mul_add, mul_add s]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (vacuumPlanar_sqrt_add_le (mul_nonneg hs (hd i j))
            (mul_nonneg hs (vacuumPlanarContractionLength_nonneg ds h hds))) hκ)
      let W : Matrix (Fin q) (Fin q) ℂ :=
        fun a b => (Real.exp (κ * Real.sqrt (s * ds a b)) : ℂ) * Cs a b
      change Real.exp (κ * Real.sqrt (s * (d i j + vacuumPlanarContractionLength ds h))) *
        ‖C i j * contractionCovarianceProduct Cs h‖ ≤
          ‖((L : ℂ) * C i j) * contractionCovarianceProduct W h‖
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ L from Real.exp_nonneg _)]
      refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans ?_
      change (L * R) * (‖C i j‖ * ‖contractionCovarianceProduct Cs h‖) ≤ _
      rw [show (L * R) * (‖C i j‖ * ‖contractionCovarianceProduct Cs h‖) =
        (L * ‖C i j‖) * (R * ‖contractionCovarianceProduct Cs h‖) by ring]
      exact mul_le_mul_of_nonneg_left hR (by unfold L; positivity)

/-- A common weighted absolute majorant bounds the long rows
separately. The length function includes any internal connecting trees
used in the row definition. -/
theorem vacuumPlanar_longTree_mass_le_of_weightedMajorant {I : Type*}
    (row : I → ℂ) (length major : I → ℝ) {κ b N s : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hmajor : Summable major)
    (hrow : ∀ i, Real.exp (κ * Real.sqrt (s * length i)) * ‖row i‖ ≤ major i) :
    let L := {i : I // b * N ≤ length i}
    Summable (fun i : L => ‖row i.val‖) ∧
      (∑' i : L, ‖row i.val‖) ≤ (∑' i, major i) * Real.exp (-(κ * Real.sqrt (s * (b*N)))) := by
  intro L
  let a := κ * Real.sqrt (s * (b*N))
  have hnorm (i : L) : ‖row i.val‖ ≤ Real.exp (-a) * major i.val := by
    have hExp : Real.exp a ≤ Real.exp (κ * Real.sqrt (s * length i.val)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left i.property hs)) hκ)
    have hle := (mul_le_mul_of_nonneg_right hExp (norm_nonneg (row i.val))).trans (hrow i.val)
    rw [Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos a)).mpr hle
  have h₀ (i : I) : 0 ≤ major i := (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (hrow i)
  have hE := (hmajor.subtype {i : I | b * N ≤ length i}).mul_left (Real.exp (-a))
  have h := hE.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  refine ⟨h,(h.tsum_le_tsum hnorm hE).trans ?_⟩
  rw [tsum_mul_left, mul_comm (∑' i, major i)]
  exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le major {i : I | b * N ≤ length i} h₀ hmajor) (Real.exp_nonneg _)

end TiltedIsing.Impl.RG.Packet3

