-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalHistoryPatch
import Mathlib.Tactic

/-! # Transport of principal section Gram vectors to native patch slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Matrix Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
open scoped InnerProductSpace

/-- Pull the section correction back to the two original patch slots
and apply the original left patch. The two unit gauges do not spend a
norm reserve, and the torus patch row mass costs at most three.
Both factorizations use the same right vector. -/
theorem uvPrincipalPatch_pullback_and_left_gram
    {T : RGTorusShape} {V I J H : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v)) (e : Fin p ≃ Σ v, Fin (n v))
    (weight : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ d, ‖y d‖ = 1)
    (C : Matrix I J ℂ) (U : I → H) (W : J → H) (hC : ∀ i j, C i j = ⟪U i,W j⟫_ℂ)
    (left : Fin p → I) (right : Fin p → J) (g h : Fin p → ℂ)
    (hg : ∀ i, ‖g i‖ = 1) (hh : ∀ j, ‖h j‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hU : ∀ i, ‖U i‖ ≤ a) (hW : ∀ j, ‖W j‖ ≤ b) :
    let A := vacuumFirstChangeLeftPatch P e weight y
    let J' : Matrix (Fin p) (Fin p) ℂ := fun i j => g i * C (left i) (right j) * h j
    ∃ U' U'' W' : Fin p → H,
      (∀ i j, J' i j = ⟪U' i,W' j⟫_ℂ) ∧
      (∀ i j, (A * J') i j = ⟪U'' i,W' j⟫_ℂ) ∧
      (∀ i, ‖U' i‖ ≤ a) ∧ (∀ i, ‖U'' i‖ ≤ 3*a) ∧ (∀ j, ‖W' j‖ ≤ b) := by
  intro A J'
  let U' i := star (g i) • U (left i)
  let W' j := h j • W (right j)
  let U'' i := ∑ l, star (A i l) • U' l
  have hU' i : ‖U' i‖ ≤ a := by
    simpa only [U', norm_smul, norm_star, hg, one_mul] using hU (left i)
  have hW' j : ‖W' j‖ ≤ b := by
    simpa only [W', norm_smul, hh, one_mul] using hW (right j)
  have hJ i j : J' i j = ⟪U' i,W' j⟫_ℂ := by
    simp only [J', U', W', inner_smul_left, inner_smul_right, starRingEnd_apply, star_star, hC]
    ring
  refine ⟨U', U'', W', hJ, ?_, hU', ?_, hW'⟩
  · intro i j
    simp only [Matrix.mul_apply, hJ, U'', sum_inner, inner_smul_left, starRingEnd_apply, star_star]
  · intro i
    have hrow := (vacuumFirstChangeLeftPatch_bounds P e weight y hy).1 i
    calc
      ‖U'' i‖ ≤ ∑ l, ‖star (A i l) • U' l‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖A i l‖ * a := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_smul, norm_star]
        exact mul_le_mul_of_nonneg_left (hU' l) (norm_nonneg _)
      _ = (∑ l, ‖A i l‖) * a := by rw [Finset.sum_mul]
      _ ≤ 3*a := mul_le_mul_of_nonneg_right hrow ha

/-- The two Gram factorizations on the exact native patch pullback
of the principal section correction. The row and column maps go
through the original patch occurrences and can repeat a quotient site
at different endpoints. -/
theorem uvPrincipalMatchedPatch_correctionGram_of_sectionGram
    {T : RGTorusShape} {V H : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p m : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v)) (e : Fin p ≃ Σ v, Fin (n v))
    (weight : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ d, ‖y d‖ = 1)
    (o : X[T] → HexCoord) (loc : HexVertex → Fin m)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (U W : Fin m → H) (hC : ∀ i j, C i j = ⟪U i,W j⟫_ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hU : ∀ i, ‖U i‖ ≤ a) (hW : ∀ j, ‖W j‖ ≤ b) :
    let A := vacuumFirstChangeLeftPatch P e weight y
    let x (i : Fin p) := ((P (e i).1).white (e i).2).val.1
    let z (j : Fin p) := ((P (e j).1).black (e j).2).val.1
    let J' := (physicalT3MatchedSiteCovariance y o loc C).submatrix
      (fun i => (rgBerezinCoordinateIndex T).symm (x i)) (fun j => (rgBerezinCoordinateIndex T).symm (z j))
    ∃ U' U'' W' : Fin p → H,
      (∀ i j, J' i j = ⟪U' i,W' j⟫_ℂ) ∧
      (∀ i j, (A * J') i j = ⟪U'' i,W' j⟫_ℂ) ∧
      (∀ i, ‖U' i‖ ≤ a) ∧ (∀ i, ‖U'' i‖ ≤ 3*a) ∧ (∀ j, ‖W' j‖ ≤ b) := by
  intro A x z J'
  let left i := loc (whiteVertex (o (x i)))
  let right j := loc (blackVertex (o (z j)))
  let g i := torusFirstTreesWhiteSiteGauge y (o (x i))
  let h j := torusFirstTreesBlackSiteGauge y (o (z j))
  have hmode : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hg (i : Fin p) : ‖g i‖ = 1 := by
    simp only [g, torusFirstTreesWhiteSiteGauge, norm_mul, norm_inv, hmode,
      torusFirstStepOrientationCharacter_norm, inv_one, one_mul, mul_one]
  have hh (j : Fin p) : ‖h j‖ = 1 := by
    simp only [h, torusFirstTreesBlackSiteGauge, norm_mul, norm_inv, hmode,
      torusFirstStepOrientationCharacter_norm, inv_one, one_mul, mul_one]
  have hJ : J' = (fun i j => g i * C (left i) (right j) * h j : Matrix (Fin p) (Fin p) ℂ) := by
    funext i j
    simp only [J', Matrix.submatrix_apply, physicalT3MatchedSiteCovariance, Equiv.apply_symm_apply,
      left, right, g, h]
  rw [hJ]
  exact uvPrincipalPatch_pullback_and_left_gram P e weight y hy C U W hC left right g h hg hh ha hU hW

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

