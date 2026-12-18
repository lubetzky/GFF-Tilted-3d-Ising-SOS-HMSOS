-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSupportTransport
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedProfile

/-! # Reserved external budgets of the moving ultraviolet step

The marked and unmarked sums use a single reserved spatial exponent
on the actual moving quotient rows (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

private theorem moving_sum_coloured {Q : Type*} [Fintype Q] [inst : Fintype (Q × Bool)]
    (f : Q → ℝ) (b : Bool) :
    (∑ z : Q × Bool, if z.2 = b then f z.1 else 0) = ∑ z : Q, f z := by
  have h : @Finset.univ _ inst = @Finset.univ _ (instFintypeProd Q Bool) := by
    ext z
    simp
  rw [h]
  cases b <;> simp [Fintype.sum_prod_type]

/-- Opposite Fourier characters use opposite displacements. Both give
the same centred row with the full square-root distance. -/
private theorem moving_sum_modeDisplacement {T : RGTorusShape}
    (s : ℝ) (c : HexCoord ⧸ rgPeriodLattice T.basis)
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) (rev : Bool) :
    let m := torusFirstStepModeQuotientEquiv T
    (∑ z, ‖f (if rev then m c - m z else m z - m c)‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) c z)) =
      ∑ q, Real.exp (s * Real.sqrt (1 + infraredTorusDistance
        (torusFirstStepModePeriodLattice T) q)) * ‖f q‖ := by
  intro m
  cases rev
  · apply Fintype.sum_equiv (m.toEquiv.trans (Equiv.subRight (m c)))
    intro z
    change ‖f (m z - m c)‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) c z) =
      Real.exp (s * Real.sqrt (1 + infraredTorusDistance _ (m z - m c))) * ‖f (m z - m c)‖
    rw [torusFirstTrees_quotientEdgeCost_comm _ c z, ← torusFirstStep_modeEdgeCost_eq T z c]
    unfold torusFirstTreesQuotientEdgeCost
    exact mul_comm _ _
  · apply Fintype.sum_equiv (m.toEquiv.trans (Equiv.subLeft (m c)))
    intro z
    change ‖f (m c - m z)‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) c z) =
      Real.exp (s * Real.sqrt (1 + infraredTorusDistance _ (m c - m z))) * ‖f (m c - m z)‖
    rw [← torusFirstStep_modeEdgeCost_eq T c z]
    unfold torusFirstTreesQuotientEdgeCost
    exact mul_comm _ _

private theorem moving_fullDistance_row_le {Γ : AddSubgroup HexCoord} [Fintype (HexCoord ⧸ Γ)]
    (s : ℝ) (hs : 0 ≤ s) (f : (HexCoord ⧸ Γ) → ℂ) :
    (∑ q, Real.exp (s * Real.sqrt (1 + infraredTorusDistance Γ q)) * ‖f q‖) ≤
      Real.exp s * firstStepTorusWeightedNorm Γ s f := by
  unfold firstStepTorusWeightedNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hd : 0 ≤ infraredTorusDistance Γ q := infraredTorusDistance_nonneg Γ q
  have h : Real.sqrt (1 + infraredTorusDistance Γ q) ≤ 1 + Real.sqrt (infraredTorusDistance Γ q) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg (infraredTorusDistance Γ q)]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h hs

/-- The balanced moving row, before paying the unit contribution of the
support-tree distance. White fields are unchanged, while black fields
are multiplied by their original patch column. -/
@[expose] noncomputable def torusFirstTreesMovingPatchExternalRow
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (x : FirstTreePatchLabel n)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℂ :=
  let M := torusFirstStepModeQuotientEquiv T
  let f := torusFirstStepMovingPeriodicRow T y m
  if x.2 then f q else
    ∑ j, K x.1.1 j x.1.2 *
      f (q + M (torusFirstTreesFatColumnCentre (S x.1.1) x.1.2) -
        M ((S x.1.1).black j).val.1)

/-- A common reserved row controls the transformed external leg sum
and its pointwise cost at a pinned output. -/
theorem torusFirstTrees_movingExternal_markedBudgets
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (T : RGTorusShape) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (s ε : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (x : FirstTreePatchLabel n) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let e := torusFirstTreesMovingPatchExternalVector ST y m rB rW out
    let cost j := torusFirstTreesQuotientEdgeCost Γ (torusFirstTreesSelectedSite Γ S x).1 (out j).1
    let f := torusFirstTreesTransformExternal K e x
    let q := 2*s + ε
    let B := (if x.2 then rW else rB) * (Real.exp q *
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) q
        (torusFirstTreesMovingPatchExternalRow ST K y m x))
    0 ≤ B ∧ (∑ j, ‖f j‖ * Real.exp (2*s * cost j)) ≤ B ∧
      ∀ j, ‖f j‖ * Real.exp (2*s * cost j) ≤ B * Real.exp (-ε * cost j) := by
  classical
  intro Γ ST K e cost f q B
  let M := torusFirstStepModeQuotientEquiv T
  let z := (torusFirstTreesSelectedSite Γ S x).1
  let row := torusFirstTreesMovingPatchExternalRow ST K y m x
  let r := if x.2 then rW else rB
  let F (v : HexCoord ⧸ Γ) := ‖row (if x.2 then M z - M v else M v - M z)‖ *
    Real.exp (q * torusFirstTreesQuotientEdgeCost Γ z v)
  have hz := torusFirstTrees_movingSelectedSite_eq T a b P S hB hW x
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; split <;> assumption
  have hrow : (∑ j, ‖f j‖ * Real.exp (q * cost j)) ≤ B := by
    calc
      _ = ∑ v : QuotientHexVertex Γ, if v.2 = !x.2 then r * F v.1 else 0 := by
        apply Fintype.sum_equiv out
        intro j
        by_cases hx : x.2 = true
        · have hz' : z = ((ST x.1.1).white x.1.2).val.1 := by
            simpa only [hx, ite_true] using congrArg Prod.fst hz
          by_cases hj : (out j).2 = false
          · simp [f, e, torusFirstTreesTransformExternal, torusFirstTreesMovingPatchExternalVector,
              torusFirstTreesMovingSiteVector, torusFirstTreesMovingPatchExternalRow, hx, hj, cost,
              r, F, row, z, M, hz', abs_of_nonneg hrW, mul_assoc]
          · simp [f, e, torusFirstTreesTransformExternal, torusFirstTreesMovingPatchExternalVector,
              torusFirstTreesMovingSiteVector, hx, hj]
        · have hx' : x.2 = false := Bool.eq_false_iff.mpr hx
          have hc : (torusFirstTreesFatColumnSite (ST x.1.1) x.1.2).1 =
              torusFirstTreesFatColumnCentre (ST x.1.1) x.1.2 := by
            dsimp [torusFirstTreesFatColumnSite, torusFirstTreesFatColumnCentre]
            split <;> rfl
          have hz' : z = torusFirstTreesFatColumnCentre (ST x.1.1) x.1.2 := by
            exact (by simpa only [hx', ite_false, Bool.false_eq_true] using congrArg Prod.fst hz :
              z = (torusFirstTreesFatColumnSite (ST x.1.1) x.1.2).1).trans hc
          by_cases hj : (out j).2 = true
          · have hf : f j = -(rB : ℂ) * row (M (out j).1 - M z) := by
              simp only [f, torusFirstTreesTransformExternal, hx', Bool.false_eq_true, ite_false,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e,
                torusFirstTreesMovingPatchExternalVector, torusFirstTreesMovingSiteVector,
                hj, ite_true, Equiv.apply_symm_apply, row, torusFirstTreesMovingPatchExternalRow,
                ← hz', sub_add_cancel, Finset.mul_sum, M]
              apply Finset.sum_congr rfl
              intro i _
              ring
            rw [hf]
            simp [hx', hj, F, cost, r, z, abs_of_nonneg hrB, mul_assoc]
          · simp [f, e, torusFirstTreesTransformExternal, torusFirstTreesMovingPatchExternalVector,
              torusFirstTreesMovingSiteVector, hx', hj]
      _ = r * ∑ v : HexCoord ⧸ Γ, F v := by
        rw [show (∑ v : QuotientHexVertex Γ, if v.2 = !x.2 then r * F v.1 else 0) =
          ∑ v : HexCoord ⧸ Γ, r * F v from moving_sum_coloured (fun v => r * F v) (!x.2),
          Finset.mul_sum]
      _ ≤ B := by
        dsimp [B]
        apply mul_le_mul_of_nonneg_left _ hr
        exact (le_of_eq (moving_sum_modeDisplacement q z row x.2)).trans
          (moving_fullDistance_row_le q hq row)
  refine ⟨(Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans hrow, ?_, ?_⟩
  · refine (Finset.sum_le_sum fun j _ => ?_).trans hrow
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [q]; linarith) (Real.sqrt_nonneg _)
  · exact torusFirstTrees_pin_le_of_reservedExternalRow cost f (2*s) ε B hrow

end TiltedIsing.Impl.RG
