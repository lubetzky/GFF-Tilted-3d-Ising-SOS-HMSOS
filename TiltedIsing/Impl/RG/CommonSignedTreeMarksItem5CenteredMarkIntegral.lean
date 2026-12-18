-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredLocalMarks

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Separate forest integrals for the actual centered marks

A marked entry includes its interpolation integral. Its final forest
integral is taken with the same original tree as the child and line marks.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_continuous_integratedEntry {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {d : ℕ}
    (B B' : X → Matrix (Fin d) (Fin d) ℂ) (hB : Continuous B) (hB' : Continuous B')
    (i j : Fin d) : Continuous (fun x => item5IntegratedEntry (B x) (B' x) i j) := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    let f (x : X) (t : ℝ) :=
      jetGramEntryMark (B x + (t : ℂ) • (B' x - B x)) (B' x - B x) i j
    have hf : Continuous f.uncurry := by
      unfold Function.uncurry f jetGramEntryMark
      have hΔ : Continuous (fun y : X × ℝ => B' y.1 - B y.1) :=
        (hB'.comp continuous_fst).sub (hB.comp continuous_fst)
      have hM : Continuous (fun y : X × ℝ => B y.1 + (y.2 : ℂ) • (B' y.1 - B y.1)) :=
        (hB.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).smul hΔ)
      apply Continuous.mul
      · exact continuous_const.mul (hΔ.matrix_elem i j)
      · exact ((hM.matrix_submatrix _ _)).matrix_det
    have hi : Continuous (fun x => ∫ t in Set.Icc (0 : ℝ) 1, f x t) :=
      continuous_parametric_integral_of_continuous hf isCompact_Icc
    simpa only [item5IntegratedEntry, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc, f] using hi

private theorem item5_continuous_residual {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (C : Matrix (Fin q) (Fin q) ℂ) :
    Continuous (fun u => wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val) := by
  classical
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp h.1.property).1
  apply continuous_matrix
  intro i j
  let b := contractionResidualBlack h.2.val i
  let w := contractionResidualWhite h.2.val j
  have hE := (continuous_forestInterpolation hac (a.blackVertex b) (a.whiteVertex w)).comp
    (continuous_forestEdgeParameters (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val)
  exact (Complex.continuous_ofReal.comp hE).mul_const (C b w)

/-- Every atom is integrable over the original forest cube, including an
entry whose signed cofactor vanishes at a singular interpolated matrix. -/
theorem item5_wickMarkValue_integrableOn {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ)
    (mark : Item5WickMark h) :
    IntegrableOn (fun u => item5WickMarkValue a h u C C' K K' mark)
      (Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1)) := by
  apply Continuous.integrableOn_Icc
  have hB := item5_continuous_residual a h C
  have hB' := item5_continuous_residual a h C'
  rcases mark with i | i | ⟨i, j⟩
  · exact continuous_const.mul hB.matrix_det
  · exact continuous_const.mul hB.matrix_det
  · exact continuous_const.mul (item5_continuous_integratedEntry _ _ hB hB' i j)

/-- Reconstruction as a sum of separately integrated, signed marked
occurrences. This is the local sum on which to take absolute mass. -/
theorem item5_centeredRowChange_eq_sum_markIntegrals {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) :
    let child i := item5CenteredChild a mask (U i) i z
    let child' i := item5CenteredChild a mask (U' i) i z
    let C := item5CenteredCovariance g (fun i => (child i).1) z
    let C' := item5CenteredCovariance g' (fun i => (child' i).1) z
    item5CenteredRowChange a h mask g g' U U' z =
      (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
        (∑ mark : Item5WickMark h,
          ∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            item5WickMarkValue a h u C C' (fun i => (child i).2) (fun i => (child' i).2) mark) *
        (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
          (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n)) := by
  intro child child' C C'
  refine (item5_centeredRowChange_eq_integrated_marks a h mask g g' U U' z).trans ?_
  rw [integral_finsetSum _ (fun mark _ => item5_wickMarkValue_integrableOn a h C C' _ _ mark)]

end TiltedIsing.Impl.RG.Packet3
