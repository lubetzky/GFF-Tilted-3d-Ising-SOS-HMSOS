-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVFootprint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # Length split on the source-free, root-pinned ultraviolet fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

noncomputable section

/-- Reindex the root-pinned endpoint shifts by the shifts of the ordered
selected lines. This uses the root endpoint of the original history. -/
@[expose] def vacuumPinnedLineLiftEquiv
    {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (left : Fin tree.toList.length → Fin (k+1)) (root : Fin (k+1)) (t : Γ) :
    {u : Fin (k+1) → Γ // u root = t} ≃ (Fin tree.toList.length → Γ) :=
  let e : {u : Fin (k+1) → Γ // u root = t} ≃
      VacuumSourceLifts Γ (m := 0) (fun _ => root) (fun _ => -t) :=
    { toFun := fun u => ⟨(u.val, Fin.elim0), fun j => by
        have hj : j = 0 := Fin.eq_zero j
        subst j
        simp [u.property]⟩
      invFun := fun u => ⟨u.val.1, by simpa using u.property 0⟩
      left_inv := fun _ => rfl
      right_inv := fun u => Subtype.ext (Prod.ext rfl (funext fun j => Fin.elim0 j)) }
  e.trans (vacuumSourceLifts_equiv tree htree left (fun _ => root) (fun _ => -t))

/-- The selected image is the black endpoint shift minus the white
endpoint shift, in the original contraction orientation. -/
theorem vacuumPinnedLineLiftEquiv_apply
    {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (left right : Fin tree.toList.length → Fin (k+1))
    (hends : ∀ l, s(left l, right l) = s((tree.toList.get l).1.1, (tree.toList.get l).1.2))
    (root : Fin (k+1)) (t : Γ) (u : {u : Fin (k+1) → Γ // u root = t})
    (l : Fin tree.toList.length) :
    vacuumPinnedLineLiftEquiv tree htree left root t u l = u.val (left l) - u.val (right l) := by
  unfold vacuumPinnedLineLiftEquiv
  exact vacuumSourceLifts_equiv_apply tree htree left right hends _ _ _ l

/-- Short source-free lifts are precisely the minimizing lift if it is
strictly below the cutoff. The cutoff may be any positive number up to
a quarter of the systole. The long complementary lifts spend the
corresponding spatial reserve in the same internal and selected lengths. -/
theorem vacuumPinnedLineLift_lengthSplit
    {ι ν U : Type*} [Fintype ι] [Fintype ν] (T : RGTorusShape)
    (e : U ≃ (ι → rgPeriodLattice T.basis)) (d : ι → HexCoord)
    (internal : ν → ℝ) (hinternal : ∀ v, 0 ≤ internal v)
    (cutoff s : ℝ) (hs : 0 ≤ s) (hcutoff : cutoff ≤ vacuumTreeSystole T / 4) :
    let line (u : U) l := momentumNorm (rgIntegerDisplacement (d l + (e u l).val))
    let shortLift := e.symm fun l => vacuumTreeShortestShift (rgPeriodLattice T.basis) (d l)
    let length u := (∑ v, internal v) + ∑ l, line u l
    (∀ u, length shortLift ≤ length u) ∧
    (∀ u, length u < cutoff ↔ u = shortLift ∧ length shortLift < cutoff) ∧
    (∀ u, cutoff ≤ length u → Real.sqrt (s * cutoff) ≤
      (∑ v, Real.sqrt (s * internal v)) + ∑ l, Real.sqrt (s * line u l)) := by
  intro line shortLift length
  have hMin (u : U) : length shortLift ≤ length u := by
    unfold length line shortLift
    simp only [Equiv.apply_symm_apply]
    exact add_le_add_right (Finset.sum_le_sum fun l _ =>
      vacuumTreeShortestShift_length_le (rgPeriodLattice T.basis) (d l) (e u l)) _
  refine ⟨hMin, ?_, ?_⟩
  · intro u
    constructor
    · intro h
      refine ⟨e.injective (funext fun l => ?_), (hMin u).trans_lt h⟩
      have hle : line u l ≤ length u :=
        (Finset.single_le_sum (fun j _ => momentumNorm_nonneg
          (rgIntegerDisplacement (d j + (e u j).val))) (Finset.mem_univ l)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => hinternal v))
      have hline : 0 ≤ line u l := momentumNorm_nonneg _
      have htwice : 2 * line u l < vacuumTreeSystole T := by linarith
      change e u l = e (e.symm (fun j =>
        vacuumTreeShortestShift (rgPeriodLattice T.basis) (d j))) l
      rw [Equiv.apply_symm_apply]
      exact (vacuumTreeShortestShift_eq_of_short T (d l) (e u l) htwice).symm
    · rintro ⟨rfl, h⟩
      exact h
  · intro u hu
    let x : ν ⊕ ι → ℝ := Sum.elim internal (line u)
    have hNonneg (i : ν ⊕ ι) : 0 ≤ x i := by
      rcases i with v | l
      · exact hinternal v
      · exact momentumNorm_nonneg _
    have hLength : (∑ i, x i) = length u := Fintype.sum_sum_type _
    have h := finiteVolumeWinding_sqrt_length_le Finset.univ s x (fun _ => s)
      hs (fun i _ => hNonneg i) (fun _ _ => le_rfl) cutoff (hLength ▸ hu)
    rw [Fintype.sum_sum_type] at h
    exact h

end

end TiltedIsing.Impl.RG.Packet3
