-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
public import TiltedIsing.Impl.RG.SelectedPatchMatrix
public import TiltedIsing.Impl.RG.MultiscaleRecursion
import Mathlib.Tactic

/-! # Nonprincipal source images and the rooted spatial weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem allWord_reflectedDisplacement_add (a b t : ℤ × ℤ) :
    rgIntegerDisplacement (selectedPatchFourierCoord (a+b)+t) =
      rgIntegerDisplacement (selectedPatchFourierCoord a+t) +
        rgIntegerDisplacement (selectedPatchFourierCoord b) := by
  ext <;> simp [rgIntegerDisplacement,selectedPatchFourierCoord] <;> ring

/-- A single nonprincipal labelled image suffices to force a long
separation from the pinned first source. This bound uses the same
reflected and translated positions as the rooted allocation estimate.
The required separation of the original marks depends only on their
maximum displacement from the first mark. -/
theorem allWord_nonprincipalImage_diameter_lower_of_periodBound
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    {d : ℝ}
    (hPeriod : ∀ p : rgPeriodLattice T.basis, p ≠ 0 →
      d ≤ ‖rgIntegerDisplacement (selectedPatchFourierCoord p.val)‖)
    (hClose : ∀ i : Fin m,
      ‖rgIntegerDisplacement (selectedPatchFourierCoord (w i.succ).1) -
        rgIntegerDisplacement (selectedPatchFourierCoord (w 0).1)‖ ≤ d/2)
    (γ : Fin m → rgPeriodLattice T.basis) (hγ : γ ≠ 0) (t : Pt) :
    d/2 ≤ Metric.diam (Set.range fun i =>
      rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ i).1+t)) := by
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra! hh
    exact hγ (funext hh)
  let x (j : Fin (m+1)) :=
    rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ j).1+t)
  let a (j : Fin (m+1)) := rgIntegerDisplacement (selectedPatchFourierCoord (w j).1)
  let p := rgIntegerDisplacement (selectedPatchFourierCoord (γ i).val)
  have hAt (j : Fin (m+1)) :
      rgIntegerDisplacement (selectedPatchFourierCoord (w j).1+t) = a j + rgIntegerDisplacement t := by
    ext <;> simp [a,rgIntegerDisplacement]
  have hFirst : x 0 = a 0 + rgIntegerDisplacement t := by
    unfold x
    simpa only [vacuumLiftedSourceEdge,Fin.cons_zero,ZeroMemClass.coe_zero,add_zero] using hAt 0
  have hOther : x i.succ = (a i.succ + rgIntegerDisplacement t) + p := by
    unfold x
    simp only [vacuumLiftedSourceEdge, Fin.cons_succ, allWord_reflectedDisplacement_add,hAt,p]
  have hDiff : p = (x i.succ - x 0) - (a i.succ - a 0) := by
    rw [hFirst,hOther]
    abel
  have hD : ‖x i.succ - x 0‖ ≤ Metric.diam (Set.range x) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded
      (Set.mem_range_self _) (Set.mem_range_self _)
  have hp : d ≤ ‖p‖ := hPeriod _ hi
  have hpa : ‖p‖ ≤ ‖x i.succ - x 0‖ + ‖a i.succ - a 0‖ :=
    hDiff.symm ▸ norm_sub_le _ _
  linarith [hClose i]

end TiltedIsing.Impl.RG.Packet3

