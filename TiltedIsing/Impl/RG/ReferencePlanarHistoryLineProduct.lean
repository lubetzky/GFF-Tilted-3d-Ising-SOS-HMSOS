-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLift
public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # Selected shell lines of an actual BBF history in pinned coordinates -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Each selected black–white difference is its oriented tree
coordinate, with the offset given by the two incoming positions. -/
theorem referencePlanar_historyLine_displacement
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (u : Fin (q+q+n) → ℝ × ℝ)
    (z : Fin (r+1) → ℝ × ℝ) :
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent G hc root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (j : Fin S.toList.length) :=
      Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding H.2.val j))
    let w (j : Fin S.toList.length) :=
      Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding H.2.val j))
    ∀ i : I,
      let d := u (b (k i)) - u (w (k i))
      (u (b (k i)) + z (a.owner (b (k i)))) - (u (w (k i)) + z (a.owner (w (k i)))) =
        if a.owner (b (k i)) = i.val then z i.val + (d - z (p i))
        else z (p i) + (d - z i.val) := by
  intro S G hc I p k b w i d
  have he : (a.owner (b (k i)) = i.val ∧ a.owner (w (k i)) = p i) ∨
      (a.owner (b (k i)) = p i ∧ a.owner (w (k i)) = i.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
      a.blackVertex a.whiteVertex H.2 i)
  rcases he with ⟨hb, hw⟩ | ⟨hb, hw⟩
  · rw [ite_eq_left hb, hb, hw]
    unfold d
    abel
  · have hne : a.owner (b (k i)) ≠ i.val := by
      rw [hb]
      exact (renormalizedAnchorParent_adj G hc root i).ne.symm
    rw [ite_eq_right hne, hb, hw]
    unfold d
    abel

/-- The shell covariance product uses exactly one selected line per
nonroot vertex. The identity holds for any displacement kernel and
keeps the selected black and white slots in their original order. -/
theorem referencePlanar_historyLine_covarianceProduct
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (u : Fin (q+q+n) → ℝ × ℝ)
    (z : Fin (r+1) → ℝ × ℝ) (K : Fin q → Fin q → (ℝ × ℝ) → ℂ) :
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent G hc root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (j : Fin q) := Fin.castAdd n (Fin.castAdd q j)
    let w (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let C : Matrix (Fin q) (Fin q) ℂ := fun j l => K j l
      ((u (b j) + z (a.blackVertex j)) - (u (w l) + z (a.whiteVertex l)))
    let D (i : I) :=
      let d := u (b (ib (k i))) - u (w (iw (k i)))
      if a.blackVertex (ib (k i)) = i.val then z i.val + (d - z (p i))
      else z (p i) + (d - z i.val)
    contractionCovarianceProduct C H.2.val = ∏ i : I, K (ib (k i)) (iw (k i)) (D i) := by
  classical
  intro S G hc I p k ib iw b w C D
  rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
  symm
  apply Fintype.prod_equiv k
  intro i
  change K (ib (k i)) (iw (k i)) (D i) = C (ib (k i)) (iw (k i))
  exact congrArg (K (ib (k i)) (iw (k i)))
    (referencePlanar_historyLine_displacement a H root u z i).symm

/-- The torus occurrence covariance over the single band `(h-1,h]`
is the signed black–white displacement kernel of that shell. -/
theorem referencePlanar_torusOccurrenceCovariance_singleShell
    {q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ x y =
      fun i j => if χ i = ψ j then
        -referenceDensityFiniteTorusShellKernel L hL M h (χ i) (x i - y j) else 0 := by
  ext i j
  rw [referenceUV_torusOccurrenceCovariance_eq_band]
  simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply, referenceUV_spatialBand,
    Finset.sum_range_one, Nat.cast_zero, add_zero]
  rw [show h - 1 + 1 = h by omega]

end TiltedIsing.Impl.RG
