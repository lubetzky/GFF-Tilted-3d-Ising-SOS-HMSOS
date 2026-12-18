-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatStencilRows
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingProjected
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport

/-! # Selected contraction entries of the moving ultraviolet covariance

The column expansion and the physical stencil bound use the same
quotient positions as the finite support tree (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The original moving covariance restricted to the selected occurrences. -/
@[expose] noncomputable def torusFirstTreesMovingPatchCovariance
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v)) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) :
    Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ :=
  let ix := (rgBerezinCoordinateIndex T).symm
  (torusFirstTreesMovingSiteCovariance T y m).submatrix
    (fun i => let j := firstTreePatchEnum n i; ix ((S j.1).white j.2).val.1)
    (fun i => let j := firstTreePatchEnum n i; ix ((S j.1).black j.2).val.1)

/-- The selected moving contraction is the original patch column
acting on the moving physical displacement row. -/
theorem torusFirstTrees_movingSelectedCovariance_apply
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ) (i j : Σ v, Fin (n v)) :
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    torusFirstTreesSelectedCovariance K (torusFirstTreesMovingPatchCovariance S y m)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) =
      ∑ k, K j.1 k j.2 * torusFirstTreesMovingPhysicalFastRow T y m
        (((S i.1).white i.2).val.1 - ((S j.1).black k).val.1) := by
  classical
  intro K
  let f := torusFirstTreesMovingPatchCovariance S y m ((firstTreePatchEnum n).symm i)
  have h := torusFirstTrees_inputColumnMatrix_sum K f j.1 j.2
  simp only [smul_eq_mul] at h
  rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
  change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * f k) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  simp only [f, torusFirstTreesMovingPatchCovariance, Matrix.submatrix_apply,
    torusFirstTreesMovingSiteCovariance, Matrix.of_apply, Function.comp_apply,
    Equiv.apply_symm_apply, torusFirstTreesMovingPhysicalFastRow, map_sub]
  rw [(firstTreePatchEnum n).apply_symm_apply i,
    (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩]

/-- The symmetric three-direction row bounds each weighted selected
contraction at the two sites used by the support-tree estimate. -/
theorem torusFirstTrees_movingSelectedCovariance_le_stencil
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (m : ℝ × ℝ → ℂ) (a : ℝ) (i j : Σ v, Fin (n v)) :
    let Γ := rgPeriodLattice T.basis
    let x := ((S i.1).white i.2).val
    let z := torusFirstTreesFatColumnSite (S j.1) j.2
    let g := torusFirstTreesMovingPhysicalFastRow T y m
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K (torusFirstTreesMovingPatchCovariance S y m)
      ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j)‖ *
        Real.exp (a * torusFirstTreesQuotientEdgeCost Γ x.1 z.1)) ≤
      torusFirstTreesStencilEdge Γ a g x z := by
  intro Γ x z g K
  rw [torusFirstTrees_movingSelectedCovariance_apply, mul_comm]
  have hz : z.1 = torusFirstTreesFatColumnCentre (S j.1) j.2 := by
    dsimp [z, torusFirstTreesFatColumnSite, torusFirstTreesFatColumnCentre]
    split <;> rfl
  exact torusFirstTrees_selectedContraction_le_stencilEdge (S j.1) w y hy g a x z j.2 hz

/-- Selected-site positions agree with the white endpoint and the
transformed black centre of the quotient patch. -/
theorem torusFirstTrees_movingSelectedSite_eq
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (x : FirstTreePatchLabel n) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    torusFirstTreesSelectedSite Γ S x =
      if x.2 then ((ST x.1.1).white x.1.2).val
      else torusFirstTreesFatColumnSite (ST x.1.1) x.1.2 := by
  intro Γ ST
  by_cases hx : x.2 = true
  · simp only [hx, ite_true, torusFirstTreesSelectedSite, firstTreePatchLabelPosition]
    simp [Γ, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
      selectedPatchFourierCoord, whiteVertex, ST, torusEntropyPatches_quotientPatchSupport]
  · simp only [hx, torusFirstTreesSelectedSite, firstTreePatchLabelPosition,
      torusFirstTreesFatColumnSite]
    have hp : (ST x.1.1).patch x.1.2 = (S x.1.1).patch x.1.2 := rfl
    rw [hp]
    by_cases h : (S x.1.1).patch x.1.2 = none
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchVertexEquiv,
        selectedPatchFourierCoord, blackVertex, ST, torusEntropyPatches_quotientPatchSupport]
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchWhitePosition,
        firstTreePatchVertexEquiv, selectedPatchFourierCoord, whiteVertex, ST,
        torusEntropyPatches_quotientPatchSupport]

end TiltedIsing.Impl.RG
