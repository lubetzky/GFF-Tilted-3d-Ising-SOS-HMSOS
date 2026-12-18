-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletResidual

/-! # The marked residual determinant of the moving ultraviolet tree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- On the same lifted tree as the selected contraction product, the
residual determinant splits into the planar determinant and a sum with
one marked nonzero image. The signed cofactor keeps the unmarked slots
together (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingResidual_det_of_cofactorBound
    {V : Type*} [Fintype V] [LinearOrder V]
    {T : RGTorusShape} {n t : V → ℕ} (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    (Z : V → rgPeriodLattice T.basis)
    {q : ℕ} (rows columns : Fin q → Σ v, Fin (n v))
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length) (s : S → ℝ) :
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          (b (columns j).1 l + (Z (columns j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) γ
    let residual :=
      fun A => wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) A s h
    ∀ {k : ℕ} (hk : k + 1 = q - S.toList.length),
      let ix := finCongr hk
      let M := (residual (entry 0)).submatrix ix ix
      let N := (residual C).submatrix ix ix
      let tail (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :=
        if γ = 0 then 0 else residual (entry γ) (ix i) (ix j)
      let marked (i j : Fin (k + 1)) (γ : torusFirstStepModePeriodLattice T) :=
        torusFirstStepIntegratedCofactor M N i j * tail i j γ
      ∀ G : ℝ, (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin (k + 1),
        ‖((M + (a : ℂ) • (N - M)).submatrix i.succAbove j.succAbove).det‖ ≤ G) →
      (residual C).det = (residual (entry 0)).det + ∑ j, ∑ i, ∑' γ, marked i j γ ∧
      (∀ i j, Summable (fun γ => ‖marked i j γ‖)) ∧
      (∑ j, ∑ i, ∑' γ, ‖marked i j γ‖) ≤ G * ∑ j, ∑ i, ∑' γ, ‖tail i j γ‖ := by
  intro C entry residual k hk ix M N tail marked G hG
  have hentry (i j : Fin (k + 1)) :=
    lastMode_movingResidualEntry_images patch K F z y b w hb hw Z rows columns S h s
      (ix i) (ix j)
  rw [← Matrix.det_submatrix_equiv_self ix (residual C),
    ← Matrix.det_submatrix_equiv_self ix (residual (entry 0))]
  exact torusFirstStep_markedMinor_imageSplit_of_gramBound M N tail
    (fun i j => (hentry i j).1) (fun i j => (hentry i j).2) G hG

end TiltedIsing.Impl.Transfer
