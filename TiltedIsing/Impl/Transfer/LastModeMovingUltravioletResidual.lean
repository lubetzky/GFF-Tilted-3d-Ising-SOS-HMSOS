-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTreeLift
public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedMinor

/-! # Residual determinant on lifts of the moving ultraviolet tree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- For any lifts chosen by the tree, the actual selected residual entry
is the sum of the selected planar entry and its nonzero period images.
One period is used for the entire patch column. The interpolation factor
is the original BBF factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingResidualEntry_images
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
    ∀ i j,
      let tail (γ : torusFirstStepModePeriodLattice T) :=
        if γ = 0 then 0 else residual (entry γ) i j
      Summable (fun γ => ‖tail γ‖) ∧
        HasSum tail ((residual C - residual (entry 0)) i j) := by
  intro C entry residual i j tail
  let bp v l := b v l + (Z v).val
  let wp v l := w v l + (Z v).val
  have hperiod (v : V) : (↑(Z v).val : HexCoord ⧸ rgPeriodLattice T.basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (Z v).property
  have hbp v l : (↑(bp v l) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black l).val.1 := by
    dsimp only [bp]
    rw [QuotientAddGroup.mk_add, hperiod, add_zero, hb]
  have hwp v l : (↑(wp v l) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white l).val.1 := by
    dsimp only [wp]
    rw [QuotientAddGroup.mk_add, hperiod, add_zero, hw]
  let i₀ := contractionResidualBlack h i
  let j₀ := contractionResidualWhite h j
  obtain ⟨habs, hsum⟩ :=
    lastMode_movingSelectedFastLine_hasSum patch K F z y bp wp hbp hwp (rows i₀) (columns j₀)
  change Summable (fun γ => ‖entry γ i₀ j₀‖) at habs
  change HasSum (fun γ => entry γ i₀ j₀) (C i₀ j₀) at hsum
  let α : ℂ := forestInterpolation
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s)
    (rows i₀).1 (columns j₀).1
  have hf : Summable (fun γ => ‖residual (entry γ) i j‖) := by
    simpa only [residual, wickResidualMatrix, norm_mul] using habs.mul_left ‖α‖
  have hv : HasSum (fun γ => residual (entry γ) i j) (residual C i j) :=
    hsum.mul_left α
  have ht : Summable (fun γ => ‖tail γ‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    fun γ => by by_cases hz : γ = 0 <;> simp [tail, hz]
  refine ⟨ht, ht.of_norm.hasSum_iff.mpr ?_⟩
  have he := hv.summable.tsum_eq_add_tsum_ite 0
  rw [hv.tsum_eq] at he
  exact eq_sub_of_add_eq' he.symm

end TiltedIsing.Impl.Transfer
