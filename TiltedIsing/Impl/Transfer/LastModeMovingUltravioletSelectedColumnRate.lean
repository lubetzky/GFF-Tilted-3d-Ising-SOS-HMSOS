-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletResidualRate

/-! # Winding mass of an actual twisted regular patch column -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped Classical

/-- On the same lifts used in the moving BBF residual, a marked regular
patch column has stretched exponential nonprincipal mass. The black
port is the actual selected form centre and the white port is the
physical row in mode coordinates (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingForest_selectedColumn_le_of_regularChart_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
      ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (hT : T ∈ A.tori)
      {m : ℕ} {n : Fin (m + 1) → ℕ}
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees (V := Fin (m + 1)))
      (rows columns : Fin S.toList.length → Σ v, Fin (n v))
      (_ : ∀ i, s((rows i).1, (columns i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
      (root : Fin (m + 1)) (black white : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
      (Z : Fin (m + 1) → rgPeriodLattice T.basis)
      (x₀ : ℂ) (budget : Fin (m + 1) → ℝ), (∀ v, 0 ≤ budget v) →
      ∀ (markRow markCol : Σ v, Fin (n v)) {t : ℕ}
      (u v : ℝ) (P₀ : RGTorusPattern T) (patch : SelectedPatchSupport (n markCol.1) t)
      (hB : Set.range patch.black = (torusEntropyPatches_cutOpenSelectedPattern T u v P₀).black)
      (hW : Set.range patch.white = (torusEntropyPatches_cutOpenSelectedPattern T u v P₀).white)
      (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
      (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
      (x : HexCoord) (V : Finset HexCoord)
      (_ : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
      (_ : ∀ p, patch.patch markCol.2 = some p →
        ∀ i, patch.patch i = some p → patch.black i ∈ V ∧ patch.white i ∈ V)
      (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      black markCol.1 markCol.2 = firstBalanceBlackCentre patch markCol.2 →
      white markRow.1 markRow.2 = torusFirstStepModeCoordinates (-x) →
      let B (i : Σ v, Fin (n v)) := black i.1 i.2 - torusFirstStepModeCoordinates (Z i.1).val
      let W (i : Σ v, Fin (n v)) := white i.1 i.2 - torusFirstStepModeCoordinates (Z i.1).val
      let P (v : Fin (m + 1)) :=
        {z | ∃ j, z = jetShellSite (B ⟨v, j⟩) ∨ z = jetShellSite (W ⟨v, j⟩)}
      x₀ ∈ P root →
      (∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ budget v) →
      let ST := torusEntropyPatches_quotientPatchSupport T u v P₀ patch hB hW
      let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
      let tail (γ : torusFirstStepModePeriodLattice T) := if γ = 0 then 0 else
        ‖∑ i, K i markCol.2 * lastMode_movingFastPairImage T F z y
          (patch.black i + (Z markCol.1).val) (x + (Z markRow.1).val) γ‖
      Summable tail ∧
        (∑' γ, tail γ) ≤ C₀ * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (∏ v, Real.exp (2 * a * budget v)) *
            ∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (B (columns i) - W (rows i))‖) := by
  have hbound := lastMode_movingForest_residualColumn_le_of_liftedPorts_and_fastBounds F hfast
  intro a ha haa₀ Ξ _ A T hT m n S hS rows columns hends root black white Z x₀ budget hb
    markRow markCol t u v P₀ patch hB hW w y hy₀ hy₁ hy₂ x V hchart hmem z hblack hwhite
    B W P hx₀ hhop ST K tail
  let f := firstStepFamilyBlackKernel patch w (dressedSourceFastSpatialMatrixElement F z) markCol.2
  have he (γ : torusFirstStepModePeriodLattice T) :
      tail γ = if γ = 0 then 0 else ‖f (B markCol - W markRow + γ.val)‖ := by
    by_cases hγ : γ = 0
    · simp [tail, hγ]
    · dsimp only [tail]
      rw [if_neg hγ, if_neg hγ]
      have hh := lastMode_movingSelectedColumnImage_norm_at_lifts T u v P₀ patch hB hW
        w y hy₀ hy₁ hy₂ markCol.2 x V hchart hmem F z (Z markCol.1) (Z markRow.1) γ
      simpa only [B, W, hblack, hwhite, ST, K, f] using hh
  rw [funext he]
  exact hbound a ha haa₀ A hT S hS rows columns hends root black white Z
    x₀ budget hb markRow markCol patch z w hx₀ hhop

end TiltedIsing.Impl.Transfer
