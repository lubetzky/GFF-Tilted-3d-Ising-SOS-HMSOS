-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletResidualIntegral
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSelectedColumnRate
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPortReserve

/-! # Winding bound of the actual lifted regular forest -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory
open scoped Classical InnerProductSpace

/-- On regular cut-open charts the integrated residual difference for
the moving covariance has the winding rate. The principal tree lines
and the marked residual are evaluated on the same lift and use the
same actual Berezin patch matrix. The reserve is expressed in planar
pattern sizes and in the lengths of the lifted tree lines
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingRegularForest_residualIntegral_le_of_slotGram_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} {n t : Fin (m + 1) → ℕ}
      (P : Fin (m + 1) → RGTorusPattern T) (p : Fin (m + 1) → RGPlanarPattern)
      (u v : Fin (m + 1) → ℝ)
      (patch : ∀ i, SelectedPatchSupport (n i) (t i))
      (hB : ∀ i, Set.range (patch i).black = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).black)
      (hW : ∀ i, Set.range (patch i).white = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).white),
      (∀ i j, (blackVertex ((patch i).black j)) ∈ rgPlanarPatternSupportFinset (p i)) →
      (∀ i j, (whiteVertex ((patch i).white j)) ∈ rgPlanarPatternSupportFinset (p i)) →
    ∀ (V : (i : Fin (m + 1)) → Fin (n i) → Finset HexCoord),
      (∀ i j, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V i j : Set HexCoord) ∪ ((V i j).biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord))) →
      (∀ i j h, (patch i).patch j = some h →
        ∀ l, (patch i).patch l = some h → (patch i).black l ∈ V i j ∧ (patch i).white l ∈ V i j) →
    ∀ (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (Z : Fin (m + 1) → rgPeriodLattice T.basis)
      {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          ((patch (columns j).1).black l + (Z (columns j).1).val)
          ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) γ
    let black (i : Σ v, Fin (n v)) :=
      firstBalanceBlackCentre (patch i.1) i.2 - torusFirstStepModeCoordinates (Z i.1).val
    let white (i : Σ v, Fin (n v)) :=
      torusFirstStepModeCoordinates (-(patch i.1).white i.2) - torusFirstStepModeCoordinates (Z i.1).val
    let r i := contractionResidualBlack h (finCongr hk i)
    let c j := contractionResidualWhite h (finCongr hk j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let det X := ∫ s in cube,
      (wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) X s h).det
    let line i := entry 0
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
    ∀ (root : Fin (m + 1)) (j₀ : Fin (n root))
      {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (U W : Fin q → H) (U' W' : Fin q → E) (R B : Fin (k + 1) → ℝ),
      (∀ i j, entry 0 i j = ⟪U i, W j⟫_ℂ) →
      (∀ i j, C i j = ⟪U' i, W' j⟫_ℂ) →
      (∀ i, ‖U (r i)‖ ≤ R i) →
      (∀ j, ‖W (c j)‖ ≤ B j) →
      (∀ i, ‖U' (r i)‖ ≤ R i) →
      (∀ j, ‖W' (c j)‖ ≤ B j) →
      ‖(∏ i, line i) * (det C - det (entry 0))‖ ≤
        (C₀ * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          ∏ i, Real.exp (2 * a * (rgPlanarPatternSize (p i) : ℝ))) *
        (∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (black (col i) - white (row i))‖) *
          ‖line i‖) *
        ∑ j : Fin (k + 1), ∑ i : Fin (k + 1), ((∏ l, R (i.succAbove l)) * ∏ l, B (j.succAbove l)) := by
  have hRate := lastMode_movingForest_selectedColumn_le_of_regularChart_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT m n t P p u v patch hB hW hb hw V hchart hmem w y hy₀ hy₁ hy₂
    z Z q k rows columns S hS h hk row col hends ST K C entry black white r c cube det line
    root j₀ H E _ _ _ _ U W U' W' R B hM hN hU hW₀ hU' hW'
  let b i := fun j => (patch i).black j
  let x i := fun j => (patch i).white j
  let b₀ i := firstBalanceBlackCentre (patch i)
  let w₀ i := fun j => torusFirstStepModeCoordinates (-x i j)
  let size (i : Fin (m + 1)) : ℝ := rgPlanarPatternSize (p i)
  let ports (i : Fin (m + 1)) :=
    {z | ∃ j, z = jetShellSite (black ⟨i, j⟩) ∨ z = jetShellSite (white ⟨i, j⟩)}
  have hports (i : Fin (m + 1)) (z : ℂ) (hz : z ∈ ports i) :
      ∃ e ∈ rgPlanarPatternSupportFinset (p i),
        z = jetShellSite (torusFirstStepModeCoordinates (-e.1) -
          torusFirstStepModeCoordinates (Z i).val) := by
    obtain ⟨j, hj | hj⟩ := hz
    · by_cases he : (patch i).patch j = none
      · exact ⟨blackVertex (b i j), hb i j, by
          simpa only [black, firstBalanceBlackCentre, he, ite_true, blackVertex, b,
            selectedPatchFourierCoord, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk] using hj⟩
      · exact ⟨whiteVertex (x i j), hw i j, by
          simpa only [black, firstBalanceBlackCentre, he, ite_false, whiteVertex, x,
            selectedPatchFourierCoord, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk] using hj⟩
    · exact ⟨whiteVertex (x i j), hw i j, hj⟩
  have hhop (i : Fin (m + 1)) (s t : ℂ) (hs : s ∈ ports i) (ht : t ∈ ports i) :
      Real.sqrt ‖s - t‖ ≤ size i := by
    obtain ⟨b, hb, rfl⟩ := hports i s hs
    obtain ⟨d, hd, rfl⟩ := hports i t ht
    exact lastMode_liftedPatternPort_sqrtDist_le_size (p i) hb hd _
  have htail (i j : Fin (k + 1)) :=
    (hRate a ha haa A hT S hS row col hends root b₀ w₀ Z (jetShellSite (white ⟨root, j₀⟩))
      size (fun _ => Nat.cast_nonneg _) (rows (r i)) (columns (c j)) (u (columns (c j)).1) (v (columns (c j)).1) (P (columns (c j)).1)
      (patch (columns (c j)).1) (hB _) (hW _) w y hy₀ hy₁ hy₂
      (x (rows (r i)).1 (rows (r i)).2) (V _ _) (hchart _ _) (hmem _ _) z rfl rfl
      ⟨j₀, Or.inr rfl⟩ hhop).2
  exact lastMode_movingForest_residualIntegral_le_of_slotGram ST K F z y b x
    (fun _ _ => rfl) (fun _ _ => rfl) Z rows columns S hS h hk U W U' W' R B
    (C₀ * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))))
    (fun i => Real.exp (2 * a * size i))
    (fun i => Real.exp (2 * a * Real.sqrt ‖jetShellSite (black (col i) - white (row i))‖))
    hM hN hU hW₀ hU' hW' htail

end TiltedIsing.Impl.Transfer
