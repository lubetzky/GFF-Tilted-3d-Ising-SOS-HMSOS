-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularForest
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletMarkReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarGram
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCovariance
import Mathlib.Tactic

/-! # Summand bound for the physical regular ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory
open scoped Classical InnerProductSpace

/-- The actual moving torus covariance and its principal image have a
common per-slot Gram majorant. On a regular forest the winding estimate
can therefore use the full residual budget and an extra arbitrarily
small positive size exponent to pay for the choice of marked pair.
This is the residual summand estimate of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`] on the moving first-step carrier. -/
theorem lastMode_movingRegularForest_residualIntegral_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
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
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
    ∀ (Z : Fin (m + 1) → rgPeriodLattice T.basis)
      {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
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
    ∀ (root : Fin (m + 1)) (j₀ : Fin (n root)) (c₀ η : ℝ), 0 < c₀ → 0 < η →
      (k + 1 : ℝ) ≤ ∑ i, (rgPlanarPatternSize (p i) : ℝ) →
      let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (k + 1)) :=
        if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      ‖(∏ i, line i) * (det C - det (entry 0))‖ ≤
        ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))) *
        (∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (black (col i) - white (row i))‖) *
          ‖line i‖) * ((∏ i, R i) * ∏ j, B j) := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hForest := lastMode_movingRegularForest_residualIntegral_le_of_slotGram_and_fastBounds F hfast
  have hM : 0 < Cfast + 1 := by linarith [hfast.multiplier_nonneg]
  have hGram := witnessMovingTorus_correctGram_of_symbol F (Cfast + 1) hM (fun z k hk =>
    (hfast.multiplier z k (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk)).trans
      (le_add_of_nonneg_right zero_le_one))
  intro a ha haa Ξ _ A T hT m n t P p u v patch hB hW hb hw V hchart hmem cut y hy₀ hy₁ hy₂
    z hbare ι C₁ D a₁ hweights hkernel Z q k rows columns S hS h hk row col hends ST K C entry
    black white r c cube det line root j₀ c₀ η hc₀ hη hcount R B
  have hCharts (i : Fin (m + 1)) (d : Fin (t i)) :
      ∃ V₀ : Finset HexCoord,
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
            (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
        ∀ l, (patch i).patch l = some d → (patch i).black l ∈ V₀ ∧ (patch i).white l ∈ V₀ := by
    by_cases hj : ∃ j, (patch i).patch j = some d
    · obtain ⟨j, hj⟩ := hj
      exact ⟨V i j, hchart i j, hmem i j d hj⟩
    · refine ⟨∅, by simp, fun l hl => (hj ⟨l, hl⟩).elim⟩
  obtain ⟨WP, BP, hP, hWP, hBP⟩ :=
    lastMode_movingPrincipal_gram_of_familyKernel P u v patch hB hW V hchart hmem
      F z D a₁ hkernel y hy₀ hy₁ hy₂ Z c₀ hc₀
  simp only [hweights] at hP
  obtain ⟨WG, BG, hG, hWG, hBG⟩ := hGram z T y cut.cutoff.weights c₀ hc₀
  obtain ⟨WT, BT, hTorus, hWT, hBT⟩ :=
    witnessMovingSelectedCovariance_gram_of_bareSymbol T cut F z hbare
      u v P patch hB hW hCharts y hy₀ hy₁ hy₂ WG BG hG
  have hU (i : Fin (k + 1)) : ‖WP (rows (r i))‖ ≤ R i := hWP _
  have hU' (i : Fin (k + 1)) : ‖WT (rows (r i))‖ ≤ R i := (hWT _).trans_le (hWG _)
  have hW' (j : Fin (k + 1)) : ‖BT (columns (c j))‖ ≤ B j := by
    rw [hBT]
    have hnorm := hBG (firstNodePatchForm (patch (columns (c j)).1) cut.cutoff.weights (columns (c j)).2)
    refine hnorm.trans ?_
    by_cases hi : (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2
    · simp only [B, firstNodePatchForm, hi, ite_true, correctGramBlackBound, le_rfl]
    · rw [show B j = max 1 (max (3 * C₁.ordinaryMass) Cg / c₀) from ite_eq_right hi]
      refine le_trans ?_ (le_max_right _ _)
      unfold firstNodePatchForm
      rw [ite_eq_right hi]
      split <;> exact div_le_div_of_nonneg_right (le_max_right _ _) hc₀.le
  have hWPbound (j : Fin (k + 1)) : ‖BP (columns (c j))‖ ≤ B j := by
    refine (hBP _).trans ?_
    simp only [B]
    split
    · exact le_rfl
    · exact (div_le_div_of_nonneg_right (le_max_left _ _) hc₀.le).trans (le_max_right _ _)
  have hmain := hForest a ha haa A hT P p u v patch hB hW hb hw V hchart hmem
    cut.cutoff.weights y hy₀ hy₁ hy₂ z Z rows columns S hS h hk hends root j₀
    (WP ∘ rows) (BP ∘ columns) (WT ∘ rows) (BT ∘ columns) R B
    (fun i j => hP (rows i) (columns j)) (fun i j => hTorus (rows i) (columns j))
    hU hWPbound hU' hW'
  have hR₀ (i : Fin (k + 1)) : 1 ≤ R i := by
    simpa only [R, Real.sqrt_one] using
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg c₀) : (1 : ℝ) ≤ 1 + c₀ ^ 2))
  have hB₀ (j : Fin (k + 1)) : 1 ≤ B j := by
    dsimp only [B]
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hres := lastMode_residualCofactorMass_le_of_sizeReserve R B hR₀ hB₀
    (fun i => (rgPlanarPatternSize (p i) : ℝ)) hcount η hη
  refine hmain.trans ((mul_le_mul_of_nonneg_left hres (by positivity)).trans_eq ?_)
  rw [show (∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))) =
      (∏ i, Real.exp (2 * a * (rgPlanarPatternSize (p i) : ℝ))) *
        ∏ i, Real.exp (η * (rgPlanarPatternSize (p i) : ℝ)) by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [add_mul, Real.exp_add]]
  ring

/-- The estimate with constants chosen for one fast family. -/
theorem lastMode_movingRegularForest_residualIntegral_le_of_matchedKernel
    (F : DressedDispersionSourceFastFamily) :
    ∃ a₀ C₀ Cg : ℝ, 0 < a₀ ∧ 0 < C₀ ∧ 0 < Cg ∧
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
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
    ∀ (Z : Fin (m + 1) → rgPeriodLattice T.basis)
      {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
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
    ∀ (root : Fin (m + 1)) (j₀ : Fin (n root)) (c₀ η : ℝ), 0 < c₀ → 0 < η →
      (k + 1 : ℝ) ≤ ∑ i, (rgPlanarPatternSize (p i) : ℝ) →
      let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (k + 1)) :=
        if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      ‖(∏ i, line i) * (det C - det (entry 0))‖ ≤
        ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))) *
        (∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (black (col i) - white (row i))‖) *
          ‖line i‖) * ((∏ i, R i) * ∏ j, B j) := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  exact ⟨a₀, C₀, 3 * (Cfast + 1), hfast.exponent_pos, hfast.column_pos,
    by positivity [hfast.multiplier_nonneg], lastMode_movingRegularForest_residualIntegral_le_of_matchedKernel_and_fastBounds F hfast⟩

end TiltedIsing.Impl.Transfer
