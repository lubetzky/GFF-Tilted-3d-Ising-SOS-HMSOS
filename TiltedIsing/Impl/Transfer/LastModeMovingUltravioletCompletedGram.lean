-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletVacuumRegularComparison

/-! # Complete Gram budgets for the moving ultraviolet vacuum comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical

/-- Complete the residual Gram products of an actual regular history to
products over its original patch slots. The resulting coefficient and
slot factors depend on the input tuple but are common to all its trees
and histories (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularHistory_le_of_completedGram_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (_hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
    let columns j := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (patch v) w).det)
    ∀ {d : ℕ} (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length),
      ContractionHistoryCompatible S.toList vacuum.blackVertex vacuum.whiteVertex h →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
              ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
    let planar (Z : RootedLift) := ΦP *
      torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0
    let torus := ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let rowMass (i : Fin S.toList.length) :=
      ∑' γ : torusFirstStepModePeriodLattice T,
        let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
      let B (v : Fin (m + 1)) (l : Fin (n v)) :=
        if (patch v).IsWhiteInterior l then (1 : ℝ)
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      Summable planar ∧
        ‖torus - ∑' Z, planar Z‖ ≤
          ((C₀ * (2 / η ^ 2)) *
            Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
          (‖ΦT‖ * (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) *
            ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) *
          ∏ i, rowMass i := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hbound := lastMode_movingVacuum_regularHistory_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT β hβ ξ hξ Q m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C ΦT ΦP d S hS h hcompat root x cells hx RootedLift CP planar torus row col rowMass
    c₀ η hc₀ hη B
  obtain ⟨k, hk, hsum, hcmp⟩ :=
    hbound a ha haa A hT Q L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight
      hkernel hexponent S hS h hcompat root x hx c₀ η hc₀ hη
  refine ⟨hsum, hcmp.trans ?_⟩
  let residual (j : Fin (k + 1)) := columns (contractionResidualWhite h (finCongr hk j))
  let slotWeight (s : Σ v, Fin (n v)) := B s.1 s.2
  have hcolInj : Function.Injective columns := by
    have hslots := firstTreeRoleWhiteSlot_injective role hbal
    intro i j he
    apply hslots
    have hposition : (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal i)).1 =
        (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal j)).1 := by
      simpa only [columns, firstTreePatchSlotIndex, Equiv.apply_symm_apply] using he
    have hcolour :
        (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal i)).2 =
          (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal j)).2 :=
      (firstTreeChoiceRole_white_colour _ _ _ (firstTreeRoleWhiteSlot_role role hbal i)).trans
        (firstTreeChoiceRole_white_colour _ _ _ (firstTreeRoleWhiteSlot_role role hbal j)).symm
    apply firstTreeInputWordFamily_position_injective words (firstTreePatchWord_nodup n)
    exact Prod.ext ((firstTreePatchSlotLabel_owner n _).symm.trans
      ((congrArg Sigma.fst hposition).trans (firstTreePatchSlotLabel_owner n _)))
      (Prod.ext hposition hcolour)
  have hresidual : Function.Injective residual := fun _ _ he =>
    (finCongr hk).injective ((contractionResidualWhite h).injective (hcolInj he))
  have hB (s : Σ v, Fin (n v)) : 1 ≤ slotWeight s := by
    by_cases hInterior : (patch s.1).IsWhiteInterior s.2
    · simp [slotWeight, B, hInterior]
    · simp [slotWeight, B, hInterior]
  have hcolumns : (∏ j, slotWeight (residual j)) ≤ ∏ v, ∏ l, B v l := by
    rw [← Fintype.prod_sigma (fun s : Σ v, Fin (n v) => B s.1 s.2)]
    change _ ≤ ∏ s, slotWeight s
    rw [← Finset.prod_image hresidual.injOn]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun s _ => zero_le_one.trans (hB s)) (fun s _ _ => hB s)
  have hcount : k + 1 ≤ ∑ v, n v := by
    rw [← counts.2.2, hk]
    exact Nat.sub_le _ _
  have hrow : 1 ≤ Real.sqrt (1 + c₀ ^ 2) := by
    exact (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg c₀])
  have hrows :
      (∏ _ : Fin (k + 1), Real.sqrt (1 + c₀ ^ 2)) ≤
        (Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      pow_le_pow_right₀ hrow hcount
  have hslots := mul_le_mul hrows hcolumns
    (Finset.prod_nonneg fun j _ => zero_le_one.trans (hB (residual j))) (by positivity)
  have hm (i) : 0 ≤ rowMass i := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
  let prefactor := (C₀ * (2 / η ^ 2)) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
  let reserve := ∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))
  let lines := ∏ i, rowMass i
  have hscale : 0 ≤ ‖ΦT‖ * (prefactor * reserve * lines) := by
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (by
      dsimp only [prefactor, reserve]
      positivity) (Finset.prod_nonneg fun i _ => hm i))
  change ‖ΦT‖ * (prefactor * reserve * lines *
    ((∏ _ : Fin (k + 1), Real.sqrt (1 + c₀ ^ 2)) * ∏ j, slotWeight (residual j))) ≤ _
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hslots hscale).trans_eq ?_
  change ‖ΦT‖ * (prefactor * reserve * lines) *
    ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l) =
      prefactor * (‖ΦT‖ * reserve *
        ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) * lines
  ring

/-- The estimate with constants chosen for one fast family. -/
theorem lastMode_movingVacuum_regularHistory_le_of_completedGram
    (F : DressedDispersionSourceFastFamily) :
    ∃ a₀ C₀ Cg : ℝ, 0 < a₀ ∧ 0 < C₀ ∧ 0 < Cg ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (_hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
    let columns j := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (patch v) w).det)
    ∀ {d : ℕ} (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length),
      ContractionHistoryCompatible S.toList vacuum.blackVertex vacuum.whiteVertex h →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
              ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
    let planar (Z : RootedLift) := ΦP *
      torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0
    let torus := ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let rowMass (i : Fin S.toList.length) :=
      ∑' γ : torusFirstStepModePeriodLattice T,
        let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
      let B (v : Fin (m + 1)) (l : Fin (n v)) :=
        if (patch v).IsWhiteInterior l then (1 : ℝ)
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      Summable planar ∧
        ‖torus - ∑' Z, planar Z‖ ≤
          ((C₀ * (2 / η ^ 2)) *
            Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
          (‖ΦT‖ * (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) *
            ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) *
          ∏ i, rowMass i := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  exact ⟨a₀, C₀, 3 * (Cfast + 1), hfast.exponent_pos, hfast.column_pos,
    by positivity [hfast.multiplier_nonneg], lastMode_movingVacuum_regularHistory_le_of_completedGram_and_fastBounds F hfast⟩

end TiltedIsing.Impl.Transfer
