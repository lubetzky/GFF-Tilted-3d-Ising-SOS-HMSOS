-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTorusGram
public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialCovariance
public import TiltedIsing.Impl.RG.TorusFirstTreesActualSpatialWords
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport
import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
import TiltedIsing.Impl.RG.FirstTreesSourceOrdering
import Mathlib.Tactic

/-! # Selected patch covariances at the matched witness cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Lozenge Dimers Grassmann MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

/-- The actual patch covariance column in the torus grid chart is
represented by its interior, complement or restricted Gram form. -/
theorem witnessMovingPatchForm_covariance_of_bareSymbol
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol w)
    {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) (y : ℤ × ℤ) :
    witnessMovingCorrectedCovariance T twist w (sourceFastSetup F z) (firstNodePatchForm S w i) y =
      ∑ j, selectedPatchMatrix S w j i *
        witnessMovingGridCovariance T twist (movingFastCovarianceSymbol (sourceFastSetup F z)) (selectedPatchFourierCoord (-S.black j)) y := by
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r) =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x) r.rev := by
    fin_cases r <;> simp [selectedPatchFourierCoord, honeycombNeighborCoord,
      fatPatternSymbolNeighbor, Fin.rev] <;> try abel
  have hweight (x : HexCoord) (r : Fin 3) :
      planeEdgeWeight w x (honeycombNeighborCoord x r) =
        fatPatternSymbolWeight w r.rev := by
    rw [planeEdgeWeight_neighbor]
    fin_cases r <;> simp [fatPatternSymbolWeight, Fin.rev]
  by_cases hi : S.IsWhiteInterior i
  · have hip : S.patch i ≠ none := hi.1
    rw [firstNodePatchForm, if_pos hi, witnessMovingCorrectedCovariance,
      firstIntegrationPatch_column_action S w i
        (fun x => witnessMovingGridCovariance T twist (movingFastCovarianceSymbol (sourceFastSetup F z))
          (selectedPatchFourierCoord x) y) hi.1]
    simp_rw [ite_eq_left (hi.2 _), hn, hweight]
    have hst := witnessMovingGrid_fullStencil_eq_interior_of_bareSymbol T twist w F z hw
      (selectedPatchFourierCoord (-S.white i)) y
    simp only [witnessMovingCorrectedCovariance] at hst
    rw [firstBalanceBlackCentre, if_neg hip, ← hst]
    norm_num [Fin.sum_univ_three, Fin.rev, SelectedPatchSupport.dual]
    abel
  by_cases hp : S.patch i = none
  · rw [firstNodePatchForm, if_neg hi, if_pos hp, witnessMovingCorrectedCovariance,
      firstIntegrationPatch_column_complement S w i _ hp]
    simp [firstBalanceBlackCentre, hp]
  rw [firstNodePatchForm, if_neg hi, if_neg hp, witnessMovingCorrectedCovariance,
    firstIntegrationPatch_column_action S w i
      (fun x => witnessMovingGridCovariance T twist (movingFastCovarianceSymbol (sourceFastSetup F z))
          (selectedPatchFourierCoord x) y) hp]
  simp_rw [hn]
  simp only [firstNodePatchCoefficient, firstBalanceBlackCentre, hp, ite_false,
    selectedPatchDirections, Finset.mem_filter, Finset.mem_univ, true_and, ite_mul, zero_mul]
  norm_num [Fin.sum_univ_three, Fin.rev, SelectedPatchSupport.dual]
  abel

/-- The phase at the centre assigned to a selected column. Active columns
carry the gauge at their white centre and complement columns carry the
original white-field normalization at their black centre. -/
noncomputable def witnessMovingPhysicalColumnPhase (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) : ℂ :=
  if S.patch j = none then
    torusFirstStepModeGauge y *
      torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (S.black j))
  else torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (S.white j))

/-- The selected-column gauge does not change the Gram vector norm. -/
theorem witnessMoving_physicalColumnPhase_norm (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) :
    ‖witnessMovingPhysicalColumnPhase y S j‖ = 1 := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold witnessMovingPhysicalColumnPhase
  split <;> simp [hg, torusFirstStepOrientationCharacter_norm]

/-- The covariance between an original white row and any selected column
is the corrected Gram form multiplied by the two endpoint phases.
The row may belong to a different input from the column. -/
theorem witnessMovingPhysicalPatchColumn_eq_correctGram_of_bareSymbol
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (w : LiquidHoneycombWeights) (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol w)
    (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (j : Fin n) (z : HexCoord)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p → ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) :
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let g := witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := torusEntropyPatches_actualBerezinPatchKernel T w y
    (torusFirstStepModeGauge y *
      ∑ i, rgTorusPatchMatrix ST K i j *
        g
          ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) =
      ((τ (R z))⁻¹ * witnessMovingPhysicalColumnPhase y S j) *
        witnessMovingCorrectedCovariance T y w (sourceFastSetup F z₀)
          (firstNodePatchForm S w j) (R (-z)) := by
  classical
  intro τ R qval ST K
  let g := torusFirstStepModeGauge y
  let G := witnessMovingGridCovariance T y (movingFastCovarianceSymbol (sourceFastSetup F z₀))
  let f : HexCoord → ℂ := fun x => G (R x) (R (-z))
  let q : Fin n → ℂ := fun i => qval
    ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
  have hτ (x : HexCoord) : τ (R x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hf (i : Fin n) : q i = (τ (R z))⁻¹ * (τ (R (S.black i)) * f (-S.black i)) := by
    have h := witnessMovingGridCovariance_eq_physicalPair T y F z₀ (S.black i) z
    change f (-S.black i) = (τ (R z) * (τ (R (S.black i)))⁻¹) * q i at h
    rw [h]
    field_simp [hτ]
  have hform :
      witnessMovingCorrectedCovariance T y w (sourceFastSetup F z₀)
        (firstNodePatchForm S w j) (R (-z)) =
        ∑ i, selectedPatchMatrix S w i j * f (-S.black i) :=
    witnessMovingPatchForm_covariance_of_bareSymbol T F z₀ w y hw S j (R (-z))
  cases hj : S.patch j with
  | none =>
      have hST : ST.patch j = none := hj
      change g * (∑ i, rgTorusPatchMatrix ST K i j * q i) = _
      rw [hform, witnessMovingPhysicalColumnPhase, if_pos hj,
        Finset.sum_eq_single j, Finset.sum_eq_single j]
      · simp only [rgTorusPatchMatrix, selectedPatchMatrix, hj, hST, ite_true, one_mul]
        rw [hf]
        change g * ((τ (R z))⁻¹ * (τ (R (S.black j)) * f (-S.black j))) =
          ((τ (R z))⁻¹ * (g * τ (R (S.black j)))) * f (-S.black j)
        ring
      · intro i _ hi
        by_cases hi' : S.patch i = none
        · simp [selectedPatchMatrix, hi', hi]
        · simp [selectedPatchMatrix, hj, hi', Ne.symm hi']
      · simp
      · intro i _ hi
        by_cases hi' : ST.patch i = none
        · simp [rgTorusPatchMatrix, hi', hi]
        · simp [rgTorusPatchMatrix, hST, hi', Ne.symm hi']
      · simp
  | some p =>
      have hc := torusFirstTrees_fatPatchColumn_chartGauge T a b P S hB hW
        w y hy0 hy1 hy2 j p hj V hchart (hmem p hj) f
      simp only [torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2] at hc
      change (∑ i, rgTorusPatchMatrix ST K i j * (τ (R (S.black i)) * f (-S.black i))) =
        (g⁻¹ * τ (R (S.white j - honeycombOffset 2))) *
          ∑ i, selectedPatchMatrix S w i j * f (-S.black i) at hc
      have hz : S.white j - honeycombOffset 2 = S.white j := by
        rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
      rw [hz, ← hform] at hc
      have hsum :
          (∑ i, rgTorusPatchMatrix ST K i j * q i) =
            (τ (R z))⁻¹ *
              ∑ i, rgTorusPatchMatrix ST K i j * (τ (R (S.black i)) * f (-S.black i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hf]
        ring
      change g * (∑ i, rgTorusPatchMatrix ST K i j * q i) = _
      rw [hsum, hc, witnessMovingPhysicalColumnPhase, if_neg (by simp [hj])]
      change g * ((τ (R z))⁻¹ * ((g⁻¹ * τ (R (S.white j))) * _)) =
        ((τ (R z))⁻¹ * τ (R (S.white j))) * _
      field_simp [hg, hτ] <;> ring

section
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Ordinary shifted fast covariance on all original patch slots. As
in the actual Fourier pullback, the white site carries its unit gauge. -/
noncomputable def witnessMovingPhysicalPatchCovariance {T : RGTorusShape} {n t : V → ℕ}
    (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ :=
  Matrix.of fun i j =>
    let u := firstTreePatchEnum n i
    let v := firstTreePatchEnum n j
    torusFirstStepModeGauge y * witnessMovingFastQuotient F z y (torusFirstStepModeQuotientEquiv T
      (((S u.1).white u.2).val.1 - ((S v.1).black v.2).val.1))

/-- The selected covariance at each actual cross-input slot is bounded
by the common spatial contraction row. This includes active patch
white centres and identity columns, with repeated input labels kept. -/
theorem witnessMovingSelectedCovariance_le_stencil
    {T : RGTorusShape} {n t : V → ℕ} (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (a : ℝ) (i j : Σ v, Fin (n v)) :
    let Γ := rgPeriodLattice T.basis
    let x := ((S i.1).white i.2).val
    let z := torusFirstTreesFatColumnSite (S j.1) j.2
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance S F z₀ y) ((firstTreePatchEnum n).symm i)
      ((firstTreePatchEnum n).symm j)‖ *
        Real.exp (a * torusFirstTreesQuotientEdgeCost Γ x.1 z.1)) ≤
      torusFirstTreesStencilEdge Γ a ((witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T)) x z := by
  intro Γ x z K
  let g := witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T
  let f := witnessMovingPhysicalPatchCovariance S F z₀ y ((firstTreePatchEnum n).symm i)
  have hlocal := torusFirstTrees_inputColumnMatrix_sum K f j.1 j.2
  simp only [smul_eq_mul] at hlocal
  have hlocal' :
      torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance S F z₀ y)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) =
        torusFirstStepModeGauge y *
          ∑ k, K j.1 k j.2 * g (x.1 - ((S j.1).black k).val.1) := by
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * f k) = _
    rw [hlocal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, witnessMovingPhysicalPatchCovariance, Function.comp_apply, Matrix.of_apply, g, x]
    rw [(firstTreePatchEnum n).apply_symm_apply i,
      (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩]
    ring
  have hz : z.1 = torusFirstTreesFatColumnCentre (S j.1) j.2 := by
    dsimp [z, torusFirstTreesFatColumnSite, torusFirstTreesFatColumnCentre]
    split <;> rfl
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  rw [hlocal', norm_mul, hg, one_mul, mul_comm]
  exact torusFirstTrees_selectedContraction_le_stencilEdge (S j.1) w y hy g a x z j.2 hz

end

/-- Every selected column of a family of cut-open inputs uses the same
finite-grid Hilbert space, with unitary phases at the input slots. The
corrected Gram norm budget is preserved across inputs. -/
theorem witnessMovingSelectedCovariance_gram_of_bareSymbol
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol D.cutoff.weights)
    (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) :
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ form b, witnessMovingCorrectedCovariance T y D.cutoff.weights (sourceFastSetup F z₀)
        form b = ⟪W b, B form⟫_ℂ) →
      ∃ (A E : (Σ v, Fin (n v)) → H),
        (∀ i j, torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z₀ y)
          ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) = ⟪A i, E j⟫_ℂ) ∧
        (∀ i, ‖A i‖ = ‖W (torusFirstStepModeCoordinates (-(S i.1).white i.2))‖) ∧
        (∀ j, ‖E j‖ = ‖B (firstNodePatchForm (S j.1) D.cutoff.weights j.2)‖) := by
  classical
  intro H ST K W B hrep
  let R := torusFirstStepModeCoordinates
  let g := witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T
  let σ := torusFirstStepOrientationCharacter y
  let z (i : Σ v, Fin (n v)) := (S i.1).white i.2
  let form (j : Σ v, Fin (n v)) := firstNodePatchForm (S j.1) D.cutoff.weights j.2
  let phase (j : Σ v, Fin (n v)) := witnessMovingPhysicalColumnPhase y (S j.1) j.2
  refine ⟨fun i => (starRingEnd ℂ ((σ (R (z i)))⁻¹)) • W (R (-z i)),
    fun j => phase j • B (form j), ?_, ?_, ?_⟩
  · intro i j
    let row := witnessMovingPhysicalPatchCovariance ST F z₀ y ((firstTreePatchEnum n).symm i)
    have h := torusFirstTrees_inputColumnMatrix_sum K row j.1 j.2
    simp only [smul_eq_mul] at h
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * row k) = _
    rw [h]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    have hc :
        torusFirstStepModeGauge y * (∑ k, K j.1 k j.2 *
          g
            ((z i - (S j.1).black k : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) =
          ((σ (R (z i)))⁻¹ * phase j) * witnessMovingCorrectedCovariance
            T y D.cutoff.weights (sourceFastSetup F z₀) (form j) (R (-z i)) := by
      by_cases hj : (S j.1).patch j.2 = none
      · exact witnessMovingPhysicalPatchColumn_eq_correctGram_of_bareSymbol T F z₀ D.cutoff.weights hw (a j.1) (b j.1)
          (P j.1) (S j.1) (hB j.1) (hW j.1) y hy0 hy1 hy2 j.2 (z i) ∅
          (by simp) (by simp [hj])
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hj
        obtain ⟨V₀, hinj, hmem⟩ := hcharts j.1 p
        exact witnessMovingPhysicalPatchColumn_eq_correctGram_of_bareSymbol T F z₀ D.cutoff.weights hw (a j.1) (b j.1)
          (P j.1) (S j.1) (hB j.1) (hW j.1) y hy0 hy1 hy2 j.2 (z i) V₀ hinj
          (fun q hq k hk => by
            have he : p = q := Option.some.inj (hp.symm.trans hq)
            subst q
            exact hmem k hk)
    calc
      _ = torusFirstStepModeGauge y * (∑ k, K j.1 k j.2 *
          g
            ((z i - (S j.1).black k : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [row, witnessMovingPhysicalPatchCovariance, Matrix.of_apply]
        rw [(firstTreePatchEnum n).apply_symm_apply i,
          (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩]
        let π := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        change K j.1 k j.2 * (torusFirstStepModeGauge y * g (π (z i) - π ((S j.1).black k))) =
          torusFirstStepModeGauge y * (K j.1 k j.2 * g (π (z i - (S j.1).black k)))
        rw [map_sub]
        ring
      _ = _ := by rw [hc, hrep]; ring
  · intro i
    rw [norm_smul, Complex.norm_conj, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, one_mul]
  · intro j
    rw [norm_smul, witnessMoving_physicalColumnPhase_norm, one_mul]

/-- Reindex the actual moving cumulant with specified word phases. -/
theorem witnessMovingSiteCumulant_eq_smul_of_wordPhase
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n t : V → ℕ}
    (D : TorusFirstStepCutoff) (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ST : ∀ v, RGTorusPatchSupport T (n v) (t v)) (z : V → ℂ)
    (hword : ∀ v, ((torusFirstTreesPatternWord (P v)).map
        (fun x => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y rB rW out x))).prod =
      z v • ((List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).white i).val.1, (1 : Fin 2))) ++
       List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).black i).val.1, (0 : Fin 2)))).map
          (fun x => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y rB rW out x))).prod)
    (coef : V → ℂ) :
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z₀ y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, z v) • gaussianCovarianceJointCumulant
        (witnessMovingPhysicalPatchCovariance ST F z₀ y)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  classical
  intro e
  let C := witnessMovingPhysicalSiteCovariance T F z₀ y
  let ix := rgBerezinCoordinateIndex T
  let white i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).white j.2).val.1
  let black i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).black j.2).val.1
  let G := gaussianExternalGeneratorMap (d := d) white black
  let zz v := coef v • firstTreePatchFullInput e v
  have hC : C.submatrix white black = witnessMovingPhysicalPatchCovariance ST F z₀ y := by
    ext i j
    simp only [C, witnessMovingPhysicalSiteCovariance, Matrix.of_apply, Matrix.submatrix_apply,
      witnessMovingPhysicalPatchCovariance, white, black, ix, Equiv.apply_symm_apply]
  have hnaturality := gaussianCovarianceJointCumulant_naturality C white black zz
  rw [hC] at hnaturality
  have hphase (v : V) :
      torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v) =
        z v • ExteriorAlgebra.map G (zz v) := by
    let field := torusFirstTreesPhysicalSiteVector T D y rB rW out
    have hw' : ((torusFirstTreesPatternWord (P v)).map
        (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
        z v • (ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix.symm ((ST v).white i).val.1, 1)) *
          ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix.symm ((ST v).black i).val.1, 0))) := by
      simpa only [List.map_append, List.prod_append, ExteriorAlgebra.ιMulti_apply,
        List.map_ofFn, Function.comp_def, ix] using hword v
    unfold torusFirstTreesPhysicalSiteInput
    change coef v • (((torusFirstTreesPatternWord (P v)).map
      (fun x => ExteriorAlgebra.ι ℂ (field x))).prod) = z v • ExteriorAlgebra.map G (zz v)
    rw [hw', show zz v = coef v • firstTreePatchFullInput e v from rfl, map_smul,
      smul_comm (coef v) (z v)]
    congr 2
    rw [firstTreePatchFullInput, map_mul, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.map_apply_ιMulti]
    congr 1 <;> congr 1
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix.symm ((ST v).white i).val.1, 1) =
        (gaussianGeneratorMap white black (blackVector l), e (⟨v,i⟩,true))
      simp only [field, torusFirstTreesPhysicalSiteVector, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, gaussianGeneratorMap_black, l, white, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v,i⟩]
      rfl
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix.symm ((ST v).black i).val.1, 0) =
        (gaussianGeneratorMap white black (whiteVector l), e (⟨v,i⟩,false))
      simp only [field, torusFirstTreesPhysicalSiteVector, ite_true,
        gaussianGeneratorMap_white, l, black, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v,i⟩]
      rfl
  simp_rw [hphase]
  rw [firstTreeCovarianceCumulant_smul_inputs, hnaturality]

/-- Reindex the actual paired words on any quotient patch support
with the same occurrence words up to permutation. This retains the
signs and does not require a fundamental-domain cut for that support. -/
theorem witnessMovingSiteCumulant_eq_phase_smul_of_patchWord
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n t : V → ℕ}
    (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ST : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (hword : ∀ v, (torusFirstTreesPatternWord (P v)).Perm
      (List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).white i).val.1, (1 : Fin 2))) ++
       List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).black i).val.1, (0 : Fin 2)))))
    (coef : V → ℂ) :
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    ∃ phase : V → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant
        (witnessMovingPhysicalSiteCovariance T F z₀ y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant
        (witnessMovingPhysicalPatchCovariance ST F z₀ y)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  intro e
  let field := torusFirstTreesPhysicalSiteVector T D y rB rW out
  choose phase hphase he using fun v => firstTreeExteriorWord_perm_phase (hword v) field
  exact ⟨phase, hphase,
    witnessMovingSiteCumulant_eq_smul_of_wordPhase D F z₀ y rB rW out P ST phase he coef⟩

/-- Reindex the actual paired words on the patch labels and retain
their phases in the signed cumulant. -/
theorem witnessMovingSiteCumulant_eq_phase_smul
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ch : ∀ v, TorusFirstTreesInputChart (P v))
    (coef : V → ℂ) :
    let n v := (ch v).n
    let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).black_range (ch v).white_range
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    ∃ phase : V → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant
        (witnessMovingPhysicalSiteCovariance T F z₀ y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant
        (witnessMovingPhysicalPatchCovariance ST F z₀ y)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  intro n ST e
  exact witnessMovingSiteCumulant_eq_phase_smul_of_patchWord D F z₀ y rB rW out P ST
    (fun v => torusFirstTrees_patternWord_perm_patch T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).size_eq (ch v).black_range (ch v).white_range) coef

/-- For arbitrary repeated pattern inputs, their original paired word
has the same connected coefficient norms as the corresponding patch
word. Each input's exact unit reordering phase disappears only in the
norm. The spatial covariance and the external algebra are fixed. -/
theorem witnessMovingSiteCumulant_norm_eq
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (D : TorusFirstStepCutoff)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ch : ∀ v, TorusFirstTreesInputChart (P v))
    (coef : V → ℂ) (U : Finset (Fin (2*d))) :
    let n v := (ch v).n
    let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).black_range (ch v).white_range
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T F z₀ y)
      (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)))‖ =
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalPatchCovariance ST F z₀ y)
      (fun v => coef v • firstTreePatchFullInput e v))‖ := by
  intro n ST e
  obtain ⟨phase, hphase, he⟩ :=
    witnessMovingSiteCumulant_eq_phase_smul D F z₀ y rB rW out P ch coef
  rw [he, map_smul, norm_smul, norm_prod]
  simp [hphase, ST, e]

/-- The row and column centres in the selected-site estimate are the
same positions used by the physical contraction stencil. -/
theorem witnessMovingPhysicalPatch_stencil
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1) (s : ℝ)
    (x z : FirstTreePatchLabel n) (hx : x.2 = true) (hz : z.2 = false) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let u := torusFirstTreesSelectedSite Γ S x
    let v := torusFirstTreesSelectedSite Γ S z
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z₀ y)
      ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm z.1)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ u.1 v.1)) ≤
      torusFirstTreesStencilEdge Γ s ((witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T)) u v := by
  intro Γ ST K u v
  have hu : u = ((ST x.1.1).white x.1.2).val := by
    dsimp only [u, torusFirstTreesSelectedSite, firstTreePatchLabelPosition]
    rw [if_pos hx]
    simp [Γ, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
      selectedPatchFourierCoord, whiteVertex, ST, torusEntropyPatches_quotientPatchSupport]
  have hv : v = torusFirstTreesFatColumnSite (ST z.1.1) z.1.2 := by
    dsimp only [v, torusFirstTreesSelectedSite, firstTreePatchLabelPosition,
      torusFirstTreesFatColumnSite]
    rw [if_neg (by simpa [hz])]
    have hp : (ST z.1.1).patch z.1.2 = (S z.1.1).patch z.1.2 := rfl
    rw [hp]
    by_cases h : (S z.1.1).patch z.1.2 = none
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchVertexEquiv,
        selectedPatchFourierCoord, blackVertex, ST, torusEntropyPatches_quotientPatchSupport]
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchWhitePosition,
        firstTreePatchVertexEquiv, selectedPatchFourierCoord, whiteVertex, ST,
        torusEntropyPatches_quotientPatchSupport]
  rw [hu, hv]
  exact witnessMovingSelectedCovariance_le_stencil ST w y hy F z₀ s x.1 z.1

end TiltedIsing.Impl.Transfer
end
