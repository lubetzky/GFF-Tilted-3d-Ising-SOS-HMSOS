-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.RG.FirstTreesAllChoices
import TiltedIsing.Impl.RG.FirstStepFamilyDomination
import TiltedIsing.Impl.RG.MovingFirstIntegrationTreeRate
import TiltedIsing.Impl.RG.TorusFirstTreesBulkTails
import Mathlib.Tactic

/-! # Input-size tails of the actual moving planar vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal

/-- The empty exterior coordinate is included in the support-tree
majorant for the moving planar covariance. The external budgets can
be those of the ordinary moving first step since there are no output
slots in this coefficient (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumTuple_le_of_gram
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hdet : ∀ v, firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det ≠ 0) :
    ENNReal.ofReal ‖(monomialBasis 0).coord ∅
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) 0 Fin.elim0 i)‖ ≤
      firstTreePatternTupleWeight
        (fun p : FirstTreeCanonicalInput => (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) a c W B)
        (firstStepFamilyEndpointEdges D (2 * a)) i.2 / ((i.1 + 1).factorial : ℝ≥0∞) := by
  let S v := (firstTreeCanonicalInputData L M (i.2 v)).2.2
  let n v := (firstTreeCanonicalInputData L M (i.2 v)).1
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let colour j := (label j).2
  let idx := firstTreePatchSlotIndex n
  let U j := W (firstTreePatchRows S (idx j))
  let V j := B (firstStepFamilyPatchForms S D (idx j))
  let pos := firstTreePatchLabelPosition S ∘ label
  let ext := firstStepFamilyPatchExternalBudget S D member (2 * Real.exp 1 * c) ∘ label
  let coefficient v := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 v)
  let e : FirstTreePatchLabel n → GeneratorSpace 0 := 0
  have hcc : 0 ≤ 2 * Real.exp 1 * c := by positivity
  have hcov (j k) (hj : colour j = true) (hk : colour k = false) :
      ENNReal.ofReal ‖firstStepFamilyPatchCovariance S D member (idx j) (idx k)‖ ≤
        firstStepFamilyPatchEdges D (2 * a) (pos j) (pos k) := by
    have hle := firstStepFamilyPatchCovariance_weighted_edge
      (S (label k).1.1) D member (2 * a) (label k).1.2 (pos j) 0 0
    dsimp only [firstStepFamilyPatchCovariance, idx, firstStepFamilyPatchForms, firstTreePatchRows,
      firstTreePatchSlotIndex]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hp : (pos j).1 = (firstTreePatchWhitePosition (S (label j).1.1) (label j).1.2).1 := by
      simp [pos, firstTreePatchLabelPosition, show (label j).2 = true from hj]
    have hq : pos k = firstTreePatchBlackPosition (S (label k).1.1) (label k).1.2 := by
      simp [pos, firstTreePatchLabelPosition, show (label k).2 = false from hk]
    rw [hq]
    refine le_trans ?_ hle
    rw [hp]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg (by positivity) (firstTreeOccurrenceEdgeCost_nonneg _ _))))
  have hbudget j : 0 ≤ ext j := by
    dsimp only [ext, Function.comp_apply, firstStepFamilyPatchExternalBudget]
    split_ifs
    · exact firstStepFamilyWhiteCost_nonneg D member _ hcc
    · exact firstStepFamilyBlackCost_nonneg D member _ _ hcc _
  have hbound := firstTreeAllChoices_weighted_support_bound
    (firstStepFamilyPatchCovariance S D member) (firstTreeInputWordFamily words) colour idx idx
    (e ∘ label) U V (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun j k _ _ => hgram.1 _ _) pos
    (fun j => firstTreePatchSupport (S j)) (firstStepFamilyPatchEdges D (2 * a))
    (firstStepFamilyPatchEdges_symm D _) (firstTreePatchSlotPosition_injOn S true)
    (firstTreePatchSlotPosition_injOn S false) (firstTreePatchSlotPosition_mem S)
    hcov (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => 1) ext hbudget (fun E h f => by simp)
    (fun j => by simpa using hbudget j)
    (fun j => Finset.sum_nonneg (fun x hx => by simp))
  simp only [mul_one] at hbound
  dsimp only [words, colour, idx, label, Function.comp_apply] at hbound
  rw [firstTreePatchFullInput_insertion e] at hbound
  let A₀ := ∏ v, ‖coefficient v / (selectedPatchMatrix (S v) D.weights).det‖
  have hA₀ : 0 ≤ A₀ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  let K := gaussianCovarianceJointCumulant (firstStepFamilyPatchCovariance S D member)
    (firstTreePatchFullInput e)
  have hscalar := (Finset.single_le_sum (f := fun J => ENNReal.ofReal ‖(monomialBasis 0).coord J K‖)
    (fun _ _ => zero_le) (Finset.mem_univ ∅)).trans hbound
  have hnorm := firstStepFamilyCanonicalSourceCumulant_coordinate_norm Q L M D member
    (fun _ => 1) 0 (Fin.elim0 : Fin 0 → HexCoord) i.2 hdet ∅
  have hsource : ‖(monomialBasis 0).coord ∅
      (firstStepFamilyCanonicalSourceCumulant Q L M D member (fun _ => 1) 0 Fin.elim0 i.2)‖ =
        A₀ * ‖(monomialBasis 0).coord ∅ K‖ := by
    rw [hnorm]
    change ‖(monomialBasis 0).coord ∅ (firstStepFamilyPatchCumulant S D member coefficient
      (firstStepFamilyPatchConvolutionVector S D member 0 (Fin.elim0 : Fin 0 → HexCoord)))‖ = _
    rw [show firstStepFamilyPatchConvolutionVector S D member 0
      (Fin.elim0 : Fin 0 → HexCoord) = e by
        funext _ j
        exact Fin.elim0 j]
    rw [firstStepFamilyPatchCumulant, firstTreeCovarianceCumulant_smul_inputs, map_smul, norm_smul, norm_prod]
  rw [firstStepFamilyCanonicalSourceSeriesTerm, map_smul, norm_smul, hsource, norm_inv,
    Complex.norm_natCast, ← div_eq_inv_mul, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  apply ENNReal.div_le_div_right
  rw [ENNReal.ofReal_mul hA₀]
  refine (mul_le_mul_of_nonneg_left hscalar bot_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA₀]
  dsimp only [A₀, ext, U, V, Function.comp_apply, colour]
  rw [firstStepFamilyPatchEnvelope_product]
  rw [ENNReal.ofReal_prod_of_nonneg (fun v _ =>
    firstStepFamilyPaddedPatchEnvelope_nonneg D member (S v) _ hcc (coefficient v) W B)]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [← Finset.mul_sum, ← firstTreeCanonicalInputData_support L M]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply Finset.prod_le_prod'
  intro v _
  apply ENNReal.ofReal_le_ofReal
  exact le_mul_of_one_le_right
    (firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _ hcc _ W B)
    (Real.one_le_exp (by positivity))

/-- The size reserve controls the large-input tail of the signed moving
planar vacuum. It uses the same root apportionment as the torus term
and counts both possible vertex colours at the root cell (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumTail_le_of_rootedReserve
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (a c η H : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.weights).det ≠ 0)
    (δ : ℝ≥0∞) :
    let support (p : FirstTreeCanonicalInput) :=
      (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
    let activity := firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) a c W B
    let k := firstStepFamilyEndpointEdges D (2 * a)
    (∀ z, firstTreePatternSeries support
        (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) k z ≤ δ) →
    ∀ x : HexCoord,
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        if H ≤ ∑ j, ((support (i.2 j)).card : ℝ) then
          ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖
        else 0) ≤ ENNReal.ofReal (Real.exp (-η * H)) * (δ * 2) := by
  intro support activity k hroot x
  let x' := (firstTreePatchVertexEquiv (x, false)).1
  let leg (v : HexVertex) : ℝ≥0∞ := if v.1 = x' then 1 else 0
  have hleg : (∑' v, leg v) = 2 := by
    rw [tsum_eq_sum (s := {(x', false), (x', true)})]
    · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      norm_num [leg]
    · rintro ⟨y, color⟩ hy
      have hxy : y ≠ x' := by
        rintro rfl
        cases color <;> simp at hy
      simp [leg, hxy]
  have hrootLeg (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
      (hx : x ∈ witnessFirstStepPlanarVacuumCells i) :
      1 ≤ ∑ j, ∑ v ∈ support (i.2 j), leg v := by
    unfold witnessFirstStepPlanarVacuumCells at hx
    obtain ⟨⟨z, color⟩, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
    let v := firstTreePatchVertexEquiv (z, color)
    have hv : v ∈ support (i.2 j) := Finset.mem_image.mpr ⟨_, hj, rfl⟩
    have hl : leg v = 1 := by simp [leg, v, x', firstTreePatchVertexEquiv]
    rw [← hl]
    exact (Finset.single_le_sum (f := leg) (fun _ _ => zero_le) hv).trans
      (Finset.single_le_sum (f := fun j => ∑ v ∈ support (i.2 j), leg v)
        (fun _ _ => zero_le) (Finset.mem_univ j))
  have htail := torusFirstTrees_sizeTail_le_of_reservedRooted support activity k
    (firstStepFamilyEndpointEdges_symm D (2 * a)) leg η H hη δ hroot
  rw [hleg] at htail
  refine le_trans ?_ htail
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro r
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro p
  split_ifs with hsize
  · let i : FirstTreeInputTupleIndex FirstTreeCanonicalInput := ⟨r, p⟩
    by_cases hx : x ∈ witnessFirstStepPlanarVacuumCells i
    · have hc' : (1 : ℝ) ≤ (witnessFirstStepPlanarVacuumCells i).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
      change ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖ ≤ _
      rw [lastMode_movingPlanarVacuumRootTerm, ite_eq_left hx]
      apply le_trans (ENNReal.ofReal_le_ofReal ?_)
        ((lastMode_movingPlanarVacuumTuple_le_of_gram Q L M D member a c ha hc Cg u W B hgram i
          (fun j => hdet (i.2 j))).trans ?_)
      · rw [norm_div, Complex.norm_natCast]
        exact div_le_self (norm_nonneg _) hc'
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right' (hrootLeg i hx)) bot_le
    · simp [lastMode_movingPlanarVacuumRootTerm, show
        x ∉ witnessFirstStepPlanarVacuumCells ⟨r, p⟩ from hx]
  · exact bot_le

/-- A finite input-rooted tree budget gives absolute convergence of
the moving planar vacuum and bounds its bulk density (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_summable_of_rootedBound
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.weights).det ≠ 0)
    (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hroot : ∀ y,
      firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) a c W B)
        (firstStepFamilyEndpointEdges D (2 * a)) y ≤ δ)
    (x : HexCoord) :
    let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
    Summable (fun i => ‖term i‖) ∧ ‖∑' i, term i‖ ≤ 2 * δ.toReal := by
  intro term
  have hroot' (y : HexVertex) :
      firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (fun p => ENNReal.ofReal (Real.exp (0 *
          ((rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv).card)) *
            firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) a c W B p)
        (firstStepFamilyEndpointEdges D (2 * a)) y ≤ δ := by
    simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] using hroot y
  have hmass : (∑' i, ENNReal.ofReal ‖term i‖) ≤ δ * 2 := by
    have h := lastMode_movingPlanarVacuumTail_le_of_rootedReserve Q L M D member
      a c 0 0 ha hc le_rfl Cg u W B hgram hdet δ hroot' x
    have hsize (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
        0 ≤ ∑ j, (((rgPlanarPatternSupportFinset (i.2 j).1).image firstTreePatchVertexEquiv).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    simpa only [hsize, ite_true,
      zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] using h
  have hfin : δ * 2 ≠ ⊤ := ENNReal.mul_ne_top hδ (by norm_num)
  have hs : Summable (fun i => ‖term i‖) := by
    have he := ENNReal.summable_toReal (ne_top_of_le_ne_top hfin hmass)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using he
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  have h := ENNReal.toReal_mono hfin hmass
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, mul_comm] at h
  exact h

/-- The actual moving planar ultraviolet vacuum converges absolutely
and has the first-step temperature rate and an exponential input-size
tail. Halving the spatial exponent leaves part of the geometric node
weight for the size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (C₀ rate η : ℝ),
      0 < C₀ ∧ 0 < rate ∧ 0 < η ∧ ∀ᶠ β : ℝ in atTop,
        ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
          ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (member : ι) (x : HexCoord),
            let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
            Summable (fun i => ‖term i‖) ∧
              ‖∑' i, term i‖ ≤ C₀ * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
              ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                ENNReal.ofReal ‖term i‖ else 0) ≤
                  ENNReal.ofReal (Real.exp (-η * H) * (C₀ * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨u, a, K, hu, ha, _, _, _, L, M, hrow, hdom⟩ :=
    firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs hexistence hparity D A c hc hsmall
  let P := freeDimerPressure D.weights / 2
  have hP : 0 < P := half_pos (fatPatternPositivePressure D.weights).2
  let k := firstStepFamilyEndpointEdges D (2 * a)
  obtain ⟨B, rate, hB, hrate, hbound⟩ := firstTreeAdmissiblePatternSeries_rate_of_row
    A K P hP k (8 * C.rowMass) (by positivity [C.rowMass_pos]) hrow
  have ha' : 0 ≤ a / 2 := by positivity
  have hη : 0 < 3 * a := by positivity
  have hedge (x y : HexVertex) : firstStepFamilyEndpointEdges D (2 * (a / 2)) x y ≤ k x y := by
    have hweight (z : HexCoord) :
        firstIntegrationTreeSpatialWeight (2 * (a / 2)) z ≤ firstIntegrationTreeSpatialWeight (2 * a) z := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h (z : HexCoord) :
        ENNReal.ofReal (firstIntegrationTreeSpatialWeight (2 * (a / 2)) z * D.envelope z) ≤
          ENNReal.ofReal (firstIntegrationTreeSpatialWeight (2 * a) z * D.envelope z) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hweight z) (D.envelope_nonneg z))
    exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) bot_le
  refine ⟨L, M, 2 * B, rate, 3 * a, by positivity, hrate, hη, ?_⟩
  filter_upwards [hdom, hbound] with β hdom hbound
  intro hβ ξ hξ Q member x
  obtain ⟨W, V, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  obtain ⟨hdet, hthin, hfat⟩ := hdom hβ ξ hξ Q member W V hgram (fun _ => 1) (by simp)
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  have hroot (y : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le
      (firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) a c W V)
      A β K ξ P hthin hfat k y).trans (hbound hβ ξ hξ y)
  have h := lastMode_movingPlanarVacuum_summable_of_rootedBound Q L M D member a c ha.le hc
    (3 * C.ordinaryMass) u W V hgram hdet δ ENNReal.ofReal_ne_top hroot x
  refine ⟨h.1, h.2.trans_eq ?_, ?_⟩
  · rw [show δ.toReal = B * Real.exp (-rate * Real.rpow β (2 / 5)) from
      ENNReal.toReal_ofReal (by positivity)]
    ring
  intro H
  let support (p : FirstTreeCanonicalInput) :=
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let activity (b : ℝ) := firstStepFamilyCanonicalNodeActivity Q L M D member (fun _ => 1) b c W V
  have hsize (p : FirstTreeCanonicalInput) : ((support p).card : ℝ) = 2 * (rgPlanarPatternSize p.1 : ℝ) := by
    dsimp only [support]
    rw [Finset.card_image_of_injective _ firstTreePatchVertexEquiv.injective, rgPlanarPatternSupportFinset_card]
    push_cast <;> rfl
  have hreserve (p : FirstTreeCanonicalInput) :
      ENNReal.ofReal (Real.exp (3 * a * (support p).card)) * activity (a / 2) p = activity a p := by
    dsimp only [activity, firstStepFamilyCanonicalNodeActivity]
    rw [hsize, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    rw [show 3 * a * (2 * (rgPlanarPatternSize p.1 : ℝ)) + 12 * (a / 2) *
      (rgPlanarPatternSize p.1 : ℝ) = 12 * a * (rgPlanarPatternSize p.1 : ℝ) by ring]
  have hroot' (y : HexVertex) :
      firstTreePatternSeries support
        (fun p => ENNReal.ofReal (Real.exp (3 * a * (support p).card)) * activity (a / 2) p)
        (firstStepFamilyEndpointEdges D (2 * (a / 2))) y ≤ δ := by
    simp_rw [hreserve]
    refine le_trans ?_ (hroot y)
    unfold firstTreePatternSeries
    apply ENNReal.tsum_le_tsum
    intro r
    apply ENNReal.div_le_div_right _ _
    apply ENNReal.tsum_le_tsum
    intro S
    apply ENNReal.tsum_le_tsum
    intro p
    unfold firstTreePatternParentTerm
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply Finset.prod_le_prod'
    intro j _
    unfold firstTreeSupportEdge
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun w _ => hedge b w
  have ht := lastMode_movingPlanarVacuumTail_le_of_rootedReserve Q L M D member
    (a / 2) c (3 * a) H ha' hc hη.le (3 * C.ordinaryMass) u W V hgram hdet δ hroot' x
  change _ ≤ _ at ht
  dsimp only [δ] at ht
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at ht
  dsimp only [support] at hsize
  simpa only [hsize, mul_assoc, mul_comm, mul_left_comm] using ht

end TiltedIsing.Impl.Transfer
