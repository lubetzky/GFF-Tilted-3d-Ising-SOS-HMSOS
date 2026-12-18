-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletCollisionTrees
import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarTail
import all TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumPlanarDensity
import Mathlib.Tactic

/-! # Moving planar support-tree bounds for the empty mixed coordinate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- A mixed empty exterior coefficient obeys the moving planar vacuum
support-tree bound for any labelled input map and coefficients. The free
branch uses its actual identity patch. At the empty exterior coordinate
the padded envelope can be evaluated at zero external cost
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarMixedTuple_le_of_gram
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (a : ℝ) (ha : 0 ≤ a)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (i : FirstTreeInputTupleIndex P)
    (hdet : ∀ v, coefficient (i.2 v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input (i.2 v))).2.2 D.weights).det ≠ 0) :
    ENNReal.ofReal ‖firstStepFamilySourceCombinedLogCoefficient L M D member 1
      (Fin.elim0 : Fin 0 → HexCoord) input coefficient i ∅‖ ≤
      firstTreePatternTupleWeight
        (fun p : P => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
          firstTreePatchVertexEquiv)
        (fun p => ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
          (firstSourceCombinedData L M (input p)).2.2 0 (coefficient p) W B))
        (firstStepFamilyEndpointEdges D (2 * a)) i.2 / ((i.1 + 1).factorial : ℝ≥0∞) := by
  let S v := (firstSourceCombinedData L M (input (i.2 v))).2.2
  let n v := (firstSourceCombinedData L M (input (i.2 v))).1
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let colour j := (label j).2
  let idx := firstTreePatchSlotIndex n
  let U j := W (firstTreePatchRows S (idx j))
  let V j := B (firstStepFamilyPatchForms S D (idx j))
  let pos := firstTreePatchLabelPosition S ∘ label
  let ext := firstStepFamilyPatchExternalBudget S D member 0 ∘ label
  let e : FirstTreePatchLabel n → GeneratorSpace 0 := 0
  have hcc : (0 : ℝ) ≤ 0 := le_rfl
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
  let A₀ := ∏ v, ‖coefficient (i.2 v) / (selectedPatchMatrix (S v) D.weights).det‖
  have hA₀ : 0 ≤ A₀ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  let K := gaussianCovarianceJointCumulant (firstStepFamilyPatchCovariance S D member)
    (firstTreePatchFullInput e)
  have hscalar := (Finset.single_le_sum (f := fun J => ENNReal.ofReal ‖(monomialBasis 0).coord J K‖)
    (fun _ _ => zero_le) (Finset.mem_univ ∅)).trans hbound
  have hnorm := firstStepFamilySourceCombinedCumulant_coordinate_norm L M D member
    1 (Fin.elim0 : Fin 0 → HexCoord) (input ∘ i.2) (coefficient ∘ i.2) hdet ∅
  have hsource : ‖(monomialBasis 0).coord ∅
      (firstStepFamilySourceCombinedCumulant L M D member 1 Fin.elim0 (input ∘ i.2) (coefficient ∘ i.2))‖ =
        A₀ * ‖(monomialBasis 0).coord ∅ K‖ := by
    rw [hnorm]
    change ‖(monomialBasis 0).coord ∅ (firstStepFamilyPatchCumulant S D member (coefficient ∘ i.2)
      (firstStepFamilyPatchConvolutionVector S D member 1 (Fin.elim0 : Fin 0 → HexCoord)))‖ = _
    rw [show firstStepFamilyPatchConvolutionVector S D member 1
      (Fin.elim0 : Fin 0 → HexCoord) = e by
        funext _ j
        exact Fin.elim0 j]
    rw [firstStepFamilyPatchCumulant, firstTreeCovarianceCumulant_smul_inputs, map_smul, norm_smul, norm_prod]
    rfl
  rw [firstStepFamilySourceCombinedLogCoefficient, firstStepFamilySourceCombinedSeriesTerm,
    map_smul, norm_smul, hsource, norm_inv,
    Complex.norm_natCast, ← div_eq_inv_mul, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  apply ENNReal.div_le_div_right
  rw [ENNReal.ofReal_mul hA₀]
  refine (mul_le_mul_of_nonneg_left hscalar bot_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA₀]
  dsimp only [A₀, ext, U, V, Function.comp_apply, colour]
  rw [firstStepFamilyPatchEnvelope_product]
  rw [ENNReal.ofReal_prod_of_nonneg (fun v _ =>
    firstStepFamilyPaddedPatchEnvelope_nonneg D member (S v) _ hcc (coefficient (i.2 v)) W B)]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [← Finset.mul_sum, ← firstSourceCombinedPattern_support L M]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rfl

private theorem sampledUVPlanarTreeWeight_image
    {P : Type*} {r : ℕ} (support : P → Finset HexVertex)
    (activity : P → ℝ≥0∞) (edge : HexVertex → HexVertex → ℝ≥0∞) (p : Fin (r + 1) → P) :
    firstTreePatternTupleWeight (fun q => (support q).image firstTreePatchVertexEquiv)
      activity edge p =
      firstTreePatternTupleWeight support activity
        (fun x y => edge (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)) p := by
  simp only [firstTreePatternTupleWeight, firstTreePatternUnrootedTerm, firstTreeSupportEdge_image]

private theorem sampledUVPlanarEdge_spatialReserve
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (a : ℝ) (ha : 0 ≤ a) (x y : HexVertex) :
    let port (v : HexVertex) := jetShellSite (torusFirstStepModeCoordinates (-v.1))
    ENNReal.ofReal (Real.exp (2 * a * Real.sqrt ‖port x - port y‖)) *
      firstStepFamilyEndpointEdges D 0 (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y) ≤
      firstStepFamilyEndpointEdges D (2 * a) (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y) := by
  intro port
  let u := firstTreePatchVertexEquiv x
  let v := firstTreePatchVertexEquiv y
  have hxy : port x - port y = jetShellSite (u.1 - v.1) := by
    apply Complex.ext <;>
      simp [port, u, v, firstTreePatchVertexEquiv, selectedPatchFourierCoord,
        torusFirstStepModeCoordinates, jetShellSite]
  have hnorm (z : HexCoord) : ‖jetShellSite z‖ = momentumNorm (z.1, z.2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [jetShellSite, momentumNorm, pow_two]
  let W := Real.exp (2 * a * Real.sqrt ‖port x - port y‖)
  have hweight₁ : W ≤ firstIntegrationTreeSpatialWeight (2 * a) (u.1 - v.1) := by
    unfold W firstIntegrationTreeSpatialWeight
    rw [hxy, hnorm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
      (by positivity))
  have hweight₂ : W ≤ firstIntegrationTreeSpatialWeight (2 * a) (v.1 - u.1) := by
    have he : ‖jetShellSite (u.1 - v.1)‖ = ‖jetShellSite (v.1 - u.1)‖ := by
      rw [show jetShellSite (u.1 - v.1) = -jetShellSite (v.1 - u.1) from by
        apply Complex.ext <;> simp [jetShellSite], norm_neg]
    unfold W firstIntegrationTreeSpatialWeight
    rw [hxy, he, hnorm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
      (by positivity))
  change ENNReal.ofReal W * firstStepFamilyEndpointEdges D 0 u v ≤
    firstStepFamilyEndpointEdges D (2 * a) u v
  simp only [firstStepFamilyEndpointEdges, mul_left_comm (ENNReal.ofReal W) 2]
  apply mul_le_mul_of_nonneg_left _ bot_le
  simp only [firstStepFamilyPatchEdges, firstIntegrationTreeSpatialWeight, zero_mul,
    Real.exp_zero, one_mul, mul_add, ← ENNReal.ofReal_mul (show 0 ≤ W from (Real.exp_pos _).le)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hweight₂ (D.envelope_nonneg _)))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hweight₁ (D.envelope_nonneg _)))

/-- The collision reserve applies to the planar mixed scalar after the
Gram bound. The same family edge envelope carries the spatially
weighted support sum, and the extra vertex cost is exactly an
exponential of the support cardinality (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarMixedCollisionTuple_le_of_gram
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (a : ℝ) (ha : 0 ≤ a)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (i : FirstTreeInputTupleIndex P)
    (hdet : ∀ v, coefficient (i.2 v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input (i.2 v))).2.2 D.weights).det ≠ 0) :
    let pattern := firstSourceCombinedPattern ∘ input
    let support P := rgPlanarPatternSupportFinset (pattern P)
    let activity P := ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
      (firstSourceCombinedData L M (input P)).2.2 0 (coefficient P) W B)
    let edge x y := firstStepFamilyEndpointEdges D (2 * a)
      (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
    ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (((Finset.univ.biUnion (support ∘ i.2)).image Prod.fst : Finset HexCoord) : Set HexCoord) →
    ENNReal.ofReal ‖firstStepFamilySourceCombinedLogCoefficient L M D member 1
      (Fin.elim0 : Fin 0 → HexCoord) input coefficient i ∅‖ ≤
      ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))) *
        (firstTreePatternTupleWeight support
          (fun P => ENNReal.ofReal (Real.exp (a * (support P).card)) * activity P) edge i.2 /
            ((i.1 + 1).factorial : ℝ≥0∞)) := by
  intro pattern support activity edge hcollision
  let k x y := firstStepFamilyEndpointEdges D 0 (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  let R := a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))
  let act P := ENNReal.ofReal (Real.exp (a * (support P).card)) * activity P
  have hu := hmsosSampledUVPlanarMixedTuple_le_of_gram D member L M input coefficient
    0 le_rfl Cg u W B hgram i hdet
  simp only [mul_zero, sampledUVPlanarTreeWeight_image] at hu
  have hw := hmsosSampledUVPlanarCollision_supportTreeWeight_le F hT pattern i.2 hcollision activity k a ha
  have hact (q : P) : Real.exp (2 * a * (rgPlanarPatternSize (pattern q) : ℝ)) =
      Real.exp (a * (support q).card) := by
    simp only [support, rgPlanarPatternSupportFinset_card, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  simp only [hact] at hw
  have htree : ENNReal.ofReal (Real.exp R) * firstTreePatternTupleWeight support activity k i.2 ≤
      firstTreePatternTupleWeight support act edge i.2 := hw.trans
    (firstSourceTupleWeight_mono_kernel support act (fun x y => sampledUVPlanarEdge_spatialReserve D a ha x y) i.2)
  refine hu.trans ?_
  have hinv : ENNReal.ofReal (Real.exp (-R)) * ENNReal.ofReal (Real.exp R) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  rw [show -a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) = -R from neg_mul a _]
  change firstTreePatternTupleWeight support activity k i.2 / ((i.1 + 1).factorial : ℝ≥0∞) ≤
    ENNReal.ofReal (Real.exp (-R)) *
        (firstTreePatternTupleWeight support act edge i.2 / ((i.1 + 1).factorial : ℝ≥0∞))
  rw [← mul_div_assoc]
  apply ENNReal.div_le_div_right
  rw [← one_mul (firstTreePatternTupleWeight support activity k i.2), ← hinv, mul_assoc]
  exact mul_le_mul_of_nonneg_left htree bot_le

/-- The original coefficient at one labelled planar input. The
interaction source is evaluated on the original edges, and the free
coefficient retains its signed dimer factor times `exp A - 1`. -/
@[expose] noncomputable def hmsosSampledUVPlanarInputCoefficient
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    FirstSourceFiniteInput E → ℂ := by
  classical
  exact firstSourceCombinedCoefficient Q w (fun _ => 1)
    (fun edge => ∑ e : E, if torusFirstStepSourceEdge e.val = edge then A e else 0)
    E (fun e => if h : e ∈ E then A ⟨e, h⟩ else 0) ∘ firstSourceFiniteInputMap E

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVPlanarRow_eq_logDifference
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :
    let term A := firstStepFamilySourceCombinedLogCoefficient L M D member 1
      (Fin.elim0 : Fin 0 → HexCoord) (firstSourceFiniteInputMap E)
      (hmsosSampledUVPlanarInputCoefficient Q D.weights E A) i ∅
    hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i = term A - term 0 := by
  intro term
  have hphys : FirstTreePhysicalSupport (∅ : Finset FieldOccurrence) := by simp [FirstTreePhysicalSupport]
  unfold hmsosMovingFirstStepSourceSummand
  rw [ite_eq_left hphys, vacuumSupportSign_empty, one_mul]
  have heval : firstTreeWindowSite sites 0 = (Fin.elim0 : Fin 0 → HexCoord) :=
    funext fun j => j.elim0
  have hlabel : firstTreeWindowLabels sites 0 (∅ : Finset FieldOccurrence) = ∅ := by
    simp [firstTreeWindowLabels]
  change firstStepFamilySourceCombinedLogCoefficient L M D member 1 (firstTreeWindowSite sites 0)
      (firstSourceFiniteInputMap E) (hmsosSampledUVPlanarInputCoefficient Q D.weights E A) i
      (firstTreeWindowLabels sites 0 ∅) -
    firstStepFamilySourceCombinedLogCoefficient L M D member 1 (firstTreeWindowSite sites 0)
      (firstSourceFiniteInputMap E) (hmsosSampledUVPlanarInputCoefficient Q D.weights E 0) i
      (firstTreeWindowLabels sites 0 ∅) = _
  rw [heval, hlabel]

private theorem sampledUVPlanarPattern_support {E : Finset CoefficientRgEdge} (p : FirstSourceFiniteInput E) :
    rgPlanarPatternSupportFinset (firstSourceCombinedPattern (firstSourceFiniteInputMap E p)) =
      hmsosSampledUVPlanarInputSupport p := by
  cases p with
  | inl p => rfl
  | inr e => exact firstSourceFreePattern_support e.val

private theorem sampledUVPlanarTupleWeight_mono_activity
    {P X : Type*} {r : ℕ} (support : P → Finset X) {activity bound : P → ℝ≥0∞}
    (h : ∀ q, activity q ≤ bound q) (edge : X → X → ℝ≥0∞) (p : Fin (r + 1) → P) :
    firstTreePatternTupleWeight support activity edge p ≤
      firstTreePatternTupleWeight support bound edge p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (Finset.prod_le_prod fun q _ => h (p q)) bot_le

private theorem sampledUVPlanarTupleWeight_two_le
    {P X : Type*} {r : ℕ} (support : P → Finset X) (activity : P → ℝ≥0∞)
    (edge : X → X → ℝ≥0∞) (p : Fin (r + 1) → P) :
    (2 : ℝ≥0∞) * firstTreePatternTupleWeight support activity edge p ≤
      firstTreePatternTupleWeight support (fun q => 2 * activity q) edge p := by
  rw [← firstSourceTupleWeight_mul _ _ (fun _ => 2)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_prod (f := fun _ : Fin (r + 1) => (2 : ℝ≥0∞))
      (fun _ _ => one_le_two) (Finset.mem_univ 0)) bot_le

set_option backward.isDefEq.respectTransparency false in
/-- The centered planar row obeys the absolute size and collision tuple
bounds with the same activity. Centering costs at most two, paid at
the vertex level. The collision reserves use the actual joined
footprint of interaction and free vertices
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarCenteredTuple_le_of_gram_and_nodeMass
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (ρ a : ℝ) (hρ : 0 ≤ ρ) (ha : 0 ≤ a)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (base : FirstSourceFiniteInput E → ℝ≥0∞) :
    let input := firstSourceFiniteInputMap E
    let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
    let support := hmsosSampledUVPlanarInputSupport (E := E)
    let edge x y := firstStepFamilyEndpointEdges D (2 * a)
      (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
    (∀ A, ‖A‖ ≤ ρ → ∀ p, coeff A p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input p)).2.2 D.weights).det ≠ 0) →
    (∀ A, ‖A‖ ≤ ρ → ∀ p,
      ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
        (firstSourceCombinedData L M (input p)).2.2 0 (coeff A p) W B) ≤ base p) →
    ∀ A, ‖A‖ ≤ ρ → ∀ (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)),
    let mass := ENNReal.ofReal ‖hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i‖
    mass ≤ firstTreePatternTupleWeight support (fun p => 2 * base p) edge i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞) ∧
    (i ∉ hmsosSampledUVEmbeddedPlanarSet T E →
      mass ≤ ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))) *
        (firstTreePatternTupleWeight support
          (fun p => ENNReal.ofReal (Real.exp (a * (support p).card)) * (2 * base p)) edge i.2 /
            ((i.1 + 1).factorial : ℝ≥0∞))) := by
  intro input coeff support edge hdet hbase A hA i mass
  let term C := firstStepFamilySourceCombinedLogCoefficient L M D member 1
    (Fin.elim0 : Fin 0 → HexCoord) input (coeff C) i ∅
  let reserve p := ENNReal.ofReal (Real.exp (a * (support p).card))
  let rate := ENNReal.ofReal (Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))))
  have hzero : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ ρ := by simpa using hρ
  have hdiff : mass ≤ ENNReal.ofReal ‖term A‖ + ENNReal.ofReal ‖term 0‖ := by
    dsimp only [mass]
    rw [sampledUVPlanarRow_eq_logDifference, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
  constructor
  · let b q := firstTreePatternTupleWeight support q edge i.2 / ((i.1 + 1).factorial : ℝ≥0∞)
    have hb (C : CoefficientRgFiniteSource E) (hC : ‖C‖ ≤ ρ) :
        ENNReal.ofReal ‖term C‖ ≤ b base := by
      have hw := hmsosSampledUVPlanarMixedTuple_le_of_gram D member L M input (coeff C)
        a ha Cg u W B hgram i (fun v => hdet C hC _)
      simp only [input, sampledUVPlanarPattern_support, sampledUVPlanarTreeWeight_image] at hw
      exact hw.trans (ENNReal.div_le_div_right
        (sampledUVPlanarTupleWeight_mono_activity support (hbase C hC) edge i.2) _)
    refine hdiff.trans ((add_le_add (hb A hA) (hb 0 hzero)).trans ?_)
    rw [← two_mul]
    change (2 : ℝ≥0∞) * b base ≤ b (fun p => 2 * base p)
    dsimp only [b]
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (sampledUVPlanarTupleWeight_two_le support base edge i.2) _
  · intro hi
    let b (q : FirstSourceFiniteInput E → ℝ≥0∞) :=
      firstTreePatternTupleWeight support (fun p => reserve p * q p) edge i.2 /
      ((i.1 + 1).factorial : ℝ≥0∞)
    have hb (C : CoefficientRgFiniteSource E) (hC : ‖C‖ ≤ ρ) :
        ENNReal.ofReal ‖term C‖ ≤ rate * b base := by
      have hcoll : ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (((Finset.univ.biUnion (support ∘ i.2)).image Prod.fst : Finset HexCoord) : Set HexCoord) :=
        hi
      have hw := hmsosSampledUVPlanarMixedCollisionTuple_le_of_gram F hT D member L M input (coeff C)
        a ha Cg u W B hgram i (fun v => hdet C hC _)
      simp only [input, Function.comp_apply, sampledUVPlanarPattern_support] at hw
      refine (hw hcoll).trans (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right ?_ _) bot_le)
      exact sampledUVPlanarTupleWeight_mono_activity support
        (fun p => mul_le_mul_of_nonneg_left (hbase C hC p) bot_le) edge i.2
    refine hdiff.trans ((add_le_add (hb A hA) (hb 0 hzero)).trans ?_)
    change rate * b base + rate * b base ≤ rate * b (fun p => 2 * base p)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [← two_mul]
    dsimp only [b]
    rw [← mul_div_assoc]
    apply ENNReal.div_le_div_right
    simp_rw [mul_left_comm (reserve _)]
    exact sampledUVPlanarTupleWeight_two_le support (fun p => reserve p * base p) edge i.2

set_option backward.isDefEq.respectTransparency false in
/-- Absolute summability and the omitted and colliding masses on
the literal planar partition. All three use the same reserved rooted
activity. The tails have prefactor one beyond the source patch's size cutoff
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSummabilityAndTails_of_gram_and_rootedReserve
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (E : Finset CoefficientRgEdge) (ρ a cutoff c δ : ℝ)
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hcutoff : 0 < cutoff) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hsize : (δ * (2 * (E.card : ℝ)) / c) ^ 2 ≤ (T.scale : ℝ))
    (hcSize : c ≤ a * cutoff) (hcSpatial : c ≤ a / (2 * Real.sqrt (6 * F.shapeConstant)))
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (base : FirstSourceFiniteInput E → ℝ≥0∞) :
    let input := firstSourceFiniteInputMap E
    let coeff := hmsosSampledUVPlanarInputCoefficient Q D.weights E
    let support := hmsosSampledUVPlanarInputSupport (E := E)
    let activity p := 2 * base p
    let reserve p := ENNReal.ofReal (Real.exp (a * (support p).card)) * activity p
    let edge x y := firstStepFamilyEndpointEdges D (2 * a)
      (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
    (∀ A, ‖A‖ ≤ ρ → ∀ p, coeff A p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (input p)).2.2 D.weights).det ≠ 0) →
    (∀ A, ‖A‖ ≤ ρ → ∀ p,
      ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
        (firstSourceCombinedData L M (input p)).2.2 0 (coeff A p) W B) ≤ base p) →
    (∀ x, firstTreePatternSeries support reserve edge x ≤ ENNReal.ofReal δ) →
    ∀ A, ‖A‖ ≤ ρ →
      let val := hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅
      let rate := ENNReal.ofReal (Real.exp (-c * Real.sqrt (T.scale : ℝ)))
      Summable (fun i => ‖val i‖) ∧
      (∑' i : {i : hmsosSampledUVEmbeddedPlanarSet T E //
          i.val ∉ hmsosSampledUVSmallPlanarSet T E cutoff}, ENNReal.ofReal ‖val i.val.val‖) ≤ rate ∧
      (∑' i : ↥((hmsosSampledUVEmbeddedPlanarSet T E)ᶜ), ENNReal.ofReal ‖val i.val‖) ≤ rate := by
  intro input coeff support activity reserve edge hdet hbase hroot A hA val rate
  let d := Real.sqrt (6 * F.shapeConstant)
  let b := a / (2 * d)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity [F.shapeConstant_pos])
  have hb : 0 < b := div_pos ha (by positivity)
  have hsymm (x y) : edge x y = edge y x :=
    firstStepFamilyEndpointEdges_symm D (2 * a) _ _
  let P := δ * (2 * (E.card : ℝ))
  have hcut {c' : ℝ} (hcc : c ≤ c') : (P / c') ^ 2 ≤ (T.scale : ℝ) := by
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    exact (pow_le_pow_left₀ (div_nonneg hP (hc.trans_le hcc).le)
      (div_le_div_of_nonneg_left hP hc hcc) 2).trans hsize
  have hr {c' : ℝ} (hcc : c ≤ c') :
      ENNReal.ofReal (Real.exp (-c' * Real.sqrt (T.scale : ℝ))) ≤ rate :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hcc) (Real.sqrt_nonneg _)))
  have hrow := hmsosSampledUVPlanarCenteredTuple_le_of_gram_and_nodeMass Q hT D L M sites member
    E ρ a hρ ha.le Cg u W B hgram base hdet hbase
  refine ⟨?_, ?_, ?_⟩
  · refine hmsosSampledUVPlanarRows_summable_of_rootedMass Q D L M sites member E A
      reserve edge hsymm (ENNReal.ofReal δ) ENNReal.ofReal_ne_top hroot (fun i => ?_)
    refine (hrow A hA i).1.trans (ENNReal.div_le_div_right ?_ _)
    apply sampledUVPlanarTupleWeight_mono_activity support (activity := activity) (bound := reserve)
    intro p
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp (mul_nonneg ha.le (Nat.cast_nonneg _))))
  · have h := hmsosSampledUVOmittedPlanar_le_of_rootedReserve Q D L M sites member T E
      ρ a δ cutoff ha hδ hcutoff (hcut hcSize) activity edge hsymm hroot
      (fun A hA i => (hrow A hA i).1) A hA
    exact h.trans (hr hcSize)
  · have hdecay : b * 2 * Real.sqrt (T.scale : ℝ) =
        a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ (T.scale : ℝ))]
      change a / (2 * d) * 2 * Real.sqrt (T.scale : ℝ) = a * (Real.sqrt (T.scale : ℝ) / d)
      field_simp [hd.ne']
    have h := hmsosSampledUVPlanarCollision_le_of_weightedTuple Q D L M sites member T E
      ρ b δ hb hδ (hcut hcSpatial) reserve edge hsymm hroot (fun A hA i => by
        have h := (hrow A hA i.val).2 i.property
        have he : -a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)) =
            -(2 * b) * Real.sqrt (T.scale : ℝ) := by linarith only [hdecay]
        rw [he] at h
        exact h) A hA
    exact h.trans (hr hcSpatial)

end TiltedIsing.Impl.Transfer

end
