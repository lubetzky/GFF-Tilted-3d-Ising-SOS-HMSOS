-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletDisc
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedPrefactors
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularFibreBound
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletChartTransport
import all TiltedIsing.Impl.RG.TorusFirstTreesPatternOccurrences
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import all TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumPlanarDensity
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletEndpoints
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourcePrefactor
import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import all TiltedIsing.Impl.RG.TorusFirstTreesPlanarIndexComparison
import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import Mathlib.Tactic

/-! # Signed scalar rows on a regular sampled ultraviolet fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The empty coefficient of the sampled tuple in the signed moving
site convention, with its activity factorial. This applies to free edges
as well as interaction patterns (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVTupleCoefficient_empty_eq_moving
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :
    hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅ =
      ((i.1 + 1).factorial : ℂ)⁻¹ *
        grassmannScalarPart 0 (gaussianCovarianceJointCumulant
          (witnessMovingPhysicalSiteCovariance T fast z y)
          (fun v => torusFirstTreesPhysicalSiteInput cut y 0 0
            (Fin.elim0 : Fin (2 * 0) → QuotientHexVertex (rgPeriodLattice T.basis))
            (torusFirstTreesInputPattern (i.2 v))
            (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (i.2 v)) *
              torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)))) := by
  let n := torusFirstStepSiteCount T
  let C := hmsosSampledUVSiteCovariance T y (sourceFastSetup fast z)
  let c v := torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)
  let X v := ExteriorAlgebra.map
    ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id)
    (c v • hmsosSampledUVAtom (i.2 v))
  let L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0 := 0
  let U v := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ]
    GeneratorSpace n).prodMap L) (X v)
  let J := (torusFirstStepSignedColourSwap n).prodMap
    (LinearMap.id : GeneratorSpace 0 →ₗ[ℂ] GeneratorSpace 0)
  have hC : C.transpose = witnessMovingPhysicalSiteCovariance T fast z y := by
    ext a b
    change hmsosSampledUVSiteCovariance T y (sourceFastSetup fast z) b a = _
    rw [← (rgBerezinCoordinateIndex T).symm_apply_apply b,
      ← (rgBerezinCoordinateIndex T).symm_apply_apply a, hmsosSampledUVSiteCovariance_eq_fastValue]
    simp only [witnessMovingPhysicalSiteCovariance, Matrix.of_apply, Equiv.apply_symm_apply,
      hmsosSampledUVFastValue, witnessMovingFastQuotient, hmsosStoppedMomentum]
  let B (j : Fin n) : GeneratorSpace n × GeneratorSpace 0 := (blackVector j, 0)
  let W (j : Fin n) : GeneratorSpace n × GeneratorSpace 0 := (whiteVector j, 0)
  let out : Fin (2 * 0) → QuotientHexVertex (rgPeriodLattice T.basis) := Fin.elim0
  have hB (j : Fin n) : J (torusFirstTreesPhysicalSiteVector T cut y 0 0 out (j, 0)) = -B j := by
    apply Prod.ext
    · simp [J, torusFirstTreesPhysicalSiteVector, B]
    · funext j
      exact j.elim0
  have hW (j : Fin n) : J (torusFirstTreesPhysicalSiteVector T cut y 0 0 out (j, 1)) = W j := by
    apply Prod.ext
    · simp [J, torusFirstTreesPhysicalSiteVector, W, show (1 : Fin 2) ≠ 0 by decide]
    · funext j
      exact j.elim0
  let Y v := torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (torusFirstTreesInputPattern (i.2 v))
    (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (i.2 v)) * c v)
  have hword (v : Fin (i.1 + 1)) : U v = ExteriorAlgebra.map J (Y v) := by
    let P := torusFirstTreesInputPattern (i.2 v)
    rw [show Y v = torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out P
      (torusFirstTreesPatchInputSign P * c v) from rfl,
      torusFirstTrees_signedSiteInput_map cut y 0 0 out P (c v) J B W hB hW]
    unfold U X
    rw [sampledUVAtom_eq_patternProduct]
    change ExteriorAlgebra.map _ (ExteriorAlgebra.map _
      (c v • ((torusFirstTreesPatternWord P).map _).prod)) = _
    rw [torusFirstTreesPatternWord, torusFirstTrees_patternEdgeList_word_product]
    simp only [map_smul, map_list_prod, List.map_map, Function.comp_def, map_mul, pair, psiB, psiW]
    congr 2
    apply List.map_congr_left
    intro e _
    have hι (u : GeneratorSpace n) :
        ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L)
          (ExteriorAlgebra.map
            ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id)
            (ExteriorAlgebra.ι ℂ u)) =
          ExteriorAlgebra.ι ℂ (u, (0 : GeneratorSpace 0)) := by
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      simp [L]
    let b := (rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1
    let w := (rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1
    change _ = ExteriorAlgebra.ι ℂ (blackVector b, (0 : GeneratorSpace 0)) *
      ExteriorAlgebra.ι ℂ (whiteVector w, (0 : GeneratorSpace 0))
    exact congrArg₂ (· * ·) (hι (blackVector b)) (hι (whiteVector w))
  change (monomialBasis n).coord ∅
      (((i.1 + 1).factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C X) = _
  rw [map_smul, smul_eq_mul, ← sampledUVMap_preserves_scalar L, ←
    torusFirstStep_fastCumulant_naturality_of_external C L X]
  change ((i.1 + 1).factorial : ℂ)⁻¹ *
    (monomialBasis 0).coord ∅ (gaussianCovarianceJointCumulant C U) = _
  rw [show U = fun v => ExteriorAlgebra.map J (Y v) from funext hword]
  rw [show J = (torusFirstStepSignedColourSwap n).prodMap
    (LinearMap.id : GeneratorSpace 0 →ₗ[ℂ] GeneratorSpace 0) from rfl,
    torusFirstStep_signedColourSwap_cumulant, hC]
  rfl

/-- The bare planar coefficient of a labelled interaction vertex or free edge.
For a free edge the source increment multiplies this coefficient. -/
@[expose] noncomputable def hmsosSampledUVPlanarBase
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) : FirstSourceCombinedInput → ℂ
  | .inl p => firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p
  | .inr e => rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge e)

/-- Source factor evaluated at the original planar edge of each input.
A lift changes the edge in this evaluation. -/
@[expose] noncomputable def hmsosSampledUVPlanarSource
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    FirstSourceCombinedInput → ℂ
  | .inl p => rgPlanarPatternSourceMultiplier p.1
      (fun edge => ∑ e : E, if torusFirstStepSourceEdge e.val = edge then A e else 0)
  | .inr e => Complex.exp (if h : e ∈ E then A ⟨e, h⟩ else 0) - 1

set_option backward.isDefEq.respectTransparency false in
/-- At every translate of a planar tuple the actual scalar term is its bare
cumulant times its centered source product at that translate. The factorial
is part of the bare cumulant (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosMovingFirstStepSourceSummand_empty_eq_source_mul
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :
    let input := firstSourceFiniteInputMap E
    let factor (B : CoefficientRgFiniteSource E) := ∏ v, hmsosSampledUVPlanarSource E B (input (i.2 v))
    let coeff := hmsosSampledUVPlanarBase Q D.weights ∘ input
    hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅ i =
      (factor A - factor 0) *
        firstStepFamilySourceCombinedLogCoefficient L M D z 1 (Fin.elim0 : Fin 0 → HexCoord)
          input coeff i ∅ := by
  intro input factor coeff
  have hphys : FirstTreePhysicalSupport (∅ : Finset FieldOccurrence) := by
    simp [FirstTreePhysicalSupport]
  unfold hmsosMovingFirstStepSourceSummand
  rw [ite_eq_left hphys, vacuumSupportSign_empty, one_mul]
  have heval : firstTreeWindowSite sites 0 = (Fin.elim0 : Fin 0 → HexCoord) :=
    funext fun j => j.elim0
  have hlabel : firstTreeWindowLabels sites 0 (∅ : Finset FieldOccurrence) = ∅ := by
    simp [firstTreeWindowLabels]
  let original (B : CoefficientRgFiniteSource E) :=
    firstSourceCombinedCoefficient Q D.weights (fun _ => 1)
      (fun edge => ∑ e : E, if torusFirstStepSourceEdge e.val = edge then B e else 0)
      E (fun e => if h : e ∈ E then B ⟨e, h⟩ else 0) ∘ input
  have hcoeff (B : CoefficientRgFiniteSource E) (j : FirstSourceFiniteInput E) :
      original B j = hmsosSampledUVPlanarSource E B (input j) * coeff j := by
    cases j with
    | inl p => rfl
    | inr e =>
      simp [original, input, coeff, firstSourceFiniteInputMap, firstSourceCombinedCoefficient,
        hmsosSampledUVPlanarSource, hmsosSampledUVPlanarBase, firstSourceFreeCoefficient,
        torusFirstStepSourceEdge, e.property, mul_comm]
  have hterm (B : CoefficientRgFiniteSource E) :
      firstStepFamilySourceCombinedLogCoefficient L M D z 1 (Fin.elim0 : Fin 0 → HexCoord)
          input (original B) i ∅ =
        factor B * firstStepFamilySourceCombinedLogCoefficient L M D z 1
          (Fin.elim0 : Fin 0 → HexCoord) input coeff i ∅ := by
    unfold firstStepFamilySourceCombinedLogCoefficient firstStepFamilySourceCombinedSeriesTerm
      firstStepFamilySourceCombinedCumulant
    simp only [Function.comp_apply, hcoeff, Finset.prod_mul_distrib, firstTreeCovarianceCumulant_smul_inputs,
      map_smul, smul_eq_mul, factor]
    ring
  change firstStepFamilySourceCombinedLogCoefficient L M D z 1 (firstTreeWindowSite sites 0)
      input (original A) i (firstTreeWindowLabels sites 0 ∅) -
    firstStepFamilySourceCombinedLogCoefficient L M D z 1 (firstTreeWindowSite sites 0)
      input (original 0) i (firstTreeWindowLabels sites 0 ∅) = _
  rw [heval, hlabel, hterm, hterm, sub_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Physical planar source evaluation agrees with the source factor on the
mixed lift carrier. In particular a free input whose translated edge is
outside the finite source set has coefficient zero. -/
theorem hmsosSampledUVPlanarSource_combined
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (p : TorusFirstTreesPlanarInput) (b : Bool) :
    hmsosSampledUVPlanarSource E A (p.combined b) =
      p.sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
        (A ∘ (Finset.equivMap _ E).symm) := by
  let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
  have hsum (e : HexVertex × HexVertex) :
      torusFirstTreesPlanarSource Eₚ (A ∘ (Finset.equivMap _ E).symm) e =
        ∑ f : E, if torusFirstStepSourceEdge f.val = e then A f else 0 := by
    unfold torusFirstTreesPlanarSource
    refine (Fintype.sum_equiv (sampledUVSourceReindex E) _ _ ?_).symm
    intro f
    change (if torusFirstStepSourceEdge f.val = e then A f else 0) =
      if ((sampledUVSourceReindex E f).val : TorusFirstTreesPlanarSourceEdge).val = e then
        A ((sampledUVSourceReindex E).symm (sampledUVSourceReindex E f)) else 0
    rw [sampledUVSourceReindex_edge, Equiv.symm_apply_apply]
  cases p with
  | inl P =>
    change rgPlanarPatternSourceMultiplier P _ = rgPlanarPatternSourceMultiplier P _
    exact congrArg (rgPlanarPatternSourceMultiplier P) (funext hsum).symm
  | inr edge =>
    let e := torusFirstTreesPlanarSourceEquiv edge
    have hiff (j : E) : torusFirstStepSourceEdge j.val = edge.val ↔ j.val = e := by
      change (torusFirstTreesPlanarSourceEquiv.symm j.val).val = edge.val ↔ _
      rw [Subtype.val_inj, ← torusFirstTreesPlanarSourceEquiv.apply_eq_iff_eq,
        torusFirstTreesPlanarSourceEquiv.apply_symm_apply]
    change Complex.exp (if h : e ∈ E then A ⟨e, h⟩ else 0) - 1 =
      Complex.exp (torusFirstTreesPlanarSource Eₚ (A ∘ (Finset.equivMap _ E).symm) edge.val) - 1
    rw [hsum]
    congr 2
    by_cases he : e ∈ E
    · rw [dite_eq_left he, Finset.sum_eq_single ⟨e, he⟩]
      · simp [(hiff ⟨e, he⟩).2 rfl]
      · intro j _ hj
        exact ite_eq_right (fun h => hj (Subtype.ext ((hiff j).mp h)))
      · simp
    · rw [dite_eq_right he]
      symm
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => he ((hiff j).mp h ▸ j.property))

/-- Signed selected torus scalar of a labelled tuple. The activity
factorial belongs to this scalar. -/
@[expose] noncomputable def hmsosSampledUVSelectedTorusScalar
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput) (bare : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex)) : ℂ :=
  let q v := hmsosSampledUVSourceChart (p v)
  let n v := (firstTreeCanonicalInputData L M (q v)).1
  let ST v := torusFirstStepCanonicalProjectedPatch T L M (q v) (hi v)
  let K v := rgTorusPatchMatrix (ST v)
    (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
  let C := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST fast z y)
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let idx := firstTreePatchSlotIndex n
  ((r + 1).factorial : ℂ)⁻¹ *
    ((∏ v, hmsosSampledUVSourceWordPhase L M (p v) * (bare v / (K v).det)) *
      torusFirstStepBBFCoordinateSum (d := 0) C (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx (fun _ => 0) ∅)

set_option backward.isDefEq.respectTransparency false in
/-- The signed torus coefficient for one choice of interaction labels and
free edges. The colour-swap sign in the physical input cancels the
projected word sign, leaving the same mixed word phase as on the plane. -/
theorem hmsosSampledUVTorusLog_empty_eq_selected_of_patchDet
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput) (bare : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex)) :
    let q v := hmsosSampledUVSourceChart (p v)
    let P v := torusFirstTrees_projectPlanarPattern T (q v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (q v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let out := (Fin.elim0 : Fin (2 * 0) → QuotientHexVertex (rgPeriodLattice T.basis))
    (∀ v, bare v ≠ 0 → (K v).det ≠ 0) →
    ((r + 1).factorial : ℂ)⁻¹ * grassmannScalarPart 0
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T fast z y)
        (fun v => torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v)
          (torusFirstTreesPatchInputSign (P v) * bare v))) =
      hmsosSampledUVSelectedTorusScalar T L M cut fast z y p bare hi := by
  intro q P ST K out hdet
  let n v := (firstTreeCanonicalInputData L M (q v)).1
  let phase v := hmsosSampledUVSourceWordPhase L M (p v) * (-1 : ℂ) ^ n v
  let coef v := torusFirstTreesPatchInputSign (P v) * bare v
  let e := torusFirstTreesPhysicalExternalVector (d := 0) ST cut y 0 0 out
  have h := witnessMovingSiteCumulant_eq_smul_of_wordPhase (d := 0) cut fast z y 0 0 out P ST phase
    (fun v => hmsosSampledUVProjectedSourceWordPhase_spec T L M (p v) (hi v)
      (torusFirstTreesPhysicalSiteVector T cut y 0 0 (d := 0) out)) coef
  change gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v) (coef v)) =
    (∏ v, phase v) • gaussianCovarianceJointCumulant (witnessMovingPhysicalPatchCovariance ST fast z y)
      (fun v => coef v • firstTreePatchFullInput e v) at h
  have hd v (hv : coef v ≠ 0) : (K v).det ≠ 0 :=
    hdet v fun hz => hv (by simp [coef, hz])
  change ((r + 1).factorial : ℂ)⁻¹ * (monomialBasis 0).coord ∅ _ = _
  rw [h, torusFirstTrees_connectedCumulant_selectedColumns K _ coef e hd,
    map_smul, smul_eq_mul, ← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
  have he : torusFirstTreesTransformExternal K e = 0 := by
    funext j k
    exact k.elim0
  have hphase v : phase v * (coef v / (K v).det) =
      hmsosSampledUVSourceWordPhase L M (p v) * (bare v / (K v).det) := by
    have hn : rgTorusPatternSize (P v) = n v := by
      exact (torusFirstStep_projectPlanarPattern_size T (q v).1 (hi v)).trans
        (firstTreeCanonicalInputData_size L M (q v)).symm
    have hsq : (-1 : ℂ) ^ n v * (-1 : ℂ) ^ n v = 1 := by
      rw [← mul_pow]
      norm_num
    change hmsosSampledUVSourceWordPhase L M (p v) * (-1 : ℂ) ^ n v *
      (((-1 : ℂ) ^ rgTorusPatternSize (P v) * bare v) / (K v).det) = _
    rw [hn, mul_div_assoc, ← mul_assoc, mul_assoc (hmsosSampledUVSourceWordPhase L M (p v)),
      hsq, mul_one]
  unfold hmsosSampledUVSelectedTorusScalar
  rw [he, ← mul_assoc (∏ v, phase v), ← Finset.prod_mul_distrib]
  simp_rw [hphase]
  rfl

/-- Each vertex keeps its thin/fat tag for an interaction, or its unique
free-edge label. The free-edge amplitude is factored out before taking
this finite sum. -/
abbrev HmsosSampledUVLabel (p : TorusFirstTreesPlanarInput) : Type :=
  p.elim (fun _ => Bool) (fun _ => Unit)

noncomputable instance hmsosSampledUVLabelFintype (p : TorusFirstTreesPlanarInput) :
    Fintype (HmsosSampledUVLabel p) := by
  cases p with
  | inl P => exact inferInstanceAs (Fintype Bool)
  | inr e => exact inferInstanceAs (Fintype Unit)

/-- Incorporate the thin/fat label where applicable, preserving the
distinction between a free edge and a thin interaction on that edge. -/
@[expose] noncomputable def hmsosSampledUVLabelInput :
    (p : TorusFirstTreesPlanarInput) → HmsosSampledUVLabel p → FirstSourceCombinedInput
  | .inl P, b => .inl (P, b)
  | .inr e, _ => .inr (torusFirstTreesPlanarSourceEquiv e)

private theorem sampledUVProjectedPattern_eq
    (T : RGTorusShape) (p : TorusFirstTreesPlanarInput) (b : HmsosSampledUVLabel p)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (hmsosSampledUVLabelInput p b)).1 :
        Set HexVertex)) :
    torusFirstTrees_projectPlanarPattern T (hmsosSampledUVSourceChart (hmsosSampledUVLabelInput p b)).1 hi' =
      (p.project T hi).elim id torusFirstTreesFreeSourcePattern := by
  cases p with
  | inl P => rfl
  | inr e =>
    let f := torusFirstTreesPlanarSourceEquiv e
    have hf : torusFirstStepSourceEdge f = e.val :=
      congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
    apply Subtype.ext
    change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (firstSourceFreePattern f) : Set HexVertex) at hi'
    change (torusFirstTrees_projectPlanarPattern T (firstSourceFreePattern f) hi').val =
      {rgPlanarEdgeOrbit T e.val}
    rw [torusFirstStep_projectPlanarPattern_edges]
    have h := sampledUVFreePattern_edges f
    change rgPlanarPatternEdges (firstSourceFreePattern f) = {torusFirstStepSourceEdge f} at h
    rw [h, hf, Finset.image_singleton]

/-- The two labels of every regular interaction give exactly its torus
base scalar. The free summand is a single physical edge with its Berezin
weight. This is the label identity prior to any patch determinant or
covariance estimate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVTorusBase_eq_sum_labels
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {S : Finset (RGTorusEdgeOrbit T)} (q : TorusFirstTreesInput T S) (p : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val q)
    (hchart : ∀ P, p = Sum.inl P →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hsmall : ∀ P, q = Sum.inl P → (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ)) :
    torusFirstTreesInputBaseScalar F β ξ hT w y q =
      ∑ b : HmsosSampledUVLabel p, (hmsosSampledUVLabelInput p b).elim
        (firstTreeCanonicalInputCoefficient Q w y)
        (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e)) := by
  cases p with
  | inl P =>
    cases q with
    | inr e => simp [TorusFirstTreesPlanarInput.project] at hq
    | inl R =>
      have hR : torusFirstTrees_projectPlanarPattern T P hi = R := Sum.inl.inj hq
      have hb := torusFirstStepImageTorusBase_projected F T hT (hβ := hβ) (hξ := hξ)
        Q w y P (hchart P rfl) hi (by rw [hR]; exact hsmall R rfl)
      have hs : rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) =
          rgPlanarPatternSize P := torusFirstStep_projectPlanarPattern_size T P hi
      simp only [torusFirstStepImageTorusBase, torusFirstTreesInputPattern,
        torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Pi.zero_apply,
        Complex.exp_zero, Finset.prod_const_one, mul_one, torusFirstTreesPatchInputSign, hs] at hb
      change torusFirstTreesInputBaseScalar F β ξ hT w y (Sum.inl R : TorusFirstTreesInput T S) =
        ∑ b : Bool, firstTreeCanonicalInputCoefficient Q w y (P, b)
      rw [← hR]
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hb
  | inr e =>
    cases q with
    | inl P => simp [TorusFirstTreesPlanarInput.project] at hq
    | inr f =>
      have hf : rgPlanarEdgeOrbit T e.val = f.val := Sum.inr.inj hq
      let g := torusFirstTreesPlanarSourceEquiv e
      have hg : torusFirstStepSourceEdge g = e.val :=
        congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
      change rgBerezinEdgeCoefficient T w y f.val =
        ∑ _ : Unit, rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge g)
      rw [Fintype.sum_unique, hg, ← hf]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The literal centered torus row restricted to one regular tuple, split
over its physical interaction labels. The free branch has exactly one
label and its actual projected source factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularTorusRow_eq_sum_labels
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hq : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.2 v))
    (hchart : ∀ v P, p v = Sum.inl P →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hsmall : ∀ v P, i.2 v = Sum.inl P → (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ)) :
    let Δ := hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
      hmsosSampledUVTupleSource i.2 0
    let I := ∀ v, HmsosSampledUVLabel (p v)
    let bare (b : I) v := (hmsosSampledUVLabelInput (p v) (b v)).elim
      (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    let P v := torusFirstTreesInputPattern (i.2 v)
    let out := (Fin.elim0 : Fin (2 * 0) → QuotientHexVertex (rgPeriodLattice T.basis))
    Δ * hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅ =
      ∑ b : I, Δ * (((i.1 + 1).factorial : ℂ)⁻¹ *
        grassmannScalarPart 0 (gaussianCovarianceJointCumulant
          (witnessMovingPhysicalSiteCovariance T fast z y)
          (fun v => torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v)
            (torusFirstTreesPatchInputSign (P v) * bare b v)))) := by
  intro Δ I bare P out
  let read (c : Fin (i.1 + 1) → ℂ) := ((i.1 + 1).factorial : ℂ)⁻¹ *
    grassmannScalarPart 0 (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v)
        (torusFirstTreesPatchInputSign (P v) * c v)))
  let coef v := torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)
  rw [hmsosSampledUVTupleCoefficient_empty_eq_moving F β ξ hT w fast z y cut i]
  change Δ * read coef = ∑ b : I, Δ * read (bare b)
  rw [← Finset.mul_sum]
  apply congrArg (Δ * ·)
  have hread (c : Fin (i.1 + 1) → ℂ) : read c = (∏ v, c v) * read (fun _ => 1) := by
    have hsmul v : torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v)
        (torusFirstTreesPatchInputSign (P v) * c v) =
        c v • torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v)
          (torusFirstTreesPatchInputSign (P v) * 1) := by
      simp only [torusFirstTreesPhysicalSiteInput, smul_smul, mul_one,
        mul_comm (torusFirstTreesPatchInputSign (P v)) (c v)]
    simp only [read, hsmul, firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul,
      mul_left_comm]
  rw [hread coef]
  simp_rw [hread (bare _)]
  rw [← Finset.sum_mul]
  apply congrArg (· * read (fun _ => 1))
  let localCoeff v (b : HmsosSampledUVLabel (p v)) :=
    (hmsosSampledUVLabelInput (p v) b).elim (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
  have hc v : coef v = ∑ b, localCoeff v b :=
    hmsosSampledUVTorusBase_eq_sum_labels Q hT w y (i.2 v) (p v) (hi v) (hq v) (hchart v) (hsmall v)
  simp only [hc]
  exact Fintype.prod_sum localCoeff

theorem hmsosSampledUVLabelInput_chart_support
    (p : TorusFirstTreesPlanarInput) (b : HmsosSampledUVLabel p) :
    rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (hmsosSampledUVLabelInput p b)).1 =
      p.support := by
  cases p with
  | inl P => rfl
  | inr e =>
    let f := torusFirstTreesPlanarSourceEquiv e
    have hf : torusFirstStepSourceEdge f = e.val :=
      congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
    change rgPlanarPatternSupportFinset (firstSourceFreePattern f) = {e.val.1, e.val.2}
    unfold rgPlanarPatternSupportFinset
    have h := sampledUVFreePattern_edges f
    change rgPlanarPatternEdges (firstSourceFreePattern f) = {torusFirstStepSourceEdge f} at h
    rw [h, hf, Finset.singleton_biUnion]

private theorem sampledUVProjectedInputPattern_eq
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (h : p.project T hi = Sum.map id Subtype.val q) :
    (p.project T hi).elim id torusFirstTreesFreeSourcePattern = torusFirstTreesInputPattern q := by
  rw [h]
  cases q <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact signed torus row in the mixed regular fibre. Its projected
source factor multiplies each thin/fat choice and its unique free-edge
choices exactly once. The selected determinant is only used at an
active vertex, so the identity permits singular unit twists. -/
theorem hmsosSampledUVRegularTorusRow_eq_selected_of_patchDet
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (E : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hq : ∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.2 v))
    (hchart : ∀ v P, p v = Sum.inl P →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hsmall : ∀ v P, i.2 v = Sum.inl P → (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ)) :
    let w := cut.cutoff.weights
    let Δ := hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
      hmsosSampledUVTupleSource i.2 0
    let I := ∀ v, HmsosSampledUVLabel (p v)
    let input (b : I) v := hmsosSampledUVLabelInput (p v) (b v)
    let q (b : I) v := hmsosSampledUVSourceChart (input b v)
    let h (b : I) v : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (q b v).1 : Set HexVertex) := by
      rw [show rgPlanarPatternSupportFinset (q b v).1 = (p v).support from
        hmsosSampledUVLabelInput_chart_support (p v) (b v)]
      exact hi v
    let ST (b : I) v := torusFirstStepCanonicalProjectedPatch T L M (q b v) (h b v)
    let K (b : I) v := rgTorusPatchMatrix (ST b v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let bare (b : I) v := (input b v).elim (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    (∀ b v, bare b v ≠ 0 → (K b v).det ≠ 0) →
    Δ * hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅ =
      ∑ b : I, Δ * hmsosSampledUVSelectedTorusScalar T L M cut fast z y (input b) (bare b) (h b) := by
  intro w Δ I input q h ST K bare hdet
  refine (hmsosSampledUVRegularTorusRow_eq_sum_labels Q hT w y cut fast z E A i p hi hq hchart hsmall).trans ?_
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (Δ * ·)
  have hp v : torusFirstTrees_projectPlanarPattern T (q b v).1 (h b v) =
      torusFirstTreesInputPattern (i.2 v) :=
    (sampledUVProjectedPattern_eq T (p v) (b v) (hi v) (h b v)).trans
      (sampledUVProjectedInputPattern_eq (p v) (i.2 v) (hi v) (hq v))
  let out : Fin (2 * 0) → QuotientHexVertex (rgPeriodLattice T.basis) := Fin.elim0
  let read (P : Fin (i.1 + 1) → RGTorusPattern T) := ((i.1 + 1).factorial : ℂ)⁻¹ *
    grassmannScalarPart 0 (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y 0 0 (d := 0) out (P v)
        (torusFirstTreesPatchInputSign (P v) * bare b v)))
  change read (torusFirstTreesInputPattern ∘ i.2) = _
  let projected v := torusFirstTrees_projectPlanarPattern T (q b v).1 (h b v)
  have he : projected = torusFirstTreesInputPattern ∘ i.2 := funext hp
  rw [← he]
  exact hmsosSampledUVTorusLog_empty_eq_selected_of_patchDet T L M cut fast z y
    (input b) (bare b) (h b) (hdet b)

private theorem sampledUVCombinedSupport_translate
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : TorusFirstTreesPlanarInput)
    (b : Bool) (a : HexCoord) :
    firstTreePatchSupport (firstSourceCombinedData L M ((hmsosSampledUVTranslateInput a p).combined b)).2.2 =
      (firstTreePatchSupport (firstSourceCombinedData L M (p.combined b)).2.2).image
        (translateHex (firstBulkFourierShift a)) := by
  rw [combined_support, combined_support, sampledUVTranslateInput_support]
  simp only [Finset.image_image, Function.comp_def, firstBulkPatchVertex_translate]

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVCombinedWord_prod_translate
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : TorusFirstTreesPlanarInput)
    (b : Bool) (a : HexCoord) {V : Type} [AddCommGroup V] [Module ℂ V] :
    let q := p.combined b
    let q' := (hmsosSampledUVTranslateInput a p).combined b
    let S := (firstSourceCombinedData L M q).2.2
    let S' := (firstSourceCombinedData L M q').2.2
    let e := firstBulkTranslatedSlotMap S S' (firstBulkFourierShift a)
      (sampledUVCombinedSupport_translate L M p b a)
    ∀ f : (Fin (firstSourceCombinedData L M q').1 × Bool) → V,
      ((firstSourceCombinedWord L M q').map (fun x => ExteriorAlgebra.ι ℂ (f x))).prod =
      ((firstSourceCombinedWord L M q).map (fun x => ExteriorAlgebra.ι ℂ (f (e x)))).prod := by
  cases p with
  | inl P =>
    intro q q' S S' e f
    exact firstBulkCanonicalWord_prod_translate L L M M P (firstBulkTranslatePattern a P)
      b b a (firstBulkTranslatePattern_set a P) f
  | inr edge =>
    intro q q' S S' e f
    have he : ∀ x : Fin 1 × Bool, e x = x := by
      intro x
      exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (firstBulkTranslatedSlotMap_color S S' _ _ x)
    change ([(0,true),(0,false)].map (fun x : Fin 1 × Bool => ExteriorAlgebra.ι ℂ (f x))).prod =
      ([(0,true),(0,false)].map (fun x : Fin 1 × Bool => ExteriorAlgebra.ι ℂ (f (e x)))).prod
    simp only [he]

private theorem sampledUVPlanarBase_translate
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (p : TorusFirstTreesPlanarInput) (b : Bool) (a : HexCoord) :
    hmsosSampledUVPlanarBase Q w ((hmsosSampledUVTranslateInput a p).combined b) =
      hmsosSampledUVPlanarBase Q w (p.combined b) := by
  cases p with
  | inl P =>
    exact firstBulkCanonicalCoefficient_translate Q w (fun _ => 1) P
      (firstBulkTranslatePattern a P) b a (firstBulkTranslatePattern_set a P)
  | inr e =>
    have he : torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e) = e.val :=
      congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e)
    let e' : TorusFirstTreesPlanarSourceEdge :=
      ⟨rgTranslatePlanarEdge a e.val, honeycomb_translate_adj a e.property.1, e.property.2⟩
    have he' : torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e') = e'.val :=
      congrArg Subtype.val (torusFirstTreesPlanarSourceEquiv.symm_apply_apply e')
    change rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e')) =
      rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
        (torusFirstStepSourceEdge (torusFirstTreesPlanarSourceEquiv e))
    rw [he, he']
    simp only [e', rgPlanarBerezinEdgeCoefficient, rgTranslatePlanarEdge, edgeOrientation_translateSurfaceEdge]

set_option backward.isDefEq.respectTransparency false in
/-- The bare mixed planar cumulant on independently translated inputs.
Each patch is transported from its reference labels. Source factors
are evaluated on the translated inputs before applying this equality. -/
theorem hmsosSampledUVPlanarCumulant_lift_eq
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput) (b : Fin (r + 1) → Bool)
    (a : Fin (r + 1) → HexCoord) :
    let q v := (p v).combined (b v)
    let q' v := (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v)
    let S v := (firstSourceCombinedData L M (q v)).2.2.translate (a v)
    let e := firstStepFamilyPatchOriginalExternal S D z 1 (Fin.elim0 : Fin 0 → HexCoord)
    let coeff := hmsosSampledUVPlanarBase Q D.weights
    firstStepFamilySourceCombinedCumulant L M D z 1 Fin.elim0 q' (coeff ∘ q') =
      gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D z)
        (fun v => coeff (q v) • ((firstSourceCombinedWord L M (q v)).map (fun j =>
          ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, j.1⟩, j.2)))).prod) := by
  intro q q' S e coeff
  let S₀ v := (firstSourceCombinedData L M (q v)).2.2
  let S' v := (firstSourceCombinedData L M (q' v)).2.2
  let hs v := sampledUVCombinedSupport_translate L M (p v) (b v) (a v)
  let E v := firstBulkTranslatedSlotMap (S₀ v) (S' v) (firstBulkFourierShift (a v)) (hs v)
  let ew v j := (E v (j, true)).1
  let eb v j := (E v (j, false)).1
  have hb v j : selectedPatchFourierCoord (-(S' v).black (eb v j)) =
      selectedPatchFourierCoord (-(S v).black j) + 0 := by
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S₀ v) (S' v) _ (hs v)).1 j]
    change _ = selectedPatchFourierCoord (-((S₀ v).black j + a v))
    rw [selectedPatchFourierCoord_neg_add]
  have hw v j : selectedPatchFourierCoord (-(S' v).white (ew v j)) =
      selectedPatchFourierCoord (-(S v).white j) + 0 := by
    rw [add_zero, (firstBulkTranslatedSlotMap_endpoints (S₀ v) (S' v) _ (hs v)).2 j]
    change _ = selectedPatchFourierCoord (-((S₀ v).white j + a v))
    rw [selectedPatchFourierCoord_neg_add]
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate S S' ew eb D z 1
    (Fin.elim0 : Fin 0 → HexCoord) 0 hb hw (fun v => firstSourceCombinedWord L M (q v))
    (coeff ∘ q)
  have hm v j : firstBulkPatchWordMap ew eb v j = E v j := by
    apply Prod.ext
    · rcases j with ⟨j, b⟩
      cases b <;> rfl
    · exact (firstBulkTranslatedSlotMap_color (S₀ v) (S' v) _ (hs v) j).symm
  simp only [hm, add_zero] at he
  unfold firstStepFamilySourceCombinedCumulant
  dsimp only
  have hcoef v : coeff (q' v) = coeff (q v) := sampledUVPlanarBase_translate Q D.weights (p v) (b v) (a v)
  simp_rw [Function.comp_apply, hcoef]
  refine Eq.trans ?_ he
  congr 1
  funext v
  congr 1
  have hword := sampledUVCombinedWord_prod_translate L M (p v) (b v) (a v)
    (fun j => firstTreePatchFullVector
      (firstStepFamilyPatchOriginalExternal S' D z 1 (Fin.elim0 : Fin 0 → HexCoord))
      (⟨v,j.1⟩,j.2))
  simpa only [firstBulkTranslatedSlotMap_color] using hword

/-- Signed selected planar scalar, retaining the activity factorial and
using the reference slots displaced by the individual input lifts. -/
@[expose] noncomputable def hmsosSampledUVSelectedPlanarScalar
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (a : Fin (r + 1) → HexCoord)
    (coeff : Fin (r + 1) → ℂ) : ℂ :=
  let patch v := (firstSourceCombinedData L M (p v)).2.2
  let n v := (firstSourceCombinedData L M (p v)).1
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let idx := firstTreePatchSlotIndex n
  ((r + 1).factorial : ℂ)⁻¹ *
    ((∏ v, hmsosSampledUVSourceWordPhase L M (p v) *
        (coeff v / (selectedPatchMatrix (patch v) D.weights).det)) *
      torusFirstStepBBFCoordinateSum (d := 0)
        (firstStepFamilyPatchCovariance (fun v => (patch v).translate (a v)) D z)
        (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (fun _ => 0) ∅)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVSelectedPlanarScalar_eq
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (a : Fin (r + 1) → HexCoord)
    (coeff : Fin (r + 1) → ℂ)
    (hdet : ∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (p v)).2.2 D.weights).det ≠ 0) :
    let S v := (firstSourceCombinedData L M (p v)).2.2.translate (a v)
    let site := (Fin.elim0 : Fin 0 → HexCoord)
    let e := firstStepFamilyPatchOriginalExternal S D z 1 site
    ((r + 1).factorial : ℂ)⁻¹ * (monomialBasis 0).coord ∅
      (gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D z)
        (fun v => coeff v • ((firstSourceCombinedWord L M (p v)).map
          (fun j => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, j.1⟩, j.2)))).prod)) =
        hmsosSampledUVSelectedPlanarScalar D z L M p a coeff := by
  intro S site e
  let phase v := hmsosSampledUVSourceWordPhase L M (p v)
  have hword v :
      coeff v • ((firstSourceCombinedWord L M (p v)).map
        (fun j => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, j.1⟩, j.2)))).prod =
        phase v • (coeff v • firstTreePatchFullInput e v) := by
    have h := hmsosSampledUVSourceWordPhase_spec L M (p v) _
      (fun j => firstTreePatchFullVector e (⟨v, j.1⟩, j.2))
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      ← ExteriorAlgebra.ιMulti_apply] at h
    rw [h, smul_comm]
    rfl
  have hdet' v (hv : coeff v ≠ 0) : (selectedPatchMatrix (S v) D.weights).det ≠ 0 := by
    simpa only [S, selectedPatchMatrix_translate] using hdet v hv
  simp_rw [hword]
  rw [firstTreeCovarianceCumulant_smul_inputs,
    firstStepFamilyPatchOriginalCumulant_eq S D z 1 site coeff hdet', map_smul, smul_eq_mul]
  unfold firstStepFamilyPatchCumulant hmsosSampledUVSelectedPlanarScalar
  rw [← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even _))]
  have he : firstStepFamilyPatchConvolutionVector S D z 1 site = 0 := by
    funext j k
    exact k.elim0
  simp only [he, phase, S, selectedPatchMatrix_translate, Finset.prod_mul_distrib, mul_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A physical planar row on a labelled mixed lift uses the translated
source increment and the signed selected cumulant on the reference slots. -/
theorem hmsosSampledUVRegularPlanarRow_eq_lifted_selected_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput) (b : Fin (i.1 + 1) → Bool)
    (a : Fin (i.1 + 1) → HexCoord)
    (hlift : ∀ v, firstSourceFiniteInputMap E (i.2 v) =
      (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v)) :
    let q v := (p v).combined (b v)
    let lift v := hmsosSampledUVTranslateInput (a v) (p v)
    let coeff v := hmsosSampledUVPlanarBase Q D.weights (q v)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let factor (B : CoefficientRgFiniteSource E) :=
      ∏ v, (lift v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    (∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L M (q v)).2.2 D.weights).det ≠ 0) →
    hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅ i =
      (factor A - factor 0) * hmsosSampledUVSelectedPlanarScalar D z L M q a coeff := by
  intro q lift coeff Eₚ factor hdet
  let site : Fin 0 → HexCoord := Fin.elim0
  let m : Fin (i.1 + 1) → FirstSourceCombinedInput := firstSourceFiniteInputMap E ∘ i.2
  let m' v := (lift v).combined (b v)
  have hm : m = m' := funext hlift
  have hsource (B : CoefficientRgFiniteSource E) :
      (∏ v, hmsosSampledUVPlanarSource E B (m v)) = factor B := by
    rw [hm]
    exact Finset.prod_congr rfl fun v _ => hmsosSampledUVPlanarSource_combined E B (lift v) (b v)
  have hbare : firstStepFamilySourceCombinedLogCoefficient L M D z 1 site
      (firstSourceFiniteInputMap E) (hmsosSampledUVPlanarBase Q D.weights ∘ firstSourceFiniteInputMap E)
      i ∅ = hmsosSampledUVSelectedPlanarScalar D z L M q a coeff := by
    change (monomialBasis 0).coord ∅
      (((i.1 + 1).factorial : ℂ)⁻¹ • firstStepFamilySourceCombinedCumulant L M D z 1 site
        m (hmsosSampledUVPlanarBase Q D.weights ∘ m)) = _
    rw [hm]
    change (monomialBasis 0).coord ∅ (_ •
      firstStepFamilySourceCombinedCumulant L M D z 1 Fin.elim0
        (fun v => (hmsosSampledUVTranslateInput (a v) (p v)).combined (b v))
        (hmsosSampledUVPlanarBase Q D.weights ∘ m')) = _
    rw [hmsosSampledUVPlanarCumulant_lift_eq Q D z L M p b a, map_smul, smul_eq_mul]
    exact sampledUVSelectedPlanarScalar_eq D z L M q a coeff hdet
  have h := hmsosMovingFirstStepSourceSummand_empty_eq_source_mul Q D z L M sites E A i
  change _ = ((∏ v, hmsosSampledUVPlanarSource E A (m v)) -
      ∏ v, hmsosSampledUVPlanarSource E 0 (m v)) *
        firstStepFamilySourceCombinedLogCoefficient L M D z 1 site (firstSourceFiniteInputMap E)
          (hmsosSampledUVPlanarBase Q D.weights ∘ firstSourceFiniteInputMap E) i ∅ at h
  rwa [hsource, hsource, hbare] at h

/-- When a free input belongs to the fixed source support it has a unique
physical finite input. Interactions always belong to that carrier. -/
@[expose] def hmsosSampledUVFiniteInputEligible (E : Finset CoefficientRgEdge) :
    FirstSourceCombinedInput → Prop :=
  Sum.elim (fun _ => True) (· ∈ E)

@[expose] def hmsosSampledUVFiniteInput (E : Finset CoefficientRgEdge) :
    (p : FirstSourceCombinedInput) → hmsosSampledUVFiniteInputEligible E p → FirstSourceFiniteInput E
  | .inl p, _ => .inl p
  | .inr e, he => .inr ⟨e, he⟩

private theorem sampledUVFiniteInputMap_input (E : Finset CoefficientRgEdge)
    (p : FirstSourceCombinedInput) (h : hmsosSampledUVFiniteInputEligible E p) :
    firstSourceFiniteInputMap E (hmsosSampledUVFiniteInput E p h) = p := by
  cases p <;> rfl

private theorem sampledUVPlanarSource_zero_of_ineligible
    (E : Finset CoefficientRgEdge) (B : CoefficientRgFiniteSource E)
    (p : FirstSourceCombinedInput) (h : ¬ hmsosSampledUVFiniteInputEligible E p) :
    hmsosSampledUVPlanarSource E B p = 0 := by
  cases p with
  | inl p => exact (h trivial).elim
  | inr e =>
    change e ∉ E at h
    simp [hmsosSampledUVPlanarSource, h]

private theorem sampledUVPlanarCovariance_common_translate
    {V : Type} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (patch : ∀ v, SelectedPatchSupport (n v) (t v)) (a : V → HexCoord) (c : HexCoord) :
    firstStepFamilyPatchCovariance (fun v => (patch v).translate (a v + c)) D z =
      firstStepFamilyPatchCovariance (fun v => (patch v).translate (a v)) D z := by
  ext i j
  rw [lastMode_movingPlanarVacuum_liftedCovariance_apply patch _ D z _ (fun _ => rfl),
    lastMode_movingPlanarVacuum_liftedCovariance_apply patch _ D z _ (fun _ => rfl)]
  simp only [← add_assoc, add_sub_add_right_eq_sub]

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed relative lift, sum exactly the finite-source planar terms
over its common periods. The words, selected covariance, determinant
prefactors and factorial are common to these translates. The source
factor is evaluated separately at every translated physical tuple.
A translated free edge outside the finite source set contributes zero
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularPlanarCommonPeriod_eq_sourceSum_mul_of_patchDet
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape}
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (z : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (b : Fin (r + 1) → Bool) (a : Fin (r + 1) → HexCoord) :
    let Γ : Type := ↥(rgPeriodLattice T.basis)
    let q v := (p v).combined (b v)
    let lift (u : Γ) v := hmsosSampledUVTranslateInput (a v + u.val) (p v)
    let eligible u := ∀ v, hmsosSampledUVFiniteInputEligible E ((lift u v).combined (b v))
    let tuple (u : {u : Γ // eligible u}) : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) :=
      ⟨r, fun v => hmsosSampledUVFiniteInput E ((lift u.val v).combined (b v)) (u.property v)⟩
    let patch v := (firstSourceCombinedData L M (q v)).2.2
    let coeff v := hmsosSampledUVPlanarBase Q D.weights (q v)
    let bare := hmsosSampledUVSelectedPlanarScalar D z L M q a coeff
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let source (B : CoefficientRgFiniteSource E) (u : Γ) :=
      ∏ v, (lift u v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    let increment (u : Γ) := source A u - source 0 u
    (∀ v, coeff v ≠ 0 → (selectedPatchMatrix (patch v) D.weights).det ≠ 0) →
    (∑' u : {u : Γ // eligible u}, hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅ (tuple u)) =
      tsum increment * bare := by
  intro Γ q lift eligible tuple patch coeff bare Eₚ source Δ hdet
  have hzero (u : Γ) (hu : ¬ eligible u) : Δ u = 0 := by
    obtain ⟨v, hv⟩ := not_forall.mp hu
    have hprod (B : CoefficientRgFiniteSource E) : source B u = 0 := by
      unfold source
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      rw [← hmsosSampledUVPlanarSource_combined E B (lift u v) (b v)]
      exact sampledUVPlanarSource_zero_of_ineligible E B _ hv
    exact sub_eq_zero.mpr ((hprod A).trans (hprod 0).symm)
  have hrow (u : {u : Γ // eligible u}) :
      hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅ (tuple u) = Δ u.val * bare := by
    have ht := hmsosSampledUVRegularPlanarRow_eq_lifted_selected_of_patchDet Q D z L M sites E A
      (tuple u) p b (fun v => a v + u.val.val)
      (fun v => sampledUVFiniteInputMap_input E _ _) hdet
    have hshift : hmsosSampledUVSelectedPlanarScalar D z L M q (fun v => a v + u.val.val) coeff = bare := by
      unfold hmsosSampledUVSelectedPlanarScalar bare
      dsimp only
      rw [sampledUVPlanarCovariance_common_translate D z patch a u.val.val]
      rfl
    change _ = Δ u.val *
      hmsosSampledUVSelectedPlanarScalar D z L M q (fun v => a v + u.val.val) coeff at ht
    exact ht.trans (congrArg (Δ u.val * ·) hshift)
  let active : Set Γ := {u | eligible u}
  have ht : (∑' u : Γ, Δ u * bare) =
      ∑' u : {u : Γ // eligible u}, Δ u.val * bare := by
    change _ = ∑' u : active, (fun v => Δ v * bare) u.val
    rw [tsum_subtype active (fun v => Δ v * bare)]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ active
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, hzero u hu, zero_mul]
  simp_rw [hrow]
  rw [← ht, tsum_mul_right]

/-- Transport the signed bare mixed prefactor with the slot product.
The source increments are kept outside this transport and later evaluated
at the projected tuple and at the individual planar translates. -/
theorem hmsosSampledUVBarePrefactors_transport
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (hmsosSampledUVSourceChart (p v)).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let q v := hmsosSampledUVSourceChart (p v)
    let patch v := (firstTreeCanonicalInputData L M (q v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (q v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let φ v := hmsosSampledUVSourceWordPhase L M (p v)
    let coef v := (p v).elim (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    (∏ v, φ v * (coef v / (K v).det)) * hmsosSampledUVSlotProduct L M q y =
      ∏ v, φ v * (hmsosSampledUVPlanarBase Q w (p v) / (selectedPatchMatrix (patch v) w).det) := by
  intro q patch ST K φ coef
  have hbare (x : FirstSourceCombinedInput) :
      ∃ J : Finset FirstSourceEdge, ∃ a : FirstSourceEdge → ℂ,
        ∀ twist : Fin 3 → ℂ, firstSourceCombinedCoefficient Q w twist 0 J a x =
          x.elim (firstTreeCanonicalInputCoefficient Q w twist)
            (fun e => rgPlanarBerezinEdgeCoefficient w twist (torusFirstStepSourceEdge e)) := by
    cases x with
    | inl P =>
      exact ⟨∅, 0, fun twist => by simp [firstSourceCombinedCoefficient,
        rgPlanarPatternSourceMultiplier]⟩
    | inr e =>
      refine ⟨{e}, fun _ => Complex.log 2, fun twist => ?_⟩
      norm_num [firstSourceCombinedCoefficient, firstSourceFreeCoefficient, torusFirstStepSourceEdge,
        Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  unfold hmsosSampledUVSlotProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  obtain ⟨J, a, hc⟩ := hbare (p v)
  have htransport := hmsosSampledUVSourcePrefactor_eq F T hT Q L M (p v) (hi v) (hsmall v)
    w y hy₀ hy₁ hy₂ 0 J a
  dsimp only at htransport
  rw [hc y, hc (fun _ => 1)] at htransport
  have hb (x : FirstSourceCombinedInput) :
      x.elim (firstTreeCanonicalInputCoefficient Q w (fun _ => 1))
          (fun e => rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge e)) =
        hmsosSampledUVPlanarBase Q w x := by
    cases x <;> rfl
  rw [hb] at htransport
  change φ v * (coef v / (K v).det) * _ = _
  rw [mul_assoc, htransport]

end TiltedIsing.Impl.Transfer

end
