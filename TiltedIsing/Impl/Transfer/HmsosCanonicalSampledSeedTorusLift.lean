-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
public import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import Mathlib.Tactic

/-! # The signed torus history row with the actual exterior legs -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- One connected torus coefficient after inserting the actual
twisted-grid exterior legs. The source multiplier is inserted separately
on the original physical quotient input tuple. -/
@[expose] noncomputable def hmsosSampledUVProjectedTorusTupleCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (rB rW : ℝ)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) : ℂ :=
  let P v := torusFirstTreesInputPattern (i.2 v)
  ((i.1 + 1).factorial : ℂ)⁻¹ * (monomialBasis d).coord U
    (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
        (torusFirstTreesPatchInputSign (P v) *
          torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v))))

/-- Selected-patch readout of a signed torus tuple over an arbitrary
external window. Only active input patch determinants enter the identity
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVSelectedTorusCoordinate
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (rB rW : ℝ)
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
      torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx
        (torusFirstTreesTransformExternal K
          (torusFirstTreesPhysicalExternalVector ST cut y rB rW out) ∘ label) U)

set_option backward.isDefEq.respectTransparency false in
/-- The signed torus coefficient for one choice of interaction labels and
free edges. The colour-swap sign in the physical input cancels the
projected word sign, leaving the same mixed word phase as on the plane. -/
theorem hmsosSampledUVTorusLogCoordinate_eq_selected_of_patchDet
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (rB rW : ℝ)
    {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput) (bare : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex)) :
    let q v := hmsosSampledUVSourceChart (p v)
    let P v := torusFirstTrees_projectPlanarPattern T (q v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (q v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    (∀ v, bare v ≠ 0 → (K v).det ≠ 0) →
    ((r + 1).factorial : ℂ)⁻¹ * (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T fast z y)
        (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
          (torusFirstTreesPatchInputSign (P v) * bare v))) =
      hmsosSampledUVSelectedTorusCoordinate T L M cut fast z y out U rB rW p bare hi := by
  intro q P ST K hdet
  let n v := (firstTreeCanonicalInputData L M (q v)).1
  let phase v := hmsosSampledUVSourceWordPhase L M (p v) * (-1 : ℂ) ^ n v
  let coef v := torusFirstTreesPatchInputSign (P v) * bare v
  let e := torusFirstTreesPhysicalExternalVector ST cut y rB rW out
  have h := witnessMovingSiteCumulant_eq_smul_of_wordPhase cut fast z y rB rW out P ST phase
    (fun v => hmsosSampledUVProjectedSourceWordPhase_spec T L M (p v) (hi v)
      (torusFirstTreesPhysicalSiteVector T cut y rB rW out)) coef
  change gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out (P v) (coef v)) =
    (∏ v, phase v) • gaussianCovarianceJointCumulant (witnessMovingPhysicalPatchCovariance ST fast z y)
      (fun v => coef v • firstTreePatchFullInput e v) at h
  have hd v (hv : coef v ≠ 0) : (K v).det ≠ 0 :=
    hdet v fun hz => hv (by simp [coef, hz])
  change ((r + 1).factorial : ℂ)⁻¹ * (monomialBasis d).coord U _ = _
  rw [h, torusFirstTrees_connectedCumulant_selectedColumns K _ coef e hd,
    map_smul, smul_eq_mul, ← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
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
  unfold hmsosSampledUVSelectedTorusCoordinate
  rw [← mul_assoc (∏ v, phase v), ← Finset.prod_mul_distrib]
  simp_rw [hphase]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The physical torus source factor multiplies the actual site
cumulant. Splitting its vertex coefficients into the physical labels
preserves every exterior coordinate and the activity factorial. -/
theorem hmsosSampledUVRegularTorusProjectedRow_eq_sum_labels
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (rB rW : ℝ)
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
    Δ * hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i =
      ∑ b : I, Δ * (((i.1 + 1).factorial : ℂ)⁻¹ *
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant
          (witnessMovingPhysicalSiteCovariance T fast z y)
          (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
            (torusFirstTreesPatchInputSign (P v) * bare b v)))) := by
  intro Δ I bare P
  let read (c : Fin (i.1 + 1) → ℂ) := ((i.1 + 1).factorial : ℂ)⁻¹ *
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
        (torusFirstTreesPatchInputSign (P v) * c v)))
  let coef v := torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)
  change Δ * read coef = ∑ b : I, Δ * read (bare b)
  rw [← Finset.mul_sum]
  apply congrArg (Δ * ·)
  have hread (c : Fin (i.1 + 1) → ℂ) : read c = (∏ v, c v) * read (fun _ => 1) := by
    have hsmul v : torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
        (torusFirstTreesPatchInputSign (P v) * c v) =
        c v • torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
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

set_option backward.isDefEq.respectTransparency false in
/-- At all physical exterior coordinates of the regular quotient row,
the selected BBF coefficient agrees with the original signed mixed
coefficient after summing the labels. A free edge retains its own
physical source increment (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularTorusProjectedRow_eq_selected_of_patchDet
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (rB rW : ℝ)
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
    Δ * hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i =
      ∑ b : I, Δ * hmsosSampledUVSelectedTorusCoordinate T L M cut fast z y out U rB rW (input b) (bare b) (h b) := by
  intro w Δ I input q h ST K bare hdet
  refine (hmsosSampledUVRegularTorusProjectedRow_eq_sum_labels Q hT w y cut fast z out U rB rW E A i p hi hq hchart hsmall).trans ?_
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (Δ * ·)
  have hp v : torusFirstTrees_projectPlanarPattern T (q b v).1 (h b v) =
      torusFirstTreesInputPattern (i.2 v) :=
    (sampledUVProjectedPattern_eq T (p v) (b v) (hi v) (h b v)).trans
      (sampledUVProjectedInputPattern_eq (p v) (i.2 v) (hi v) (hq v))
  let read (P : Fin (i.1 + 1) → RGTorusPattern T) := ((i.1 + 1).factorial : ℂ)⁻¹ *
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (witnessMovingPhysicalSiteCovariance T fast z y)
      (fun v => torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
        (torusFirstTreesPatchInputSign (P v) * bare b v)))
  change read (torusFirstTreesInputPattern ∘ i.2) = _
  let projected v := torusFirstTrees_projectPlanarPattern T (q b v).1 (h b v)
  have he : projected = torusFirstTreesInputPattern ∘ i.2 := funext hp
  rw [← he]
  exact hmsosSampledUVTorusLogCoordinate_eq_selected_of_patchDet T L M cut fast z y out U rB rW
    (input b) (bare b) (h b) (hdet b)

end TiltedIsing.Impl.Transfer

end
