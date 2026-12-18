-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletChartTransport
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletExteriorBudget
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSelectedGram
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarks
import TiltedIsing.Impl.RG.TorusFirstTreesFatStencil
import TiltedIsing.Impl.RG.TorusFirstTreesCombinedSiteTuples
import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import TiltedIsing.Impl.RG.FirstTreesWindowSeries
import Mathlib.Tactic

/-! # Absolute summability of the finite sampled ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG Dimers Filter
open scoped Classical ENNReal Topology InnerProductSpace FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVPatchColumn_norm_sum_le
    {T : RGTorusShape} {n t : ℕ} (ST : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1) (j : Fin n) :
    ∑ i, ‖rgTorusPatchMatrix ST
      (torusEntropyPatches_actualBerezinPatchKernel T w y) i j‖ ≤ 3 := by
  by_cases hj : ST.patch j = none
  · have h (i : Fin n) : rgTorusPatchMatrix ST
        (torusEntropyPatches_actualBerezinPatchKernel T w y) i j = if i = j then 1 else 0 := by
      by_cases hi : i = j
      · subst i
        simp [rgTorusPatchMatrix, hj]
      · by_cases hp : ST.patch i = none
        · simp [rgTorusPatchMatrix, hi, hp]
        · simp only [rgTorusPatchMatrix, hp, ite_false, hj, Ne.symm hp, hi]
    simp only [h]
    simp_rw [apply_ite Norm.norm, norm_one, norm_zero]
    simp
  have h (i : Fin n) : rgTorusPatchMatrix ST
      (torusEntropyPatches_actualBerezinPatchKernel T w y) i j =
        ∑ r : Fin 3, if ST.patch i = ST.patch j ∧
          ST.black i = torusFirstTreesIncomingBlack (ST.white j) r then
          rgBerezinLiquidEdgeWeight w r * y r else 0 := by
    by_cases hp : ST.patch i = ST.patch j
    · have hi : ST.patch i ≠ none := hp ▸ hj
      unfold rgTorusPatchMatrix
      rw [ite_eq_right hi, ite_eq_left hp.symm]
      simpa only [hp, and_true, true_and] using
        torusFirstTrees_torusPatchKernel_incoming w y (ST.black i) (ST.white j)
    · simp only [hp, false_and, ite_false, Finset.sum_const_zero]
      exact rgTorusPatchMatrix_off_block ST _ i j hp
  simp only [h]
  refine (Finset.sum_le_sum (fun i _ => norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _r : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      by_cases he : ∃ i, ST.patch i = ST.patch j ∧
          ST.black i = torusFirstTreesIncomingBlack (ST.white j) r
      · obtain ⟨i, hi⟩ := he
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hi]
          exact rgBerezinEdgeCoefficient_norm_le_one w y hy T
            (torusFirstTreesIncomingBlack (ST.white j) r, r)
        · intro k _ hk
          rw [ite_eq_right (fun h => hk (ST.black_injective (h.2.trans hi.2.symm))), norm_zero]
        · simp
      · have hz (i : Fin n) : ¬ (ST.patch i = ST.patch j ∧
            ST.black i = torusFirstTreesIncomingBlack (ST.white j) r) := fun h => he ⟨i, h⟩
        simp [hz]
    _ = 3 := by simp

private theorem sampledUVGenerator_l1_le {n : ℕ} (i : Fin n) :
    (∑ j, ‖blackVector i j‖) ≤ 1 ∧ (∑ j, ‖whiteVector i j‖) ≤ 1 := by
  simp [blackVector, whiteVector, Pi.single_apply, apply_ite]

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUV_scaledChart_sum_le
    {C : FirstStepFamilyConstants} {r : ℕ}
    (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (q : ℝ) (hq : 0 ≤ q) (hqw : 3 * q ≤ Real.sqrt C.scale)
    (hqb : 3 * q ≤ 1 / Real.sqrt C.scale)
    {S : Finset (RGTorusEdgeOrbit T)} (p : Fin (r + 1) → TorusFirstTreesInput T S)
    (ch : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (coef : Fin (r + 1) → ℂ)
    (hdet : ∀ v, coef v ≠ 0 → ((ch v).patchMatrix w y).det ≠ 0) :
    let P := sourceFastSetup F z
    let k x v := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (hmsosSampledUVFastValue T y P) x v
    let L : GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ] _ := (q : ℂ) • LinearMap.id
    let X v := ExteriorAlgebra.map (LinearMap.id.prod L) (coef v • hmsosSampledUVAtom (p v))
    let cost v := ENNReal.ofReal (hmsosSampledUVFatActivity (ch v).selected
      1 M C.scale u 0 (coef v) ((ch v).patchMatrix w y).det)
    (∑ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      ENNReal.ofReal ‖(monomialBasis _).coord U
        (gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X)‖) ≤
      firstTreePatternTupleWeight (fun v => torusFirstTreesInputSupport (p v)) cost k id := by
  intro P k L X cost
  let Q v := torusFirstTreesInputPattern (p v)
  let Γ := rgPeriodLattice T.basis
  let out := torusFirstStepImageSiteEquiv T
  let B v := (ch v).selected
  let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (Q v) (B v)
    (ch v).black_range (ch v).white_range
  let K v := (ch v).patchMatrix w y
  let ix := (rgBerezinCoordinateIndex T).symm
  let n v := (ch v).n
  let e (x : FirstTreePatchLabel n) :=
    if x.2 then L (whiteVector (ix ((ST x.1.1).white x.1.2).val.1))
    else -L (blackVector (ix ((ST x.1.1).black x.1.2).val.1))
  let ext (x : FirstTreePatchLabel n) :=
    if x.2 = true ∨ (B x.1.1).IsWhiteInterior x.1.2 then Real.sqrt C.scale
    else 1 / Real.sqrt C.scale
  have he (v : Fin (r + 1)) (i : Fin (n v)) (b : Bool) :
      (∑ j, ‖e (⟨v, i⟩, b) j‖) ≤ q := by
    cases b
    · simp only [e, Bool.false_eq_true, ite_false, Pi.neg_apply, norm_neg, L,
        LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hq, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sampledUVGenerator_l1_le _).1 hq).trans_eq (mul_one _)
    · simp only [e, ite_true, L, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hq, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sampledUVGenerator_l1_le _).2 hq).trans_eq (mul_one _)
  have hleg (x : FirstTreePatchLabel n) :
      (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ *
        Real.exp (2 * 0 * torusFirstTreesQuotientEdgeCost Γ
          (torusFirstTreesSelectedSite Γ B x).1 (out j).1)) ≤ ext x := by
    rcases x with ⟨⟨v, i⟩, b⟩
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, torusFirstTreesTransformExternal]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      calc
        _ ≤ ∑ j, ∑ l : Fin (n v), ‖K v l i‖ * ‖e (⟨v,l⟩, false) j‖ := by
          exact Finset.sum_le_sum (fun j _ => by
            simpa only [Finset.sum_apply, Pi.smul_apply, norm_smul] using
              norm_sum_le Finset.univ (fun l : Fin (n v) => (K v l i) • e (⟨v,l⟩, false) j))
        _ = ∑ l : Fin (n v), ‖K v l i‖ * ∑ j, ‖e (⟨v,l⟩, false) j‖ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ ≤ (∑ l, ‖K v l i‖) * q := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (he v l false) (norm_nonneg _)
        _ ≤ 3 * q := mul_le_mul_of_nonneg_right (sampledUVPatchColumn_norm_sum_le
          (ST v) w y hy i) hq
        _ ≤ _ := by
          unfold ext
          split <;> assumption
    · simp only [ite_true, ext, true_or]
      exact (he v i true).trans (by linarith)
  obtain ⟨W, V, hgram, hwhite, hinterior, hexceptional⟩ :=
    hmsosSampledUVActualSelectedCovariance_gram M u hM hu F z hfast w hμ
      T (fun v => (ch v).a) (fun v => (ch v).b) Q B
      (fun v => (ch v).black_range) (fun v => (ch v).white_range) y hy₀ hy
  have hsupport v := torusFirstTrees_physicalPatchSupport T (ch v).a (ch v).b (Q v) (B v)
    (ch v).black_range (ch v).white_range
  let support v := rgTorusPatternSupport (Q v)
  let g := hmsosSampledUVFastValue T y P
  have hb := torusFirstTrees_selectedCumulant_sourceInput_le_of_budgets Γ B support
    (fun v => (hsupport v).1) (fun v => (hsupport v).2) (fun v => (Q v).2.2.2)
    K (hmsosSampledUVPatchCovariance ST y P) coef e hdet
    (fun x => W x.1) (fun x => V x.1) (torusFirstTreesStencilEdge Γ 0 g)
    (torusFirstTrees_stencilEdge_comm Γ 0 g) out ∅ (by simp) 0 le_rfl ext
    (fun x => by unfold ext; split <;> positivity) (fun x y _ _ => hgram x.1 y.1)
    (fun b v hb hv => by
      simpa only [mul_zero, K, ST, g, Γ, TorusFirstTreesInputChart.patchMatrix] using
        (hmsosSampledUVPhysicalPatch_le_stencil T
        (fun v => (ch v).a) (fun v => (ch v).b) Q B (fun v => (ch v).black_range)
        (fun v => (ch v).white_range) w y hy P 0 b v hb hv)) hleg
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at hb
  obtain ⟨phase, hp, hchart⟩ := hmsosSampledUVChartCumulant_eq_phase_smul y P p ch coef L
  dsimp only at hchart
  change gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X =
    (∏ v, phase v) • gaussianCovarianceJointCumulant (hmsosSampledUVPatchCovariance ST y P)
      (fun v => coef v • firstTreePatchFullInput e v) at hchart
  simp only [hchart, map_smul, norm_smul, norm_prod, Finset.prod_eq_one (fun v _ => hp v), one_mul]
  refine hb.trans ?_
  let slot (x : FirstTreePatchLabel n) :=
    if x.2 then Real.sqrt C.scale + Real.sqrt (1 + u ^ 2)
    else if (B x.1.1).IsWhiteInterior x.1.2 then Real.sqrt C.scale + 1
    else 1 / Real.sqrt C.scale + max 1 (3 * M / u)
  have hslot (x : FirstTreePatchLabel n) :
      ext x + (if x.2 then max 1 ‖W x.1‖ else max 1 ‖V x.1‖) ≤ slot x := by
    by_cases hx : x.2 = true
    · simp only [ext, slot, hx, ite_true, true_or]
      exact add_le_add_right (max_le
        ((Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg u]))
        (hwhite x.1)) _
    have hx' := Bool.eq_false_iff.mpr hx
    by_cases hi : (B x.1.1).IsWhiteInterior x.1.2
    · simp only [ext, slot, hx', Bool.false_eq_true, false_or, hi, ite_true, ite_false]
      exact add_le_add_right (max_le le_rfl (hinterior x.1 hi)) _
    · simp only [ext, slot, hx', Bool.false_eq_true, false_or, hi, ite_false]
      exact add_le_add_right (max_le_max_left _ (hexceptional x.1 hi)) _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun j _ => by positivity [ext])
      (fun j _ => hslot (firstTreeInputSlotLabel (firstTreePatchWord n) j)))) bot_le) bot_le).trans_eq ?_
  have hwhite1 : 1 ≤ Real.sqrt C.scale + Real.sqrt (1 + u ^ 2) := by
    have h : 1 ≤ Real.sqrt (1 + u ^ 2) :=
      (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg u])
    linarith [Real.sqrt_nonneg C.scale]
  have hb₀ : (1 : ℝ) ≤ Real.sqrt C.scale + 1 := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hb₁ : (1 : ℝ) ≤ (Real.sqrt C.scale)⁻¹ + max 1 (3 * M / u) :=
    (le_max_left _ _).trans (le_add_of_nonneg_left (by positivity))
  have hprod : (∏ j, slot (firstTreeInputSlotLabel (firstTreePatchWord n) j)) =
      ∏ v, firstNodeCompletedEnvelope (fun _ : Fin (n v) => Real.sqrt C.scale)
        (fun _ => Real.sqrt (1 + u ^ 2))
        (fun j => if (B v).IsWhiteInterior j then Real.sqrt C.scale else 1 / Real.sqrt C.scale)
        (fun j => if (B v).IsWhiteInterior j then 1 else max 1 (3 * M / u)) := by
    rw [firstTreeSlotProduct_labels]
    apply Finset.prod_congr rfl
    intro v _
    simp only [firstTreePatchWord, List.map_append, List.prod_append, List.map_ofFn,
      List.prod_ofFn, Function.comp_apply, slot, ite_true, Bool.false_eq_true, ite_false,
      firstNodeCompletedEnvelope, max_eq_right hwhite1]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    split <;> simp [hb₀, hb₁]
  rw [← mul_assoc, hprod, ← ENNReal.ofReal_mul (by positivity), ← Finset.prod_mul_distrib]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tree _
  simp only [Q, support, torusFirstTrees_inputPattern_support, k, g, id_eq]
  congr 1
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold firstNodeCompletedEnvelope; positivity)]
  apply Finset.prod_congr rfl
  intro v _
  simp [cost, hmsosSampledUVFatActivity, B, K, n]

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVScaledTuple_sum_le_of_chartBudgets
    {Ξ : Type} [TopologicalSpace Ξ] {C : FirstStepFamilyConstants}
    (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (G : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ G.betaRange) (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
    (cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ G.tori) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((chart P).patchMatrix w y).det ≠ 0)
    (q : ℝ) (hq : 0 ≤ q) (hqw : 3 * q ≤ Real.sqrt C.scale)
    (hqb : 3 * q ≤ 1 / Real.sqrt C.scale)
    (Q₀ : ℝ) (hQ₀ : 0 ≤ Q₀)
    (hfree : ∀ (e : RGTorusEdgeOrbit T) (a : ℂ),
      hmsosSampledUVOrdinaryActivity (rgTorusPatternSize (torusFirstTreesFreeSourcePattern e))
        1 M C.scale u 0 (rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)) ≤
        Q₀ * ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)‖)
    {S : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    (r : ℕ) (p : Fin (r + 1) → TorusFirstTreesInput T S) :
    let P := sourceFastSetup F z
    let k x v := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (hmsosSampledUVFastValue T y P) x v
    let thin Q := ENNReal.ofReal (hmsosSampledUVOrdinaryActivity
      (rgTorusPatternSize Q) 1 M C.scale u 0 (rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q))
    let fat Q := ENNReal.ofReal (hmsosSampledUVFatActivity (chart Q).selected
      1 M C.scale u 0 (rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q)
      ((chart Q).patchMatrix w y).det)
    let activity := torusFirstTreesCombinedActivity (F := S) w y A
      (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * (thin Q + fat Q))
      (ENNReal.ofReal Q₀)
    let L : GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ] _ := (q : ℂ) • LinearMap.id
    let X v := ExteriorAlgebra.map (LinearMap.id.prod L)
      ((torusFirstTreesInputBaseScalar G β ξ hT w y (p v) *
        torusFirstTreesInputSourceFactor A (p v)) • hmsosSampledUVAtom (p v))
    (∑ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      ENNReal.ofReal ‖(monomialBasis _).coord U
        (gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X)‖) /
      ((r + 1).factorial : ℝ≥0∞) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
        ((r + 1).factorial : ℝ≥0∞) := by
  intro P k thin fat activity L Y
  let choose (b : Bool) (a : TorusFirstTreesInput T S) : TorusFirstTreesInputChart
      (torusFirstTreesInputPattern a) :=
    match a with
    | .inl Q => if b then TorusFirstTreesInputChart.ordinary Q else chart Q
    | .inr e => TorusFirstTreesInputChart.ordinary (torusFirstTreesFreeSourcePattern e.val)
  let coef (b : Bool) (a : TorusFirstTreesInput T S) : ℂ :=
    match a with
    | .inl Q => (if b then rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q
                 else rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q) *
                rgTorusPatternSourceMultiplier Q A
    | .inr e => if b then rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (A e.val) - 1) else 0
  let cost (b : Bool) (a : TorusFirstTreesInput T S) :=
    ENNReal.ofReal (hmsosSampledUVFatActivity (choose b a).selected 1 M C.scale u 0
      (coef b a) ((choose b a).patchMatrix w y).det)
  let support := torusFirstTreesInputSupport (T := T) (F := S)
  let X (v : Fin (r + 1)) := ExteriorAlgebra.map (LinearMap.id.prod L)
    (hmsosSampledUVAtom (p v))
  let cov := hmsosSampledUVSiteCovariance T y P
  let B (a : TorusFirstTreesInput T S) :=
    torusFirstTreesInputBaseScalar G β ξ hT w y a * torusFirstTreesInputSourceFactor A a
  have hs (a : TorusFirstTreesInput T S) : coef true a + coef false a = B a := by
    cases a with
    | inl Q =>
      simp only [coef, B, ite_true, Bool.false_eq_true, ite_false, ← add_mul,
        torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor]
      congr 1
      unfold rgTorusLabelledCoefficient rgTorusLabelledThinCoefficient rgTorusLabelledFatCoefficient
      rw [cert.torus_fat_part_definition T hT Q, cert.torus_thin_part_definition T hT Q]
      simp [rgSplitFatCoefficient]
      ring
    | inr e => simp [coef, B, torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor]
  have hdet' (b : Bool) (a : TorusFirstTreesInput T S) :
      ((choose b a).patchMatrix w y).det ≠ 0 := by
    have ho (Q : RGTorusPattern T) : ((TorusFirstTreesInputChart.ordinary Q).patchMatrix w y).det ≠ 0 := by
      rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
    cases b <;> cases a with
    | inl Q => first | exact hdet Q | exact ho Q
    | inr e => exact ho (torusFirstTreesFreeSourcePattern e.val)
  have ho (Q : RGTorusPattern T) (a : ℂ) :
      hmsosSampledUVFatActivity (TorusFirstTreesInputChart.ordinary Q).selected
        1 M C.scale u 0 a ((TorusFirstTreesInputChart.ordinary Q).patchMatrix w y).det =
      hmsosSampledUVOrdinaryActivity (rgTorusPatternSize Q) 1 M C.scale u 0 a :=
    hmsosSampledUVOrdinaryActivity_eq_completedEnvelope Q w y 1 M C.scale u 0 zero_le_one a
  have hf {n t : ℕ} (S : SelectedPatchSupport n t) (a b det : ℂ) :
      hmsosSampledUVFatActivity S 1 M C.scale u 0 (a * b) det =
        ‖b‖ * hmsosSampledUVFatActivity S 1 M C.scale u 0 a det := by
    unfold hmsosSampledUVFatActivity
    rw [mul_comm a b, mul_div_assoc, norm_mul]
    ring
  have hlocal (a : TorusFirstTreesInput T S) : cost true a + cost false a ≤ activity a := by
    cases a with
    | inl Q =>
      let ch := TorusFirstTreesInputChart.ordinary Q
      let α := rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q
      let β' := rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q
      let a := rgTorusPatternSourceMultiplier Q A
      change ENNReal.ofReal (hmsosSampledUVFatActivity ch.selected 1 M C.scale u 0
          (α * a) (ch.patchMatrix w y).det) +
        ENNReal.ofReal (hmsosSampledUVFatActivity (chart Q).selected 1 M C.scale u 0
          (β' * a) ((chart Q).patchMatrix w y).det) ≤ ENNReal.ofReal ‖a‖ * (thin Q + fat Q)
      rw [hf, hf, show hmsosSampledUVFatActivity ch.selected 1 M C.scale u 0
        α (ch.patchMatrix w y).det = _ from ho Q α,
        ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ← mul_add]
    | inr e =>
      let Q := torusFirstTreesFreeSourcePattern e.val
      let ch := TorusFirstTreesInputChart.ordinary Q
      let a := rgBerezinEdgeCoefficient T w y e.val * (Complex.exp (A e.val) - 1)
      change ENNReal.ofReal (hmsosSampledUVFatActivity ch.selected 1 M C.scale u 0
          a (ch.patchMatrix w y).det) +
        ENNReal.ofReal (hmsosSampledUVFatActivity ch.selected 1 M C.scale u 0
          0 (ch.patchMatrix w y).det) ≤ ENNReal.ofReal Q₀ * ENNReal.ofReal ‖a‖
      rw [show hmsosSampledUVFatActivity ch.selected 1 M C.scale u 0
        a (ch.patchMatrix w y).det = _ from ho Q a]
      have hzero : hmsosSampledUVFatActivity ch.selected 1 M C.scale u 0
          0 (ch.patchMatrix w y).det = 0 := by
        simp [hmsosSampledUVFatActivity]
      rw [hzero, ENNReal.ofReal_zero, add_zero, ← ENNReal.ofReal_mul hQ₀]
      exact ENNReal.ofReal_le_ofReal (hfree e.val (A e.val))
  let picked (U : Finset (Fin (r + 1))) v : Bool := decide (v ∈ U)
  let place (U : Finset (Fin (r + 1))) v := cost (picked U v) (p v)
  have hnorm (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :=
    torusFirstTrees_cumulantCoord_norm_le_split cov X (coef true ∘ p) (coef false ∘ p) U
  have hcoef (U : Finset (Fin (r + 1))) (v : Fin (r + 1)) :
      U.piecewise (coef true ∘ p) (coef false ∘ p) v = coef (picked U v) (p v) := by
    by_cases h : v ∈ U <;> simp [picked, Finset.piecewise, h]
  simp only [Function.comp_apply, hs, hcoef] at hnorm
  have hnorm' (U : Finset (Fin (2 * torusFirstStepSiteCount T))) := ENNReal.ofReal_le_ofReal (hnorm U)
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at hnorm'
  have hsum :
      (∑ U, firstTreePatternTupleWeight (fun v => support (p v)) (place U) k id) ≤
        firstTreePatternTupleWeight support activity k p := by
    unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro tree _
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ bot_le
    calc
      (∑ U, ∏ v, place U (id v)) =
          ∑ U : Finset (Fin (r + 1)), (∏ v ∈ U, cost true (p v)) *
            ∏ v ∈ Uᶜ, cost false (p v) := by
        apply Finset.sum_congr rfl
        intro U _
        have hp : (fun v => place U (id v)) =
            U.piecewise (cost true ∘ p) (cost false ∘ p) := by
          funext v
          by_cases h : v ∈ U <;> simp [place, picked, Finset.piecewise, h]
        rw [hp, Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
        rfl
      _ = ∏ v, (cost true (p v) + cost false (p v)) := (Fintype.prod_add _ _).symm
      _ ≤ _ := Finset.prod_le_prod (fun v _ => hlocal (p v))
  apply ENNReal.div_le_div_right
  have hbound :
      (∑ U, ENNReal.ofReal ‖(monomialBasis _).coord U
        (gaussianCovarianceJointCumulant cov Y)‖) ≤
        ∑ U : Finset (Fin (2 * torusFirstStepSiteCount T)), ∑ V : Finset (Fin (r + 1)),
          ENNReal.ofReal ‖(monomialBasis _).coord U
            (gaussianCovarianceJointCumulant cov (fun j => coef (picked V j) (p j) • X j))‖ :=
    Finset.sum_le_sum (fun U _ => by simpa only [B, X, cov, Y, map_smul] using hnorm' U)
  refine hbound.trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun U _ => ?_)).trans hsum
  simpa only [map_smul, X, cov, place, support, k, P, L] using
    sampledUV_scaledChart_sum_le w F z hμ M u hM hu hfast T y hy₀ hy q hq hqw hqb p
      (fun v => choose (picked U v) (p v)) (fun v => coef (picked U v) (p v))
      (fun v _ => hdet' (picked U v) (p v))

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVScaledTuple_le_of_chartBudgets
    {Ξ : Type} [TopologicalSpace Ξ] {C : FirstStepFamilyConstants}
    (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (G : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ G.betaRange) (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
    (cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ G.tori) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((chart P).patchMatrix w y).det ≠ 0)
    (q : ℝ) (hq : 0 ≤ q) (hqw : 3 * q ≤ Real.sqrt C.scale)
    (hqb : 3 * q ≤ 1 / Real.sqrt C.scale)
    (Q₀ : ℝ) (hQ₀ : 0 ≤ Q₀)
    (hfree : ∀ (e : RGTorusEdgeOrbit T) (a : ℂ),
      hmsosSampledUVOrdinaryActivity (rgTorusPatternSize (torusFirstTreesFreeSourcePattern e))
        1 M C.scale u 0 (rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)) ≤
        Q₀ * ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)‖)
    {S : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    (r : ℕ) (p : Fin (r + 1) → TorusFirstTreesInput T S)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    let P := sourceFastSetup F z
    let k x v := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (hmsosSampledUVFastValue T y P) x v
    let thin Q := ENNReal.ofReal (hmsosSampledUVOrdinaryActivity
      (rgTorusPatternSize Q) 1 M C.scale u 0 (rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q))
    let fat Q := ENNReal.ofReal (hmsosSampledUVFatActivity (chart Q).selected
      1 M C.scale u 0 (rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q)
      ((chart Q).patchMatrix w y).det)
    let activity := torusFirstTreesCombinedActivity (F := S) w y A
      (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * (thin Q + fat Q))
      (ENNReal.ofReal Q₀)
    let L : GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ] _ := (q : ℂ) • LinearMap.id
    let X v := ExteriorAlgebra.map (LinearMap.id.prod L)
      ((torusFirstTreesInputBaseScalar G β ξ hT w y (p v) *
        torusFirstTreesInputSourceFactor A (p v)) • hmsosSampledUVAtom (p v))
    ENNReal.ofReal (‖(monomialBasis _).coord U
      (gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X)‖ /
      ((r + 1).factorial : ℝ)) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
        ((r + 1).factorial : ℝ≥0∞) := by
  intro P k thin fat activity L X
  have h := sampledUVScaledTuple_sum_le_of_chartBudgets w F z hμ M u hM hu hfast
    G β hβ ξ hξ cert T hT y hy₀ hy chart hdet q hq hqw hqb Q₀ hQ₀ hfree A r p
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos (r + 1)),
    ENNReal.ofReal_natCast]
  have hsingle :
      ENNReal.ofReal ‖(monomialBasis _).coord U
        (gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X)‖ ≤
      ∑ V : Finset (Fin (2 * torusFirstStepSiteCount T)), ENNReal.ofReal
        ‖(monomialBasis _).coord V
          (gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X)‖ :=
    Finset.single_le_sum (f := fun V => ENNReal.ofReal ‖(monomialBasis _).coord V
      (gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P) X)‖)
      (fun _ _ => bot_le) (Finset.mem_univ U)
  exact (ENNReal.div_le_div_right hsingle _).trans h

private theorem sampledUVWindowSeries_le_of_rooted
    {P X : Type*} [Fintype P] [Fintype X] (support : P → Finset X)
    (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hne : ∀ p, (support p).Nonempty) (η : ℝ) (hη : 0 ≤ η)
    (hroot : ∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) k x ≤ 1) :
    (∑' i : FirstTreeInputTupleIndex P,
      firstTreePatternTupleWeight support activity k i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞)) ≤ (Fintype.card X : ℝ≥0∞) := by
  let activity' (p : P) := ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p
  have ha (p : P) : activity p ≤ activity' p := by
    apply le_mul_of_one_le_left' (a := activity p)
    exact_mod_cast ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity : 0 ≤ η * (support p).card))
  have hwindow := firstTreeWindowPatternSeries_le_card_mul support activity' k
    Finset.univ (fun p => ⟨hne p, Finset.subset_univ _⟩) 1 hroot
  simp only [Finset.card_univ, mul_one] at hwindow
  refine le_trans ?_ hwindow
  rw [ENNReal.tsum_sigma']
  unfold firstTreeWindowPatternSeries
  apply ENNReal.tsum_le_tsum
  intro r
  simp only [tsum_fintype, firstTreePatternTupleWeight, div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul'
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum
    intro tree _
    unfold firstTreePatternUnrootedTerm
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod fun j _ => ha (p j)) bot_le
  · apply ENNReal.inv_le_inv.mpr
    exact_mod_cast Nat.factorial_le (Nat.le_succ r)

private theorem sampledUVInputSupport_nonempty {T : RGTorusShape}
    {S : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T S) :
    (torusFirstTreesInputSupport p).Nonempty := by
  cases p with
  | inl Q =>
    obtain ⟨e, he⟩ := Q.property.1
    exact ⟨e.1.1, Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩⟩
  | inr e => exact ⟨e.val.1.1, by simp [torusFirstTreesInputSupport, rgTorusEdgeOrbitSupport]⟩

private theorem sampledUV_projectedSupport {T : RGTorusShape}
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    ∀ e ∉ E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge),
      torusFirstStepProjectSources T E A e = 0 := by
  intro e he
  unfold torusFirstStepProjectSources
  apply Finset.sum_eq_zero
  intro x _
  have hx : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge x.val) ≠ e :=
    fun h => he (Finset.mem_image.mpr ⟨x.val, x.property, h⟩)
  simp [hx]

set_option backward.isDefEq.respectTransparency false in
/-- The finite sampled ultraviolet logarithm, before slow compensation,
is absolutely summable in all exterior degrees. The same compact chart
constants and temperature and size cutoffs work at zero and at every
projected amplitude in the indicated polydisc. The proof uses the rooted
analytic activity reserve on both thin and fat coefficients. It does not
require a lower bound on any eigenvalue of the twisted full symbol.

Statement (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The compact region and fast-symbol bound precede
the upper cutoff cap. The proof scales the site exterior generators by
a positive factor depending only on the common scale. This factor is
undone before the readout to the sampled slow modes. The lower cutoff precedes the source radius and
temperature threshold. For each active temperature the torus cutoff
is chosen before the member, source set, torus and twist. The covariance
and signed coefficients are those of the actual moving fast convolution. -/
theorem hmsosCanonicalSampledUVSummable_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (M : ℝ) (hM : 0 < M) :
    ∃ dmax : ℝ, 0 < dmax ∧
      ∀ (C : FirstStepFamilyConstants) (dmin : ℝ), 0 < dmin →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ᶠ β : ℝ in Filter.atTop, let G := F.slice β
        ∀ hβ : β ∈ G.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
          (_cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
          (w : LiquidHoneycombWeights), w ∈ W.weights →
          dmin ≤ C.scale → C.scale ≤ dmax →
        ∀ (T : RGTorusShape) (hT : T ∈ G.tori), N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ i, ‖y i‖ = 1) →
        ∀ {ι : Type*} (L : FirstStepFamilyData ι C) (m : ι)
          (fast : DressedDispersionSourceFastFamily)
          (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
          (∀ x, L.covariance.kernel m x = dressedSourceFastSpatialMatrixElement fast z x) →
          (sourceFastSetup fast z).mu = kasteleynSymbol w →
          (∀ k ∈ physicalMomentumFundamentalSquare,
            ‖movingFastCovarianceSymbol (sourceFastSetup fast z) k‖ ≤ M) →
          (∀ i, physicalDispersionCutoff (sourceFastSetup fast z) (hmsosStoppedMomentum T y i) ≤ 1) →
        ∀ (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ ρ / (E.card + 1) →
          Summable (fun r => ‖hmsosSampledSourceUVOrder G β ξ T hT w y
            (sourceFastSetup fast z) (torusFirstStepProjectSources T E A) r‖) := by
  obtain ⟨dmax, u, hdmax, hu, hchart⟩ :=
    hmsosSampledUVChartRoots_of_externalInputs F hparity hexistence W 1 M zero_le_one
  refine ⟨dmax, hdmax, ?_⟩
  intro C dmin hdmin
  let q := min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) / 3
  have hd : 0 < Real.sqrt C.scale := Real.sqrt_pos.2 C.scale_pos
  have hq : 0 < q := div_pos (lt_min hd (one_div_pos.mpr hd)) (by norm_num)
  have hqw : 3 * q ≤ Real.sqrt C.scale := by
    calc
      3 * q = min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) := by dsimp only [q]; ring
      _ ≤ _ := min_le_left _ _
  have hqb : 3 * q ≤ 1 / Real.sqrt C.scale := by
    calc
      3 * q = min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) := by dsimp only [q]; ring
      _ ≤ _ := min_le_right _ _
  obtain ⟨smax, η, hsmax, hη, _, _, hchart⟩ := hchart C
  obtain ⟨H, ρ, hH, hρ, hchart⟩ := hchart dmin hdmin
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hchart] with β hchart
  intro G hβ
  obtain ⟨N₀, hchart⟩ := hchart hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ cert w hw hdlo hdhi T hT hN y hy₀ hy ι L m fast z hcov hμ hfast hχ E A hA
  obtain ⟨chart, hdet, hfree, hchart⟩ := hchart ξ hξ cert w hw 1 0 hdlo hdhi
    zero_le_one le_rfl le_rfl hsmax.le T hT hN y hy₀ hy L m fast z hcov
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let a := torusFirstStepProjectSources T E A
  have ha (e) : ‖a e‖ ≤ ρ := hmsosSampledUVProjectSources_norm_le T E ρ hρ.le A hA e
  obtain ⟨_, hroot⟩ := hchart S a ha
  let P := sourceFastSetup fast z
  let n := torusFirstStepSiteCount T
  let Lq : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := (q : ℂ) • LinearMap.id
  let Lqi : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := ((q : ℂ)⁻¹) • LinearMap.id
  let φ := ExteriorAlgebra.map Lq
  let ψ := ExteriorAlgebra.map Lqi
  let X (p : TorusFirstTreesInput T S) := ExteriorAlgebra.map (LinearMap.id.prod Lq)
    ((torusFirstTreesInputBaseScalar G β ξ hT w y p *
      torusFirstTreesInputSourceFactor a p) • hmsosSampledUVAtom p)
  let cov := hmsosSampledUVSiteCovariance T y P
  let b (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :=
    (((i.1 + 1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant cov (X ∘ i.2)
  let uvr := hmsosSampledUVSiteOrder G β ξ T hT w y P a
  have horder (r : ℕ) : φ (uvr (r + 1)) = ∑ p : Fin (r + 1) → TorusFirstTreesInput T S, b ⟨r,p⟩ := by
    let U := torusFirstStepRGInsertion G β ξ T hT w y a
    let I := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id)
    let X₀ (p : TorusFirstTreesInput T S) := I
      ((torusFirstTreesInputBaseScalar G β ξ hT w y p *
        torusFirstTreesInputSourceFactor a p) • hmsosSampledUVAtom p)
    have hI : I U = ∑ p, X₀ p := by
      rw [show U = _ from sampledUVInsertion_eq_sum G β ξ T hT w y S a
        (sampledUV_projectedSupport E A), map_sum]
    change φ (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional cov) (I U)) (r + 1)) = _
    rw [hI, ← firstSourceGaussianTupleCumulant_log_coefficient, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul]
    change (((r + 1).factorial : ℂ)⁻¹) •
      ExteriorAlgebra.map Lq (gaussianCovarianceJointCumulant cov (X₀ ∘ p)) = _
    rw [← torusFirstStep_fastCumulant_naturality_of_external cov Lq (X₀ ∘ p)]
    have hmaps : (fun v => ExteriorAlgebra.map (LinearMap.id.prodMap Lq) ((X₀ ∘ p) v)) =
        X ∘ p := by
      funext v
      let a₀ := (torusFirstTreesInputBaseScalar G β ξ hT w y (p v) *
        torusFirstTreesInputSourceFactor a (p v)) • hmsosSampledUVAtom (p v)
      change ExteriorAlgebra.map (LinearMap.id.prodMap Lq)
        (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) a₀) =
          ExteriorAlgebra.map (LinearMap.id.prod Lq) a₀
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      rfl
    rw [hmaps]
  have hsum (U : Finset (Fin (2 * n))) :
      Summable (fun i => ‖(monomialBasis n).coord U (b i)‖) := by
    let thin Q := ENNReal.ofReal (hmsosSampledUVOrdinaryActivity
      (rgTorusPatternSize Q) 1 M C.scale u 0 (rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q))
    let fat Q := ENNReal.ofReal (hmsosSampledUVFatActivity (chart Q).selected
      1 M C.scale u 0 (rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q) ((chart Q).patchMatrix w y).det)
    let activity := torusFirstTreesCombinedActivity (F := S) w y a
      (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q a‖ * (thin Q + fat Q))
      (ENNReal.ofReal (H ^ 2))
    let k x v := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (hmsosSampledUVFastValue T y P) x v
    have hwind := sampledUVWindowSeries_le_of_rooted torusFirstTreesInputSupport activity k
      sampledUVInputSupport_nonempty η hη.le (by simpa only [mul_zero] using hroot)
    have hb (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :
        ‖(monomialBasis n).coord U (b i)‖ₑ ≤
          firstTreePatternTupleWeight torusFirstTreesInputSupport activity k i.2 /
            ((i.1 + 1).factorial : ℝ≥0∞) := by
      have h := sampledUVScaledTuple_le_of_chartBudgets w fast z hμ M u hM hu hfast
        G β hβ ξ hξ cert T hT y hy₀ hy chart hdet q hq.le hqw hqb (H ^ 2) (sq_nonneg H)
        hfree a i.1 i.2 U
      simpa only [b, map_smul, norm_smul, norm_inv, Complex.norm_natCast, mul_comm,
        div_eq_mul_inv, ← ofReal_norm, Function.comp_def, X, cov, Lq, n, P] using h
    exact tsum_enorm_ne_top_iff_summable_norm.mp (ne_top_of_le_ne_top (by simp)
      ((ENNReal.tsum_le_tsum hb).trans hwind))
  have hcoord (U : Finset (Fin (2 * n))) :
      Summable (fun r => ‖(monomialBasis n).coord U (φ (uvr r))‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [horder, map_sum] using firstSource_finite_order_norm_summable _ (hsum U)
  have hsp := firstSourceExternal_norm_summable_of_coordinates _ hcoord
  have hψ (v : Algebra n) : ψ (φ v) = v := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have h : Lqi.comp Lq = LinearMap.id := by
      ext x i
      simp only [Lq, Lqi, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hq.ne'), one_smul]
    rw [h, ExteriorAlgebra.map_id, AlgHom.id_apply]
  let f := (ExteriorAlgebra.map (hmsosSampledUVSiteReadout T y P)).toLinearMap.toContinuousLinearMap
  let j := ψ.toLinearMap.toContinuousLinearMap
  refine (hsp.mul_left (‖f‖ * ‖j‖)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  rw [hmsosSampledSourceUVOrder_eq_siteReadout G β ξ T hT w y P hχ]
  change ‖f (uvr r)‖ ≤ _
  calc
    _ ≤ ‖f‖ * ‖uvr r‖ := f.le_opNorm _
    _ ≤ _ := by
      nth_rw 1 [← hψ (uvr r)]
      change ‖f‖ * ‖j (φ (uvr r))‖ ≤ _
      exact (mul_le_mul_of_nonneg_left (j.le_opNorm (φ (uvr r))) (norm_nonneg f)).trans_eq
        (mul_assoc ..).symm

end TiltedIsing.Impl.Transfer

end
