-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHaarPin
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedHaarPin
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import TiltedIsing.Impl.Reference.LabelledRestoredHaar
import TiltedIsing.Impl.Reference.PlaneVectorFubini
import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import TiltedIsing.Impl.Reference.LabelledPeriodSigns
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import Mathlib.Tactic

/-! # Signed Haar pinning with retained fermion and source slots -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem retainedHistory_pinned_eq_lineCoordinates
    {r q n : ℕ} {f m : Fin (r+1) → ℕ}
    (T : ℝ) [Fact (0 < T)] (root : Fin (r+1))
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : (∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (hImage : ∀ y (k : Fin (r+1) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i)) = F y)
    (y : ∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i,hi⟩ else 0)
    (∫ z, F (fun i l => y i l + Z z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))) =
      ∫ x, F (nativePositionHistoryPlacement A pick H root y x)
        ∂Measure.pi (fun _ : Fin H.1.val.toList.length =>
          (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) := by
  classical
  intro I Z
  let S := H.1.val
  let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  let hJ := (wickSpanningTrees_isTree H.1.property).connected
  let p := renormalizedAnchorParent J hJ root
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
  let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
  let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
  let fwd (i : I) : Bool := decide ((b i).1 = i.val)
  let rank (i : Fin (r+1)) := J.dist i root
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  let shift (z : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (m i)) :=
    y i l + z i
  have hShift : Measurable shift :=
    Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      measurable_const.add (measurable_pi_apply i)
  have hInv (z : Fin (r+1) → ℝ × ℝ) (k : Fin (r+1) → ℤ × ℤ) :
      (F ∘ shift) (fun i => z i + referenceUV_imageDisplacement T (k i)) = (F ∘ shift) z := by
    simpa only [Function.comp_apply, shift, add_assoc] using hImage (shift z) k
  have hCentral := integral_projectedTest_central T root rank hr p
    (renormalizedAnchorParent_decreases J hJ root) off fwd (F ∘ shift) (hF.comp hShift) hInv
  dsimp only at hCentral
  refine hCentral.trans ?_
  exact integral_central_reindex_neg k T _

private theorem retainedHistoryDensity_mul_endpointFactors {V : Type*} [Fintype V] [LinearOrder V]
    {q n : ℕ} (A : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (a b : Fin q → ℂ) (hC : ∀ i l, C' i l = a i * C i l * b l) :
    nativePositionHistoryDensity A C' S H =
      ((∏ i, a i) * ∏ i, b i) * nativePositionHistoryDensity A C S H := by
  let E := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let σ := (∏ i, a i) * ∏ i, b i
  have he : contractionCovarianceProduct C' H *
        (∫ t in E, (wickResidualMatrix S A.blackVertex A.whiteVertex C' t H).det) =
      σ * (contractionCovarianceProduct C H *
        ∫ t in E, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det) := by
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    exact referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex C C' a b hC t
  unfold nativePositionHistoryDensity
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), he]
  ring

/-- Restored input words and their placed output row give the same signed
test of one history, with the common Haar area. The output may retain
both fields and marks. Its test is periodic in each source slot and
carries the image sign of each retained field slot. -/
theorem packet8_finiteWindowRetainedHistory_restoredPair_eq_placed
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (τ : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (hτ : Measurable τ) (B : ℝ)
    (hB : ∀ x, ‖τ x‖ ≤ B) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let Γ := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let cov (y : Y) := Γ.covariance χ ψ
      (fun i => y (b i).1 (.inl (b i).2)) (fun i => y (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let out (l : Fin n) := pick (.inr (.inr l))
    let x (y : Y) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => y (out l).1 (.inl (out l).2))
        (fun l => y (keep l).1 (.inr (keep l).2))
    (∀ y (k : (Fin n ⊕ Fin m) → ℤ × ℤ),
      τ (fun l => y l + referenceUV_imageDisplacement T (k l)) = referenceUV_liftSign k * τ y) →
    (∀ y (z : ℝ × ℝ), τ (fun l => y l + z) = τ y) →
    (∫ᵛ y, τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (U i))]) =
      (T : ℂ)^2 * ∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionPlacedHistoryRow Γ A pick H root χ ψ dirs keep anchor U 1] := by
  classical
  intro T Y b e Γ cov out x hImage hTrans
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let z := zAt w g j
  let p (y : Y) := ((fun i => y (b i).1 (Sum.inl (b i).2)),
    (fun i => y (e i).1 (Sum.inl (e i).2)))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let δ (i : Fin q) := dirs (e i).1 (e i).2
  obtain ⟨hCov, K, hK, hMem⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L z j χ ψ d δ
  have hp : Continuous p :=
    (continuous_pi fun i => (continuous_apply (Sum.inl (b i).2)).comp
      (continuous_apply (b i).1)).prodMk
      (continuous_pi fun i => (continuous_apply (Sum.inl (e i).2)).comp
        (continuous_apply (e i).1))
  have hx : Measurable x := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (out l).1)
    | inr l => exact (measurable_pi_apply _).comp (measurable_pi_apply (keep l).1)
  let F (y : Y) := τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hb (y : Y) : ‖nativePositionHistoryDensity A (cov y) H.1.val H.2.val‖ ≤ B' :=
    hB' _ (hMem (p y))
  have hF : Measurable F := (hτ.comp hx).mul (hd.comp (hCov.comp hp)).measurable
  have hBound (y : Y) : ‖F y‖ ≤ max 0 B * max 0 B' := by
    simp only [F, norm_mul]
    exact mul_le_mul ((hB _).trans (le_max_right _ _)) ((hb y).trans (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)
  have hImages : ∀ y (k : ∀ i, Fin (f i) ⊕ Fin (src i) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))) * F y := by
    intro y k
    let y' (i) (l) := y i l + referenceUV_imageDisplacement T (k i l)
    let a (i : Fin q) := referenceDensityTorusImageSign (k (b i).1 (.inl (b i).2))
    let a' (i : Fin q) := referenceDensityTorusImageSign (k (e i).1 (.inl (e i).2))
    let k' (l : Fin n ⊕ Fin m) := Sum.elim (fun l => k (out l).1 (.inl (out l).2))
      (fun l => k (keep l).1 (.inr (keep l).2)) l
    have hout : x y' = fun l => x y l + referenceUV_imageDisplacement T (k' l) := by
      funext l
      cases l <;> rfl
    have hC (i l) : cov y' i l = a i * cov y i l * a' l := by
      change torusCovarianceAtRatio w.D z j w.L χ ψ (p y').1 (p y').2 d δ i l =
        a i * torusCovarianceAtRatio w.D z j w.L χ ψ (p y).1 (p y).2 d δ i l * a' l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y', T, a, a']
      have hT' : 0 < packet7InitialRadius w.D / 2 * w.L := hT
      simp only [nativeOrdinaryOccurrenceJet_add_image _ _ _ hT',
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hProd : (∏ i, a i) * ((∏ i, a' i) * referenceUV_liftSign k') =
        ∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l)) := by
      let v (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 (.inl p.2))
      have h := (pick.prod_comp v).trans (Fintype.prod_sigma' fun i l => v ⟨i,l⟩)
      simpa only [a, a', b, e, v, k', out, referenceUV_liftSign, Fintype.prod_sum_type,
        Sum.elim_inl] using h
    change F y' = _
    unfold F
    rw [hout, hImage, ← hProd,
      retainedHistoryDensity_mul_endpointFactors A H.1.val H.2.val _ _ a a' hC]
    ring
  have hTranslated (y : Y) (t : ℝ × ℝ) : F (fun i l => y i l + t) = F y := by
    let y' (i) (l) := y i l + t
    have hout : x y' = fun l => x y l + t := by
      funext l
      cases l <;> rfl
    have hC : cov y' = cov y := by
      ext i l : 1
      change torusCovarianceAtRatio w.D z j w.L χ ψ (p y').1 (p y').2 d δ i l =
        torusCovarianceAtRatio w.D z j w.L χ ψ (p y).1 (p y).2 d δ i l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y',
        nativeOrdinaryOccurrenceJet_contract_units_atRatio w.D z w.pos j, add_sub_add_right_eq_sub]
    change F y' = F y
    unfold F
    rw [hout, hTrans, hC]
  have hVertexImages (y : Y) (k : Fin (r+1) → ℤ × ℤ) :
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i)) = F y := by
    rw [hImages y (fun i _ => k i)]
    rw [Finset.prod_eq_one (fun i _ => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      obtain ⟨l, hl⟩ := hf i
      rw [hl, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]), one_mul]
  have hWrap (v : (Fin n ⊕ Fin m) → ℝ × ℝ) :
      Γ.phase anchor v * τ (Γ.reanchor anchor v) = τ v := by
    let k := referenceUV_wrapImages T anchor v
    let y (l : Fin n ⊕ Fin m) := v l + -v anchor
    change referenceUV_liftSign k * τ (referenceUV_wrapReanchor T anchor v) = τ v
    have he : referenceUV_wrapReanchor T anchor v =
        fun l => y l + referenceUV_imageDisplacement T (k l) := by
      funext l
      simpa only [y, sub_eq_add_neg, k, referenceUV_wrapImages] using referenceUV_wrapReanchor_apply_eq_add_image T anchor v l
    rw [he, hImage, ← mul_assoc, ← pow_two]
    have hSign : (referenceUV_liftSign k)^2 = 1 := by
      simp only [referenceUV_liftSign, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
    rw [hSign, one_mul, show τ y = τ v from hTrans v (-v anchor)]
  let μ := referenceUV_coefficientProduct U
  let ν := Γ.translations H.1.val.toList.length
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let P := nativePositionHistoryPlacement (src := src) A pick H root
  let G (p : Y × (Fin H.1.val.toList.length → ℝ × ℝ)) := F (P p.1 p.2)
  have hG : Measurable G := hF.comp (nativePositionHistoryPlacement_measurable A pick H root)
  have hGI : Integrable G (μ.variation.prod ν) :=
    Integrable.of_bound hG.aestronglyMeasurable _ (Filter.Eventually.of_forall fun p => hBound _)
  have hM : Measurable (fun y => ∫ x, G (y,x) ∂ν) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have hMI : μ.Integrable (fun y => ∫ x, G (y,x) ∂ν) := hGI.integral_prod_left
  let a := ComplexMeasure.rnDeriv μ μ.variation
  have hA : Measurable a := measurable_complexRnDeriv μ
  have hD : Integrable (fun p => G p * a p.1) (μ.variation.prod ν) :=
    hGI.mul_bdd (hA.comp measurable_fst).aestronglyMeasurable (ae_norm_rnDeriv_prod_le_one μ ν)
  have hPlaced := packet8_finiteWindowPlacedHistory_integral w g j A pick H root χ ψ dirs
    keep anchor U 1 τ hτ B hB
  have hPlaced' : (∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativePositionPlacedHistoryRow Γ A pick H root χ ψ dirs keep anchor U 1]) =
      ∫ p, G p * a p.1 ∂(μ.variation.prod ν) := by
    dsimp only at hPlaced
    refine hPlaced.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
    change τ (Γ.reanchor anchor (x (P p.1 p.2))) *
      ((Γ.phase anchor (x (P p.1 p.2)) * (1 * nativePositionHistoryDensity A (cov (P p.1 p.2))
        H.1.val H.2.val)) * a p.1) = _
    rw [one_mul, ← mul_assoc, ← mul_assoc, mul_comm (τ _), hWrap]
  have hFromLines (y : Y) := retainedHistory_pinned_eq_lineCoordinates
    T root A pick H F hF hVertexImages y
  have hPin := packet8_markedRestoredHistory_pair_eq_pinned hf T hT root U F hF _ hBound hImages hTranslated
  dsimp only at hPin hFromLines
  refine hPin.trans ?_
  have hLineInt : (∫ᵛ y, (∫ x, (T : ℂ)^2 * G (y,x) ∂ν) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      (T : ℂ)^2 * ∫ p, G p * a p.1 ∂(μ.variation.prod ν) := by
    simp_rw [integral_const_mul]
    rw [vectorIntegral_const_mul μ _ _ hM hMI, vectorIntegral_eq_integral_rnDeriv μ _ hM hMI,
      integral_prod _ hD]
    simp only [integral_mul_const, a, Y]
  rw [hPlaced']
  refine (VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans hLineInt
  rw [integral_const_mul, integral_const_mul]
  exact congrArg ((T : ℂ)^2 * ·) (hFromLines y)

/-- For a transfer-conserving exterior coordinate, the actual
marked retained history gives its pinned signed row. The outgoing
field labels and ordered source slots are tested in the same units
as the restored incoming words. -/
theorem packet8_finiteWindowRetainedHistory_transferCoord_eq_placed
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (β : Fin n → Bool × Bool) (ds : Fin n → List (ℝ × ℝ)) (k : Fin m → ℤ × ℤ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let Γ := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let cov (y : Y) := Γ.covariance χ ψ
      (fun i => y (b i).1 (.inl (b i).2)) (fun i => y (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let out (l : Fin n) := pick (.inr (.inr l))
    let x (y : Y) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => y (out l).1 (.inl (out l).2))
        (fun l => y (keep l).1 (.inr (keep l).2))
    let τ (v : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β ds (v ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (v (.inr l)) (k l))⁻¹
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (k l)) →
    (∫ᵛ y, τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (U i))]) =
      (T : ℂ)^2 * ∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionPlacedHistoryRow Γ A pick H root χ ψ dirs keep anchor U 1] := by
  intro c T Y b e Γ a cov out x τ h
  obtain ⟨hRead, B, hB⟩ :=
    nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a ((basis _).coord u) β ds
  have hs (l : Fin m) : Measurable (fun v : (Fin n ⊕ Fin m) → ℝ × ℝ =>
      (finiteWindowTransferCharacter T (v (.inr l)) (k l))⁻¹) := by
    simp_rw [finiteWindowTransferCharacter_inv_eq_fourier]
    unfold dot
    fun_prop
  have hτ : Measurable τ := (hRead.comp (Measurable.of_eval fun l =>
    measurable_pi_apply (Sum.inl l))).mul (Finset.measurable_prod _ fun l _ => hs l)
  have hBound (v : (Fin n ⊕ Fin m) → ℝ × ℝ) : ‖τ v‖ ≤ B := by
    simp only [τ, norm_mul, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
      Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, mul_one]
    exact hB (v ∘ Sum.inl)
  exact packet8_finiteWindowRetainedHistory_restoredPair_eq_placed hf w g j A pick H root
    χ ψ dirs keep anchor U τ hτ B hBound
    (fun y k' => FiniteWindow.transferTest_image c w.L T Fact.out a u β ds k y k')
    (fun y z => finiteWindowTransferTest_translate c w.L T a u β ds k y z (h z))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
