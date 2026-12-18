-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSubset
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import all TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedHaarPin
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
import all TiltedIsing.Impl.Reference.NativeSuccessorMixedPair
import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
public import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories

/-! # Signed auxiliary-period Wick rows at the physical window's ratio -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem auxiliaryRetainedSubset_eq_wickDensities_atRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r t : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i)))
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters D).shellCovariance c L j z
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let V (i : Fin (r+1)) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let pos (z : JetKernelOneStepInputSlots f) := y z.1 (.inl z.2)
    let black (l : Fin q) := pick (.inl l)
    let white (l : Fin q) := pick (.inr (.inl l))
    let out (l : Fin n) := pick (.inr (.inr l))
    let M := (selectedTorusGeometryAtRatio D z j L).covariance
      (fun l => (β (black l).1 (black l).2).1) (fun l => (β (white l).1 (white l).2).1)
      (pos ∘ black) (pos ∘ white)
      (fun l => dirs (black l).1 (black l).2) (fun l => dirs (white l).1 (white l).2)
    gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ S i then (0, phiGen (V i l)) else
        (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))) =
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        nativePositionHistoryDensity A M H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V (out l).1 (out l).2)) := by
  classical
  intro R q n A pick c T a C E dir V pos black white out M
  let labels := nativeCenteredExternalLabels β k hk
  let Y (p : Fin t) : JetKernelOneStepInputSlots f :=
    let z := referenceUV_placedSlotEquiv k hk p
    ⟨z.1,z.2.val⟩
  let X (z : JetKernelOneStepInputSlots f) := phiGen (V z.1 z.2)
  let F := X ∘ Y
  have hOut (l : Fin n) : k (out l).1 (out l).2 = some (labels l) :=
    nativeCenteredExternalLabels_apply β k hk hb l
  have hY (l : Fin n) : Y (labels l) = out l := by
    exact retainedSlot_eq_of_label hk (referenceUV_placedSlotEquiv_apply k hk (labels l)) (hOut l)
  have hWord := fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir S k hk hS y i
  have hHist := nativeOrdinaryPlacedJetCumulant_eq_signedHistories c L T a C β dir k F hf hb y
  have hw := congrArg (gaussianCovarianceJointCumulant (Matrix.diagonal C)) (funext hWord)
  rw [← hw, hHist]
  have hExt (l : Fin n) : (k (out l).1 (out l).2).elim 0 F = X (out l) := by
    simp only [hOut, Option.elim_some, F, Function.comp_apply, hY]
  have hsum := signedHistories_eq_unitDensities A M
    (fun l => (k (out l).1 (out l).2).elim 0 F)
  refine hsum.trans ?_
  simp only [referenceUV_markedDensity_eq_nativePositionHistoryDensity, retainedGenerator_coord_eq_one,
    mul_one, hExt, X]
  rfl

private theorem auxiliaryTranslations_finite_atRatio (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j k : ℕ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] :
    IsFiniteMeasure ((selectedTorusGeometryAtRatio D z j L).translations k) := by
  let T := (packet7InitialRadius D / 2)*L
  let ν := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))
  let : IsFiniteMeasure ν := ⟨by
    rw [show ν univ = volume (Metric.closedBall (0 : ℝ × ℝ) (T/2)) by
      simp only [ν, Measure.restrict_apply MeasurableSet.univ, univ_inter]]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  change IsFiniteMeasure (Measure.pi fun _ : Fin k => ν)
  infer_instance

private theorem auxiliaryConnectedHistory_integral_atRatio
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {q n m : ℕ}
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (A : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (factor : ℂ) (anchor : Fin n ⊕ Fin m)
    (black white : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hb : Measurable black) (hw : Measurable white)
    (x : X × (Fin S.toList.length → ℝ × ℝ) → (Fin n ⊕ Fin m) → ℝ × ℝ)
    (hx : Measurable x) (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let G := selectedTorusGeometryAtRatio D z j L
    let ν := G.translations S.toList.length
    let ρ p := G.phase anchor (x p) * (factor * nativePositionHistoryDensity A
      (G.covariance χ ψ (black p) (white p) d e) S H)
    let V := nativePositionConnectedHistoryRow G A S H χ ψ d e anchor black white x μ factor
    IsFiniteMeasure V.variation ∧ (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
      ∫ p, F (G.reanchor anchor (x p)) * (ρ p * ComplexMeasure.rnDeriv μ μ.variation p.1)
        ∂(μ.variation.prod ν) := by
  intro T G ν ρ V
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : IsFiniteMeasure ν := auxiliaryTranslations_finite_atRatio D L z j _
  let cov (y : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ y.1 y.2 d e
  obtain ⟨hCov, K, hK, hIn⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded D L z j χ ψ d e
  let xy (p : X × (Fin S.toList.length → ℝ × ℝ)) := cov (black p, white p)
  let density (M : Matrix (Fin q) (Fin q) ℂ) := factor * nativePositionHistoryDensity A M S H
  have hxy : Measurable xy := hCov.measurable.comp (hb.prodMk hw)
  have hd : Continuous density := (continuous_nativePositionHistoryDensity A S hS H).const_mul factor
  have hdI := finiteWindowHistoryDensity_integrable (μ.variation.prod ν) xy hxy density hd K hK
    (fun p => hIn (black p, white p))
  have hphase : Measurable (fun p => G.phase anchor (x p)) := by
    change Measurable (referenceUV_liftSign ∘ referenceUV_wrapImages T anchor ∘ x)
    exact ((measurable_of_countable (fun a : (Fin n ⊕ Fin m) → ℤ × ℤ =>
      referenceUV_liftSign a)).comp (referenceUV_wrapImages_measurable T anchor)).comp hx
  have hphaseNorm (p) : ‖G.phase anchor (x p)‖ ≤ 1 := by
    change ‖referenceUV_liftSign (referenceUV_wrapImages T anchor (x p))‖ ≤ 1
    have h := congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor (x p)))
    exact le_of_eq (by simpa only [toReal_enorm, ENNReal.toReal_one] using h)
  have hρ : Measurable ρ := hphase.mul (hd.measurable.comp hxy)
  have hρI : Integrable ρ (μ.variation.prod ν) :=
    hdI.bdd_mul hphase.aestronglyMeasurable (Filter.Eventually.of_forall hphaseNorm)
  let keep (p : X × (Fin S.toList.length → ℝ × ℝ)) := G.reanchor anchor (x p)
  have hkeep : Measurable keep := (referenceUV_wrapReanchor_measurable T anchor).comp hx
  have hFI : Integrable (fun p => F (keep p) * ρ p) (μ.variation.prod ν) :=
    hρI.bdd_mul (hF.comp hkeep).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC (keep p))
  exact ⟨(pinnedHistoryPushforward_spec μ ν ρ hρ hρI keep hkeep).1,
    pinnedHistoryPushforward_integral_eq μ ν ρ hρ hρI keep hkeep F hF hFI⟩

private theorem auxiliaryPlacedHistory_integral_atRatio
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (ratio : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let G := selectedTorusGeometryAtRatio D ratio j L
    let ν := G.translations H.1.val.toList.length
    let μ := referenceUV_coefficientProduct U
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let z (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := z p l.1 (.inl l.2)
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let x (p : Y × X) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun i => pos p (pick (.inr (.inr i))))
        (fun i => z p (keep i).1 (.inr (keep i).2))
    let M (p : Y × X) := G.covariance χ ψ (fun i => pos p (b i)) (fun i => pos p (e i))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let V := nativePositionPlacedHistoryRow G A pick H root χ ψ dirs keep anchor U factor
    IsFiniteMeasure V.variation ∧ (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
      ∫ p, F (G.reanchor anchor (x p)) *
        ((G.phase anchor (x p) * (factor * nativePositionHistoryDensity A (M p) H.1.val H.2.val)) *
          ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro T G ν μ Y X z pos b e x M V
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hz : Measurable z := nativePositionHistoryPlacement_measurable A pick H root
  have hslot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p => z p i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hz)
  have hp (l : Σ i, Fin (f i)) : Measurable (fun p => pos p l) := hslot l.1 (.inl l.2)
  have hx : Measurable x := Measurable.of_eval fun slot => by
    cases slot with
    | inl i => exact hp (pick (.inr (.inr i)))
    | inr i => exact hslot (keep i).1 (.inr (keep i).2)
  exact auxiliaryConnectedHistory_integral_atRatio D L hL ratio j μ A H.1.val H.1.property H.2.val
    χ ψ (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2) factor anchor
    (fun p i => pos p (b i)) (fun p i => pos p (e i))
    (Measurable.of_eval fun i => hp (b i)) (Measurable.of_eval fun i => hp (e i))
    x hx F hF C hC

private theorem auxiliaryRetainedHistory_restoredPair_eq_placed_atRatio
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (τ : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (hτ : Measurable τ) (B : ℝ)
    (hB : ∀ x, ‖τ x‖ ≤ B) :
    let T := packet7InitialRadius D / 2 * L
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let Γ := selectedTorusGeometryAtRatio D z j L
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
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  let p (y : Y) := ((fun i => y (b i).1 (Sum.inl (b i).2)),
    (fun i => y (e i).1 (Sum.inl (e i).2)))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let δ (i : Fin q) := dirs (e i).1 (e i).2
  obtain ⟨hCov, K, hK, hMem⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded D L z j χ ψ d δ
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
      change torusCovarianceAtRatio D z j L χ ψ (p y').1 (p y').2 d δ i l =
        a i * torusCovarianceAtRatio D z j L χ ψ (p y).1 (p y).2 d δ i l * a' l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y', T, a, a']
      have hT' : 0 < packet7InitialRadius D / 2 * L := hT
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
      change torusCovarianceAtRatio D z j L χ ψ (p y').1 (p y').2 d δ i l =
        torusCovarianceAtRatio D z j L χ ψ (p y).1 (p y).2 d δ i l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y',
        nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j, add_sub_add_right_eq_sub]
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
  let : IsFiniteMeasure ν := auxiliaryTranslations_finite_atRatio D L z j _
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
  have hPlaced := (auxiliaryPlacedHistory_integral_atRatio D L hL z j A pick H root χ ψ dirs
    keep anchor U 1 τ hτ B hB).2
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

private theorem auxiliaryRetainedHistory_transferCoord_eq_placed_atRatio
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (β : Fin n → Bool × Bool) (ds : Fin n → List (ℝ × ℝ)) (k : Fin m → ℤ × ℤ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let Γ := selectedTorusGeometryAtRatio D z j L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let cov (y : Y) := Γ.covariance χ ψ
      (fun i => y (b i).1 (.inl (b i).2)) (fun i => y (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let out (l : Fin n) := pick (.inr (.inr l))
    let x (y : Y) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => y (out l).1 (.inl (out l).2))
        (fun l => y (keep l).1 (.inr (keep l).2))
    let τ (v : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β ds (v ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (v (.inr l)) (k l))⁻¹
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (k l)) →
    (∫ᵛ y, τ (x y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (U i))]) =
      (T : ℂ)^2 * ∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionPlacedHistoryRow Γ A pick H root χ ψ dirs keep anchor U 1] := by
  intro c T Y b e Γ a cov out x τ h
  obtain ⟨hRead, B, hB⟩ :=
    nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a ((basis _).coord u) β ds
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
  exact auxiliaryRetainedHistory_restoredPair_eq_placed_atRatio hf D L hL z j A pick H root
    χ ψ dirs keep anchor U τ hτ B hBound
    (fun y k' => FiniteWindow.transferTest_image c L T Fact.out a u β ds k y k')
    (fun y z => finiteWindowTransferTest_translate c L T a u β ds k y z (h z))

private theorem auxiliaryTestedHistory_integrable_atRatio {r q n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (μ : VectorMeasure Y ℂ) [IsFiniteMeasure μ.variation]
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (b v : Y → Fin q → ℝ × ℝ) (hb : Measurable b) (hv : Measurable v)
    (τ : Y → ℂ) (hτ : Measurable τ) (B : ℝ) (hB : ∀ y, ‖τ y‖ ≤ B) :
    μ.Integrable (fun y => τ y * nativePositionHistoryDensity A
      ((selectedTorusGeometryAtRatio D z j L).covariance χ ψ (b y) (v y) d e)
      H.1.val H.2.val) := by
  obtain ⟨hc, K, hK, hMem⟩ := selectedTorusGeometryAtRatio_covariance_continuous_bounded
    D L z j χ ψ d e
  have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hF := hτ.mul ((hd.comp hc).measurable.comp (hb.prodMk hv))
  apply Integrable.of_bound hF.aestronglyMeasurable (max 0 B * max 0 C)
  exact .of_forall fun y => by
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
    exact mul_le_mul ((hB y).trans (le_max_right _ _)) ((hC _ (hMem (b y, v y))).trans
      (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)

/-- A balanced retained subset of a tuple has the signed positioned
history readout on a transfer-conserving receiving coordinate. All
source modes remain in their assigned vertices and original order. -/
theorem auxiliaryRetainedSubset_transferCoord_eq_historySum_atRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r t m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i))) (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (p : Fin m → ℤ × ℤ) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters D).shellCovariance c L j z
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let V (y : Y) (i : Fin (r+1)) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let P (y : Y) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ S i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    let out (l : Fin n) := pick (.inr (.inr l))
    let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    let G := selectedTorusGeometryAtRatio D z j L
    let τ (x : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
        (fun l => β (out l).1 (out l).2) (fun l => dir (out l).1 (out l).2) (x ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (p l))⁻¹
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (p l)) →
    ∀ anchor : Fin n ⊕ Fin m,
    (∫ᵛ y, (∏ l, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2)) (p l))⁻¹) *
        (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (U i))]) =
      (T : ℂ)^2 * ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow G A pick H 0 χ ψ dirs keep anchor U 1] := by
  classical
  intro R q n A pick c T a C E dir Y V P out χ ψ G τ h anchor
  let wpos (y : Y) (l : Fin n ⊕ Fin m) :=
    Sum.elim (fun l => y (out l).1 (.inl (out l).2))
      (fun l => y (keep l).1 (.inr (keep l).2)) l
  let b (i : Fin q) := pick (.inl i)
  let e (i : Fin q) := pick (.inr (.inl i))
  let B (y : Y) := (fun i => y (b i).1 (.inl (b i).2))
  let W (y : Y) := (fun i => y (e i).1 (.inl (e i).2))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let d' (i : Fin q) := dirs (e i).1 (e i).2
  let cov (y : Y) := G.covariance χ ψ (B y) (W y) d d'
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
  let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let F (H : I) (y : Y) := τ (wpos y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have heq (y : Y) :
      (∏ l, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2)) (p l))⁻¹) *
        (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y))) =
        ∑ H : I, F H y := by
    let y' (i : Fin (r+1)) := Sum.elim (fun l => y i (.inl l)) Fin.elim0
    have hh := auxiliaryRetainedSubset_eq_wickDensities_atRatio D L z j hf β dirs S k hk hS hb y'
    dsimp only at hh
    have hh' : gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y) =
        (∑ H : I, nativePositionHistoryDensity A (cov y) H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V y (out l).1 (out l).2)) := hh
    rw [hh', map_smul, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    have hW : phiEmbed (ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V y (out l).1 (out l).2))) =
        ExteriorAlgebra.ιMulti ℂ n (fun l => V y (out l).1 (out l).2) := by
      simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext l
      exact labelled_phiEmbedGen_occurrenceJet c L T a (β (out l).1 (out l).2)
        (dir (out l).1 (out l).2) (y (out l).1 (.inl (out l).2))
    rw [hW]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold F τ nativeOrdinaryLabelledRetainedRead
    change _ = _ * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
    ac_rfl
  let finiteIn (i : Fin (r+1)) : IsFiniteMeasure (referenceUV_restoreCoefficient T (U i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  have hF (H : I) : μ.Integrable (F H) := by
    obtain ⟨hTst, B₀, hB₀⟩ := finiteWindowTransferTest_measurable_bounded c L T a u
      (fun l => β (out l).1 (out l).2) (fun l => dir (out l).1 (out l).2) p
    have hB : Measurable B := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (b l).1)
    have hW : Measurable W := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (e l).1)
    have hX : Measurable wpos := by
      apply Measurable.of_eval
      intro l
      cases l with
      | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (out l).1)
      | inr l => exact (measurable_pi_apply _).comp (measurable_pi_apply (keep l).1)
    exact auxiliaryTestedHistory_integrable_atRatio D L z j A H μ χ ψ d d' B W hB hW (τ ∘ wpos) (hTst.comp hX)
      B₀ (fun y => hB₀ (wpos y))
  simp_rw [heq]
  change (∫ᵛ y, (∑ H : I, F H y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hF H), Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  exact auxiliaryRetainedHistory_transferCoord_eq_placed_atRatio hf D L hL z j A pick H 0
    χ ψ dirs keep anchor U u (fun l => β (out l).1 (out l).2)
    (fun l => dir (out l).1 (out l).2) p h

private theorem auxiliaryTuple_discardedSubset_coord_zero_atRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i)))
    (hS : ¬ (0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters D).shellCovariance c L j z
    let d (i : Fin (r+1)) (l : Fin (f i)) : List (ℝ × ℝ) := (dirs i l).map ![(1,0),(0,1)]
    let P (i : Fin (r+1)) := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ S i then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l) (d i l) (y i (.inl l))))
      else (nativeOrdinaryFastJet c L T a (β i l) (d i l) (y i (.inl l)), 0))
    (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) P)) = 0 := by
  classical
  intro c T a C d P
  let k := Classical.choice (centeredProjected_placement_exists S)
  let y' (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  by_cases hb : NativePositionSlotsBalanced β S
  · have hn : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external =
        ∑ i, (S i).card := by
      simpa only [Fintype.card_fin] using
        Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
    have hz : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external = 0 :=
      hn.trans (Nat.eq_zero_of_not_pos fun hp => hS ⟨hp,hb⟩)
    have h := auxiliaryRetainedSubset_eq_wickDensities_atRatio
      D L z j hf β dirs S k.val k.property.1 k.property.2 hb y'
    dsimp only at h
    rw [show gaussianCovarianceJointCumulant (Matrix.diagonal C) P = _ from h, map_smul, map_smul]
    have hdegree {n : ℕ} (hn : n = 0) (v : Fin n → GeneratorSpace (irDim c L)) :
        (basis _).coord u (phiEmbed (ExteriorAlgebra.ιMulti ℂ n v)) = 0 := by
      subst n
      rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]
      rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hu.ne_empty]
    rw [hdegree hz, smul_zero]
  · let X (l : Fin (∑ i, (S i).card)) : GeneratorSpace (irDim c L) :=
      let z := referenceUV_placedSlotEquiv k.val k.property.1 l
      phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2.val) (d z.1 z.2.val)
        (y' z.1 (.inl z.2.val)))
    have hP : (fun i => nativeOrdinaryPlacedJetWord c L T a β d k.val X i (y' i)) = P :=
      funext (labelledRetainedPlaced_word_eq_subset c L T a β d S k.val k.property.1 k.property.2 y')
    rw [← hP, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a
      (Matrix.diagonal C) β k.val d X y' hb, map_zero, map_zero]

/-- The auxiliary cumulant at a prescribed incoming ratio is the
signed sum over its positive balanced retained subsets and histories.
The Gaussian period is independent of the window that supplied the
input measures and the ratio. -/
theorem auxiliaryOrdinaryTuple_coord_eq_positiveHistories_atRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters D).shellCovariance c L j z
    let G := selectedTorusGeometryAtRatio D z j L
    let X i := nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)
    (∀ y, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T y l) = 1) →
    (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun i => splitAlg (substitute (X i))))) =
    (T : ℂ)^2 * ∑ S : {S : ∀ i, Finset (Fin (f i)) //
        0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S},
      let K := nativePositionRetainedSubsetOfSlots hf β S
      let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
      let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
      ∑ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
        ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
          (fun l => K.colors l) (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow G K.occurrences K.pick
          H 0 χ ψ dirs (Fin.elim0 : Fin 0 → Σ i, Fin 0) (.inl ⟨0,K.degree_pos⟩) U 1] := by
  classical
  intro c T a C G X hNeutral
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let read := (basis (irDim c L)).coord u
  let d (i : Fin (r+1)) (l : Fin (f i)) : List (ℝ × ℝ) := (dirs i l).map ![(1,0),(0,1)]
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
  let P (S : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin (r+1)) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ S i then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l) (d i l) (y i (.inl l))))
      else (nativeOrdinaryFastJet c L T a (β i l) (d i l) (y i (.inl l)), 0))
  let term (S : ∀ i, Finset (Fin (f i))) := ∫ᵛ y,
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P S y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hRaw : read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i))))) = ∑ S, term S :=
    (nativeMixedPairedJetWords_cumulant_eq_integral c L T a β dirs U (Matrix.diagonal C) read).trans
      (mixedCumulantIntegral_eq_retainedSubsets c L T a (Matrix.diagonal C) β d U read)
  let Good (S : ∀ i, Finset (Fin (f i))) :=
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S
  have hZero (S : {S // ¬ Good S}) : term S.val = 0 := by
    have hz (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (P S.val y))) = 0 :=
      auxiliaryTuple_discardedSubset_coord_zero_atRatio D L z j hf β dirs S.val S.property y u hu
    simp only [term, hz, VectorMeasure.integral_zero]
  change read _ = _
  rw [hRaw, ← Fintype.sum_subtype_add_sum_subtype Good term,
    Finset.sum_eq_zero (fun S _ => hZero S), add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  let K := nativePositionRetainedSubsetOfSlots hf β S
  let k := Classical.choice (centeredProjected_placement_exists S.val)
  have h := auxiliaryRetainedSubset_transferCoord_eq_historySum_atRatio D L hL z j hf β dirs
    S.val k.val k.property.1 k.property.2 S.property.2
    (Fin.elim0 : Fin 0 → Σ i, Fin 0) U u Fin.elim0
    (fun y => by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using hNeutral y)
    (.inl ⟨0,K.degree_pos⟩)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one] at h
  convert h using 1 <;> rfl

/-- The complete undivided kinetic read of an auxiliary tuple is the
sum of its placed signed history reads. The outer order factorial is
left to the caller, as in the finite logarithmic coefficient. -/
theorem auxiliaryOrdinaryTuple_kinetic_eq_positiveHistories_atRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters D).shellCovariance c L j z
    let G := selectedTorusGeometryAtRatio D z j L
    let X i := nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)
    nativeKineticTestTwo c L (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun i => splitAlg (substitute (X i))))) =
    ∑ S : {S : ∀ i, Finset (Fin (f i)) //
        0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S},
      let K := nativePositionRetainedSubsetOfSlots hf β S
      let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
      let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
      ∑ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
        nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a K.colors
          (K.directions dirs) (nativePositionPlacedHistoryRow G K.occurrences K.pick
            H 0 χ ψ dirs (Fin.elim0 : Fin 0 → Σ i, Fin 0) (.inl ⟨0,K.degree_pos⟩) U 1)) := by
  classical
  intro c T a C G X
  let Good := {S : ∀ i, Finset (Fin (f i)) // 0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
  let K (S : Good) := nativePositionRetainedSubsetOfSlots hf β S
  let Hist (S : Good) := JetKernelOneStepWickHistories (K S).occurrences.blackVertex (K S).occurrences.whiteVertex
  let χ (S : Good) (l : Fin (K S).pairs) := (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1
  let ψ (S : Good) (l : Fin (K S).pairs) :=
    (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1
  let row (S : Good) (H : Hist S) :=
    nativePositionPlacedHistoryRow G (K S).occurrences (K S).pick H 0 (χ S) (ψ S)
      dirs (Fin.elim0 : Fin 0 → Σ i, Fin 0) (.inl ⟨0,(K S).degree_pos⟩) U 1
  let W (p : Σ S : Good, Hist S) := nativeSuccessorPairedJetWord c L T a (K p.1).colors
    ((K p.1).directions dirs) (row p.1 p.2)
  let Y := phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (X i))))
  have h := nativeKineticTestTwo_of_neutralCoords c L T Finset.univ W Y 1
    (fun u hu hNeutral => ?_)
  · change nativeKineticTestTwo c L Y = _
    rw [← one_mul (nativeKineticTestTwo c L Y), ← h, Fintype.sum_sigma]
  simp only [one_mul, Fintype.sum_sigma, Y]
  rw [auxiliaryOrdinaryTuple_coord_eq_positiveHistories_atRatio D L hL z j hf β dirs U u hu hNeutral,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  let : IsFiniteMeasure (row S H).variation :=
    (auxiliaryPlacedHistory_integral_atRatio D L hL z j
      (K S).occurrences (K S).pick H 0 (χ S) (ψ S) dirs
      (Fin.elim0 : Fin 0 → Σ i, Fin 0) (.inl ⟨0,(K S).degree_pos⟩) U 1
      (fun _ => 0) measurable_const 0 (fun _ => by simp)).1
  unfold W
  rw [coord_nativeSuccessorPairedJetWord]
  exact nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u (K S).colors
    ((K S).directions dirs) (row S H)
    (nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hNeutral _
      (K S).colors (fun l => ((K S).directions dirs l).map ![(1,0),(0,1)]))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
