-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.Reference.LabelledHistoryMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Plane spatial bound for the common history placement -/

public section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology Classical

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The common placement realizes the selected line displacements and
the full plane weight of the exterior slots is paid by the incoming
blocks and those displacements. This includes the retained source slots. -/
theorem nativePositionPlanarPlacement_geometry
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) :
    let placed := nativePositionHistoryPlacement A pick H root y x
    let pos (k : Σ i, Fin (f i)) := placed k.1 (.inl k.2)
    let out : (Fin t ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => pos (pick (.inr (.inr l))))
        (fun l => placed (keepSource l).1 (.inr (keepSource l).2))
    (∀ h, pos (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)))) -
      pos (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val h))) = x h) ∧
    referencePlanar_steinerWeight κ (R • out) ≤
      (∏ i, referencePlanar_steinerWeight κ (R • y i)) *
        ∏ h : Fin H.1.val.toList.length, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
  classical
  intro placed pos out
  let O := Fin t ⊕ Fin m
  let : Nonempty O := ⟨anchor⟩
  let K : ℝ := ∑ i : O, ‖(R • out) i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let l := 8 * ((Fintype.card O : ℝ) + 1)^2 * K + 1
  have hl : 0 < l := by dsimp [l]; positivity
  let T := l / R
  have hT : 0 < T := div_pos hl hR
  have hScale : R * T = l := by dsimp [T]; field_simp [hR.ne']
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  obtain ⟨hDisp, hTree⟩ := nativeLabelledPlacementChart_retainedSources
    T R κ hκ A pick hb hw H root y keepSource anchor
  refine ⟨hDisp x, ?_⟩
  let W (z : O → ℝ × ℝ) := referenceUV_torusSteinerWeight (R*T) κ (R • z)
  let F (z : O → ℝ × ℝ) : ℂ := ((W z).toReal : ℂ)
  have hF (z : O → ℝ × ℝ) : ‖F z‖ₑ = W z := by
    rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact ENNReal.ofReal_ne_top
  have hBound := hTree F 1 zero_le_one (fun z => by
    rw [hF, ENNReal.ofReal_one, one_mul]
    exact le_rfl) x
  change ‖F (referenceUV_wrapReanchor T anchor out)‖ₑ ≤ _ at hBound
  rw [hF] at hBound
  change referenceUV_torusSteinerWeight (R*T) κ (fun i => R • referenceUV_wrapReanchor T anchor out i)
    ≤ _ at hBound
  rw [referencePlanar_scaledTorusSteinerWeight_wrap] at hBound
  refine le_trans ?_ (hBound.trans ?_)
  · apply ENNReal.ofReal_le_ofReal
    exact referencePlanar_steinerTupleWeight_le_torus (R*T) κ hκ K
      (by rw [hScale]; dsimp [l]; linarith) (R • out)
      (fun i => Finset.single_le_sum (fun k _ => norm_nonneg ((R • out) k)) (Finset.mem_univ i))
  · rw [ENNReal.ofReal_one, one_mul]
    apply mul_le_mul' _ le_rfl
    apply Finset.prod_le_prod
    intro i _
    let := hSlots i
    exact referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ _

/-- The signed BBF density of a fixed history is continuous in its covariance matrix. -/
theorem continuous_nativePositionHistoryDensity
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees) (H : ContractionHistory q S.toList.length) :
    Continuous (fun C => nativePositionHistoryDensity A C S H) := by
  have hForest := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  have hMat : Continuous (fun p : Matrix (Fin q) (Fin q) ℂ × (S → ℝ) =>
      wickResidualMatrix S A.blackVertex A.whiteVertex p.1 p.2 H) := by
    apply continuous_matrix
    intro i j
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation hForest _ _).comp
        ((continuous_forestEdgeParameters _ _ S).comp continuous_snd))).mul
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_fst))
  let F (C : Fin q → Fin q → ℂ) (t : S → ℝ) :=
    (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det
  have hInt : Continuous (fun C : Fin q → Fin q → ℂ =>
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), F C t) := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact hMat.matrix_det
  unfold nativePositionHistoryDensity
  apply Continuous.mul (continuous_const.mul _) hInt
  simp only [jetKernelOneStep_history_covariance_prod]
  exact continuous_finsetProd _ fun i _ => (continuous_apply _).comp (continuous_apply _)

/-- The differentiated plane covariance is measurable in all endpoint positions. -/
theorem measurable_nativePositionPlaneCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) :
    Measurable (fun p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      nativeSquarePlanarPlacementCovariance D g j χ ψ p.1 p.2 d e) := by
  let L (k : ℕ) : ℝ := (k : ℝ) + 1
  have hL (k : ℕ) : 0 < L k := by dsimp [L]; positivity
  have hAt : Tendsto L atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro l
  let C (k : ℕ) (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    nativeOrdinaryLabelledPlacementCovariance D g j (L k) χ ψ p.1 p.2 d e h l
  apply measurable_of_tendsto_metrizable (f := C)
  · intro k
    exact (continuous_nativeOrdinaryLabelledPlacementCovariance D g j (hL k) χ ψ d e h l).measurable
  · apply tendsto_pi_nhds.mpr
    intro p
    have hM := (tendsto_nativeSquarePlacementCovariance D g j hz χ ψ p.1 p.2 d e).comp hAt
    exact ((continuous_apply l).tendsto _).comp (((continuous_apply h).tendsto _).comp hM)

/-- A finite weighted section envelope gives a finite signed pushforward and its weighted mass. -/
theorem pinnedHistoryPushforward_finiteMass_of_section
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (U : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (μ : Measure Y) [SigmaFinite μ]
    (D : (∀ i, X i) × Y → ℂ) (hD : Measurable D)
    (keep : (∀ i, X i) × Y → Z) (hKeep : Measurable keep)
    (W : Z → ℝ≥0∞) (hW : Measurable W) (hOne : ∀ z, 1 ≤ W z)
    (Weight : ∀ i, X i → ℝ≥0∞) (hWeight : ∀ i, Measurable (Weight i))
    (hWin : ∀ i, (∫⁻ y, Weight i y ∂(U i).variation) < ⊤)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hSection : ∀ y, (∫⁻ x, ‖D (y,x)‖ₑ * W (keep (y,x)) ∂μ) ≤ (∏ i, Weight i (y i)) * C) :
    let ν := pinnedHistoryPushforward (referenceUV_coefficientProduct U) μ D keep
    IsFiniteMeasure ν.variation ∧
      (∫⁻ z, W z ∂ν.variation) ≤ (∏ i, ∫⁻ y, Weight i y ∂(U i).variation) * C := by
  classical
  intro ν
  let τ := referenceUV_coefficientProduct U
  have : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite U
  have hInt : Integrable D (τ.variation.prod μ) := by
    refine ⟨hD.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    calc
      _ ≤ ∫⁻ p, ‖D p‖ₑ * W (keep p) ∂(τ.variation.prod μ) :=
        lintegral_mono fun p => le_mul_of_one_le_right' (hOne (keep p))
      _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂τ.variation := by
        have hm : Measurable (fun p : ((i : Fin n) → X i) × Y => ‖D p‖ₑ * W (keep p)) :=
          hD.enorm.mul (hW.comp hKeep)
        rw [lintegral_prod _ hm.aemeasurable]
        exact lintegral_mono hSection
      _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂Measure.pi (fun i => (U i).variation) :=
        lintegral_mono' (referenceUV_coefficientProduct_variation_le U) le_rfl
      _ < ⊤ := by
        have hm : Measurable (fun y : (i : Fin n) → X i => ∏ i, Weight i (y i)) :=
          Finset.measurable_prod _ fun i _ => (hWeight i).comp (measurable_pi_apply i)
        rw [lintegral_mul_const _ hm, lintegral_pi_mul _ _ hWeight]
        exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => hWin i) hC
  exact ⟨(pinnedHistoryPushforward_spec τ μ D hD hInt keep hKeep).1,
    pinnedHistoryPushforward_weightedMass_le_of_section U μ D hD hInt keep hKeep
      Weight hWeight W hW C hSection⟩

private theorem nativePositionPlanePlacedHistory_measurable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m) (factor : ℂ) :
    let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
    let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
    let n := H.1.val.toList.length
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin n → ℝ × ℝ
    let Ω := (Fin t ⊕ Fin m) → ℝ × ℝ
    let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
    let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
    let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
    let out (p : Y × X) : Ω := Sum.elim (fun h => pos p (pick (.inr (.inr h))))
      (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
    let keep (p : Y × X) := referenceUV_reanchor anchor (out p)
    let density (p : Y × X) := factor * nativePositionHistoryDensity A
      (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
    Measurable density ∧ Measurable keep := by
  intro d e n Y X Ω placed pos u v out keep density
  have hMeasPlaced : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
  have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p l) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
      ((measurable_pi_apply l.1).comp hMeasPlaced)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hPos (pick (.inr (.inr l)))
    | inr l =>
        let a := keepSource l
        exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
          ((measurable_pi_apply a.1).comp hMeasPlaced)
  have hKeep : Measurable keep := (referenceUV_reanchor_measurable anchor).comp hOut
  have hu : Measurable u := Measurable.of_eval fun h => hPos (pick (.inl h))
  have hv : Measurable v := Measurable.of_eval fun h => hPos (pick (.inr (.inl h)))
  have hUV : Measurable (fun p : Y × X => (u p, v p)) := hu.prodMk hv
  let Cov (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) : Matrix (Fin q) (Fin q) ℂ :=
    nativeSquarePlanarPlacementCovariance D g j χ ψ p.1 p.2 d e
  have hCov₀ : Measurable Cov := measurable_nativePositionPlaneCovariance D g j hz χ ψ d e
  have hCov : Measurable (Cov ∘ fun p : Y × X => (u p, v p)) := hCov₀.comp hUV
  have hBBF : Measurable (nativePositionHistoryDensity A · H.1.val H.2.val) :=
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable
  have hDensity : Measurable density := by
    unfold density
    exact measurable_const.mul (hBBF.comp hCov)
  exact ⟨hDensity, hKeep⟩

/-- A single connected plane row is a finite complex coefficient. Its
Steiner mass at the incoming radius is bounded by the product of the
input block masses, the selected line costs, and the residual Gram cost. -/
theorem selectedPositionPlanePlacedHistory_weightedCoefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
        (_hb : A.blackVertex = fun i => (pick (.inl i)).1)
        (_hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
          let Win (i : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation
          (∀ i, Win i < ⊤) →
          let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
          let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
          let n := H.1.val.toList.length
          let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
            (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
          let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
            (∑ h, (e (contractionResidualWhite H.2.val h)).length)
          let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
            A pick H root χ ψ dirs keepSource anchor U factor
          IsFiniteMeasure ν.variation ∧
          (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂ν.variation) ≤
            (∏ i, Win i) * (‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlaneHistory_section_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hdirs hSlots
    keepSource anchor U _ factor Win hWin d e n ks kr ν
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin n → ℝ × ℝ
  let Ω := (Fin t ⊕ Fin m) → ℝ × ℝ
  let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
  let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
  let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
  let out (p : Y × X) : Ω := Sum.elim (fun h => pos p (pick (.inr (.inr h))))
    (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := referenceUV_reanchor anchor (out p)
  let μ := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
  let τ := referenceUV_coefficientProduct U
  let density (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
  let Wout (z : Ω) := referencePlanar_steinerWeight κ (R • z)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let C := ‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)
  have hMeas : Measurable density ∧ Measurable keep :=
    nativePositionPlanePlacedHistory_measurable D g j hz A pick H root χ ψ dirs keepSource anchor factor
  obtain ⟨hDensity, hKeep⟩ := hMeas
  have hWout : Measurable Wout :=
    (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    let := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSection (y : Y) :
      (∫⁻ x, ‖density (y,x)‖ₑ * Wout (keep (y,x)) ∂μ) ≤ (∏ i, Weight i (y i)) * C := by
    as_aux_lemma =>
      let F (x : X) : ℂ := ((Wout (keep (y,x))).toReal : ℂ) * factor
      have hF (x : X) : ‖F x‖ₑ = Wout (keep (y,x)) * ‖factor‖ₑ := by
        have hFinite : Wout (keep (y,x)) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [enorm_mul, ← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hFinite]
      have hBoundF (x : X) : ‖F x‖ₑ ≤ ((∏ i, Weight i (y i)) * ‖factor‖ₑ) *
          ∏ h : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
        rw [hF]
        have he : R • keep (y,x) = referenceUV_reanchor anchor (R • out (y,x)) := by
          funext l
          exact smul_sub R _ _
        have hReanchor : Wout (keep (y,x)) ≤ referencePlanar_steinerWeight κ (R • out (y,x)) := by
          unfold Wout
          rw [he]
          exact nativePositionPlanarSteinerWeight_reanchor_le κ hκ anchor _
        have hg := (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).2
        exact (mul_le_mul' (hReanchor.trans hg) le_rfl).trans_eq (by ac_rfl)
      have hOrder (h : Fin n) : ks h ≤ 4 := Nat.add_le_add (hdirs _ _) (hdirs _ _)
      have hDisp (x : X) (h : Fin n) :
          v (y,x) (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
            u (y,x) (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = x h :=
        (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).1 h
      have h := hBound i g j hz κ hκ hcap A H.1.val H.2.val χ ψ d e hOrder
        (fun x => u (y,x)) (fun x => v (y,x)) hDisp
        F ((∏ i, Weight i (y i)) * ‖factor‖ₑ) hBoundF
      refine (le_of_eq ?_).trans (h.trans_eq ?_)
      · apply lintegral_congr
        intro x
        simp only [density, enorm_mul, hF, D]
        exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
      · unfold C
        ac_rfl
  have hC : C < ⊤ := by
    unfold C
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top)
        (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
    · exact ENNReal.ofReal_lt_top
  have hν : ν = pinnedHistoryPushforward τ μ density keep := by
    as_aux_lemma =>
      change pinnedHistoryPushforward τ μ (fun p => 1 * density p) keep = _
      simp only [one_mul]
  have hOne (z : Ω) : 1 ≤ Wout z := referencePlanar_steinerWeight_one_le κ hκ _
  have hResult : IsFiniteMeasure (pinnedHistoryPushforward τ μ density keep).variation ∧
      (∫⁻ z, Wout z ∂(pinnedHistoryPushforward τ μ density keep).variation) ≤
        (∏ i, Win i) * C :=
    pinnedHistoryPushforward_finiteMass_of_section
      (X := fun i => (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (Y := X) (Z := Ω) U μ
      density hDensity keep hKeep Wout hWout hOne Weight hWeight hWin C hC hSection
  rw [← hν] at hResult
  exact hResult

end TiltedIsing.Impl.Reference.Packet7R1
