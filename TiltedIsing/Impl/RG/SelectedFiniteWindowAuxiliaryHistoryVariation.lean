-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryMoment
import TiltedIsing.Impl.RG.SelectedMovingRatioTorusLine
import TiltedIsing.Impl.RG.SelectedMovingRatioWickEntry
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
import TiltedIsing.Impl.Reference.PlanePrescribedLineMass

public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

public import TiltedIsing.Impl.Reference.PositionHistoryVariationLimit

/-! # Weighted variation limits at a prescribed auxiliary ratio -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem historyDensity_weightedEnvelope_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    : ∃ κ₀ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ} (A : GaussianOccurrenceFamily V (q+q+k))
    (Sf : Finset (ForestPair V)) (H : ContractionHistory q Sf.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (hde : ∀ h, (d (jetKernelOneStepHistoryBlackEmbedding H h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H h)).length ≤ 4)
    {Y : Type*} (u v : Y × (Fin Sf.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hDisp : ∀ p h, v p (jetKernelOneStepHistoryWhiteEmbedding H h) -
      u p (jetKernelOneStepHistoryBlackEmbedding H h) = p.2 h),
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
    let D := packet7C3SelectedChart P i
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    ∃ G : (Fin Sf.toList.length → ℝ × ℝ) → ℝ, (∀ x, 0 ≤ G x) ∧
      Integrable G (Measure.pi fun _ => volume) ∧
      Integrable (fun x => (∏ h, referenceUV_steinerEdgeWeight κ (R • x h) (0 : ℝ × ℝ)) * G x)
        (Measure.pi fun _ => volume) ∧
      ∀ L : ℝ, 0 < L → 1 ≤ R * L → ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ p,
        (∀ h, p.2 h ∈ Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2)) →
        ‖nativePositionHistoryDensity A
          (torusCovarianceAtRatio D z j L χ ψ (u p) (v p) d e) Sf H‖ ≤
            G p.2 := by
  obtain ⟨B, κ₀, _, hκ₀, Hdom⟩ := selectedOrdinaryLabelledPlacement_torusDomination_atRatio P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i j V _ _ q k A Sf H χ ψ d e hde Y u v hDisp κ hκ hcap D R
  let n := Sf.toList.length
  let Bk := jetKernelOneStepHistoryBlackEmbedding H
  let Wk := jetKernelOneStepHistoryWhiteEmbedding H
  have hGex (h : Fin n) := Hdom i j _ (hde h)
  choose G hGc hG0 hGint hGdom using hGex
  have hOne (y : ℝ × ℝ) : 1 ≤ referenceUV_steinerEdgeWeight κ (R • y) (0 : ℝ × ℝ) := by
    unfold referenceUV_steinerEdgeWeight
    refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity))
    exact one_le_pow₀ (by linarith [dist_nonneg (x := R • y) (y := (0 : ℝ × ℝ))])
  have hew (y : ℝ × ℝ) : 0 ≤ referenceUV_steinerEdgeWeight κ (R • y) (0 : ℝ × ℝ) :=
    zero_le_one.trans (hOne y)
  have hewc : Continuous fun y : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (R • y) (0 : ℝ × ℝ) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hEi (h : Fin n) : Integrable
      (fun y => referenceUV_steinerEdgeWeight κ (R • y) (0 : ℝ × ℝ) * G h y) volume := by
    refine ⟨(hewc.mul (hGc h)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (hew y) (hG0 h y))]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B * R^((d (Bk h)).length +
      (e (Wk h)).length) / R))
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (hGint h κ hκ hcap)
    exact ENNReal.ofReal_mul (hew y)
  have hGi (h : Fin n) : Integrable (G h) volume := by
    refine (hEi h).mono' (hGc h).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hG0 h y)]
    calc G h y = 1 * G h y := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hOne y) (hG0 h y)
  let Res : ℝ := ((384/Real.pi^2)*R)^(q-n) *
    (2*R)^((∑ h, (d (contractionResidualBlack H h)).length) +
      (∑ h, (e (contractionResidualWhite H h)).length))
  have hRes : 0 ≤ Res := by positivity
  refine ⟨fun x => Res * ∏ h, G h (x h), fun x =>
    mul_nonneg hRes (Finset.prod_nonneg fun h _ => hG0 h _),
    (Integrable.fintype_prod fun h => hGi h).const_mul Res, ?_, ?_⟩
  · have hfun : (fun x : Fin n → ℝ × ℝ =>
        (∏ h, referenceUV_steinerEdgeWeight κ (R • x h) (0 : ℝ × ℝ)) * (Res * ∏ h, G h (x h))) =
        fun x => Res * ∏ h, (referenceUV_steinerEdgeWeight κ (R • x h) (0 : ℝ × ℝ) * G h (x h)) := by
      funext x
      rw [Finset.prod_mul_distrib]
      ring
    rw [hfun]
    exact (Integrable.fintype_prod (f := fun h y =>
      referenceUV_steinerEdgeWeight κ (R • y) (0 : ℝ × ℝ) * G h y) hEi).const_mul Res
  intro L hL hRL z hz p hp
  have hdens := norm_torusHistoryDensity_le_atRatio D z j hL hz A χ ψ (u p) (v p) d e Sf H
  have hprod : ‖contractionCovarianceProduct
      (torusCovarianceAtRatio D z j L χ ψ (u p) (v p) d e) H‖ ≤
      ∏ h, G h (p.2 h) := by
    rw [jetKernelOneStep_history_covariance_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun h _ => ?_
    have hmem : v p (Wk h) - u p (Bk h) ∈
        Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2) := by
      rw [hDisp]
      exact hp h
    have := hGdom h hRL z hz χ ψ (u p) (v p) d e (Bk h) (Wk h) rfl hmem
    rwa [hDisp] at this
  calc
    _ ≤ _ := hdens
    _ ≤ (∏ h, G h (p.2 h)) * Res := by gcongr
    _ = _ := mul_comm _ _

open scoped Classical in
/-- The torus and plane history on the same incoming words converge in weighted variation with a convergent prescribed incoming ratio. -/
theorem selectedPositionPlacedHistory_weightedVariation_tendsto_of_movingRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℝ → ℂ) (z₀ : ℂ)
    (hz : ‖z₀‖ < 1/4) (hzLim : Tendsto z atTop (𝓝 z₀))
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
    let D := packet7C3SelectedChart P i
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
    (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        ∫⁻ z, referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * L.1)) κ (R • z)
          ∂(nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L.1) j L.1)
              A pick H root χ ψ dirs keepSource anchor U factor -
            nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀)
              A pick H root χ ψ dirs keepSource anchor U factor).variation)
      (Filter.comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hEnvelope⟩ := historyDensity_weightedEnvelope_atRatio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j z z₀ hz hzLim r q t m f src A pick hb hw H root χ ψ dirs hDirs keepSource anchor hSlots U
    _ factor D R κ hκ hcap hWin
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let ι := {L : ℝ // 0 < L}
  let l : Filter ι := Filter.comap Subtype.val atTop
  have : l.NeBot := comap_val_atTop_neBot
  let σ := packet7InitialRadius D / 2
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  have hR : 0 < R := by positivity
  have hF (L : ι) : Fact (0 < σ * L.1) := ⟨mul_pos hσ L.2⟩
  have hTat : Tendsto (fun L : ι => σ * L.1) l atTop :=
    (tendsto_const_mul_atTop_of_pos hσ).2 tendsto_comap
  -- the history data
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let n := H.1.val.toList.length
  let X := Fin n → ℝ × ℝ
  let shifted (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (k : Σ i, Fin (f i)) := shifted p k.1 (.inl k.2)
  let bl (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
  let wh (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
  let ret (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun h => pos p (pick (.inr (.inr h))))
      (fun l => shifted p (keepSource l).1 (.inr (keepSource l).2))
  let dI (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
  let eI (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
  let dens (C : Matrix (Fin q) (Fin q) ℂ) := nativePositionHistoryDensity A C H.1.val H.2.val
  let μ := referenceUV_coefficientProduct U
  have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let mX : Measure X := Measure.pi fun _ => volume
  let S (L : ι) : Set X := Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) (σ * L.1 / 2)
  let CL (L : ι) (p : Y × X) :=
    torusCovarianceAtRatio D (z L.1) j L.1 χ ψ (bl p) (wh p) dI eI
  let CP (p : Y × X) := nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ (bl p) (wh p) dI eI
  let DL (L : ι) (p : Y × X) : ℂ :=
    haveI := hF L
    referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p)) *
      (factor * dens (CL L p))
  let kL (L : ι) (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    haveI := hF L
    referenceUV_wrapReanchor (σ * L.1) anchor (ret p)
  let D₀ (p : Y × X) : ℂ := 1 * (factor * dens (CP p))
  let keep₀ (p : Y × X) := referenceUV_reanchor anchor (ret p)
  -- measurability
  have hPlaced : Measurable (fun p : Y × X => shifted p) :=
    nativePositionHistoryPlacement_measurable A pick H root
  have hPos (k : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p k) :=
    (measurable_pi_apply (.inl k.2 : Fin (f k.1) ⊕ Fin (src k.1))).comp
      ((measurable_pi_apply k.1).comp hPlaced)
  have hRet : Measurable ret := by
    as_aux_lemma =>
      apply Measurable.of_eval
      intro o
      cases o with
      | inl o => exact hPos (pick (.inr (.inr o)))
      | inr o =>
          let a := keepSource o
          exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
            ((measurable_pi_apply a.1).comp hPlaced)
  have hBl : Measurable bl := Measurable.of_eval fun h => hPos (pick (.inl h))
  have hWh : Measurable wh := Measurable.of_eval fun h => hPos (pick (.inr (.inl h)))
  have hBBF : Measurable dens :=
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable
  have hBW : Measurable (fun p : Y × X => (bl p, wh p)) := hBl.prodMk hWh
  have hCL (L : ι) : Measurable (CL L) := by
    have h := (measurable_torusCovarianceAtRatio D (z L.1) j L.2 χ ψ dI eI).comp hBW
    exact h
  have hCP : Measurable CP := by
    have h := (measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j (hz.trans (by norm_num)) χ ψ dI eI).comp hBW
    exact h
  have hDL (L : ι) : Measurable (DL L) := by
    have := hF L
    exact ((measurable_of_countable (fun a : (Fin t ⊕ Fin m) → ℤ × ℤ => referenceUV_liftSign a)).comp
      ((referenceUV_wrapImages_measurable (σ * L.1) anchor).comp hRet)).mul
        (measurable_const.mul (hBBF.comp (hCL L)))
  have hkL (L : ι) : Measurable (kL L) := by
    have := hF L
    exact (referenceUV_wrapReanchor_measurable (σ * L.1) anchor).comp hRet
  have hD₀ : Measurable D₀ := measurable_const.mul (measurable_const.mul (hBBF.comp hCP))
  have hk₀ : Measurable keep₀ := (referenceUV_reanchor_measurable anchor).comp hRet
  -- the displacement of each tree line is its translation variable
  have hDisp (p : Y × X) (h : Fin n) : wh p (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
      bl p (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = p.2 h := by
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have : Fact ((0 : ℝ) < 1 * 1) := ⟨by norm_num⟩
    exact (nativeLabelledPlacementChart_retainedSources (T := 1) 1 0 le_rfl A pick hb hw H root
      p.1 keepSource anchor).1 p.2 h
  have hn (h : Fin n) : (dI (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
      (eI (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length ≤ 4 := by
    exact (Nat.add_le_add (hDirs _ _) (hDirs _ _)).trans (le_refl 4)
  obtain ⟨G, hG0, hGi, hGm, hGdom⟩ :=
    hEnvelope i j A H.1.val H.2.val χ ψ dI eI hn bl wh hDisp κ hκ hcap
  let Gd (p : Y × X) : ℝ := ‖factor‖ * (1 * G p.2)
  have hGdi : Integrable Gd (μ.variation.prod mX) :=
    ((integrable_const (1 : ℝ)).mul_prod hGi).const_mul _
  have hDLbound (L : ι) (hL : 1 ≤ R * L.1) (hzL : ‖z L.1‖ ≤ 1/2) (p : Y × X) (hp : p.2 ∈ S L) :
      ‖DL L p‖ ≤ Gd p := by
    have := hF L
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))‖ = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one
        (referenceUV_wrapImages (σ * L.1) anchor (ret p)) with h1 | h1 <;> simp [h1]
    change ‖_ * (factor * dens (CL L p))‖ ≤ _
    rw [norm_mul, hsign, one_mul, norm_mul]
    simpa only [Gd, one_mul] using
      mul_le_mul_of_nonneg_left (hGdom L.1 L.2 hL (z L.1) hzL p fun h => hp h (Set.mem_univ _))
        (norm_nonneg _)
  -- pointwise behaviour at a fixed point
  have hpt (p : Y × X) : (∀ᶠ L in l, p.2 ∈ S L) ∧ (∀ᶠ L in l, kL L p = keep₀ p) ∧
      Tendsto (fun L => DL L p) l (𝓝 (D₀ p)) := by
    as_aux_lemma =>
      have hW1 := hTat.eventually (referenceUV_wrap_eventually_planar anchor (ret p))
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hTat.eventually_ge_atTop (2 * ∑ h, ‖p.2 h‖)] with L hL
        intro h _
        rw [Metric.mem_closedBall, dist_zero_right]
        have := Finset.single_le_sum (f := fun h => ‖p.2 h‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ h)
        linarith
      · exact hW1.mono fun L hL => (hL (hF L)).1
      · have hsgn : ∀ᶠ L in l, (haveI := hF L;
            referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) = 1 := by
          filter_upwards [hW1] with L h1
          exact (h1 (hF L)).2.2.1
        have hcov : Tendsto (fun L : ι => CL L p) l (𝓝 (CP p)) :=
          (selectedTorusWickMatrix_tendsto_of_moving_ratio P i j z z₀
            hzLim hz χ ψ (bl p) (wh p) dI eI
            (fun h => hDirs _ _) (fun h => hDirs _ _)).comp tendsto_comap
        have hden : Tendsto (fun L : ι => factor * dens (CL L p)) l
            (𝓝 (factor * dens (CP p))) :=
          tendsto_const_nhds.mul
            (((continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).tendsto
              (CP p)).comp hcov)
        refine (hden.const_mul 1).congr' ?_
        filter_upwards [hsgn] with L hL
        change 1 * _ = (haveI := hF L;
          referenceUV_liftSign (referenceUV_wrapImages (σ * L.1) anchor (ret p))) * _
        rw [hL]
  -- dominated convergence
  have hR1 : ∀ᶠ L in l, 1 ≤ R * L.1 :=
    ((tendsto_const_mul_atTop_of_pos hR).2 tendsto_comap).eventually_ge_atTop 1
  have hGuard : ∀ᶠ L in l, ‖z L.1‖ ≤ 1/2 := by
    have hh : ‖z₀‖ < (1/2 : ℝ) := hz.trans (by norm_num)
    exact (((hzLim.comp tendsto_comap).norm.eventually (gt_mem_nhds hh))).mono fun _ h => h.le
  have hS (L : ι) : MeasurableSet (S L) :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hDLi : ∀ᶠ L in l, Integrable (DL L) (μ.variation.prod (mX.restrict (S L))) := by
    filter_upwards [hR1,hGuard] with L hL hzL
    have hres : μ.variation.prod (mX.restrict (S L)) =
        (μ.variation.prod mX).restrict (Set.univ ×ˢ S L) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hres]
    refine (hGdi.restrict (s := Set.univ ×ˢ S L)).mono' (hDL L).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (hS L))] with p hp
    exact hDLbound L hL hzL p hp.2
  have hD₀b (p : Y × X) : ‖D₀ p‖ ≤ Gd p := by
    obtain ⟨hin, -, hlim⟩ := hpt p
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [hin,hR1,hGuard] with L hL h1 hzL
    exact hDLbound L h1 hzL p hL
  have hD₀i : Integrable D₀ (μ.variation.prod mX) :=
    hGdi.mono' hD₀.aestronglyMeasurable (ae_of_all _ hD₀b)
  let Wy (y : Y) : ℝ := ∏ i, (referencePlanar_steinerWeight κ (R • y i)).toReal
  let Ex (x : X) : ℝ := (∏ h, referenceUV_steinerEdgeWeight κ (R • x h) (0 : ℝ × ℝ)) * G x
  have hWyi : Integrable Wy μ.variation := by
    have hWi (i : Fin (r+1)) : Integrable
        (fun y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ =>
          (referencePlanar_steinerWeight κ (R • y)).toReal) (U i).variation := by
      let := hSlots i
      exact integrable_toReal_of_lintegral_ne_top
        ((referencePlanar_steinerWeight_measurable κ).comp
          (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)).aemeasurable
        (hWin i).ne
    exact (Integrable.fintype_prod_dep (f := fun i
      (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) =>
        (referencePlanar_steinerWeight κ (R • y)).toReal) hWi).mono_measure
        (referenceUV_coefficientProduct_variation_le U)
  let envelope (p : Y × X) : ℝ := (2 * ‖factor‖) * (Wy p.1 * Ex p.2)
  have hEnv : Integrable envelope (μ.variation.prod mX) :=
    (hWyi.mul_prod hGm).const_mul _
  let V (p : Y × X) := referencePlanar_steinerWeight κ (R • ret p)
  have hV (p : Y × X) : V p < ⊤ := ENNReal.ofReal_lt_top
  have hPay (p : Y × X) : V p ≤
      (∏ i, referencePlanar_steinerWeight κ (R • p.1 i)) *
        ∏ h, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • p.2 h) (0 : ℝ × ℝ)) :=
    (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor
      R κ hR hκ hSlots p.1 p.2).2
  have hEdge (y : ℝ × ℝ) : 0 ≤ referenceUV_steinerEdgeWeight κ (R • y) (0 : ℝ × ℝ) := by
    unfold referenceUV_steinerEdgeWeight
    positivity
  have hEnvPay (p : Y × X) :
      ENNReal.ofReal (2 * Gd p) * V p ≤ ‖envelope p‖ₑ := by
    as_aux_lemma =>
      rw [← ofReal_norm]
      refine (mul_le_mul' le_rfl (hPay p)).trans_eq ?_
      rw [Real.norm_of_nonneg (by
        exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
          (mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (mul_nonneg (Finset.prod_nonneg fun _ _ => hEdge _) (hG0 _))))]
      simp only [envelope, Gd, Wy, Ex, one_mul]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖factor‖)]
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)]
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => hEdge _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => hEdge _),
        show 2 * (‖factor‖ * G p.2) = (2 * ‖factor‖) * G p.2 from (mul_assoc ..).symm,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖factor‖)]
      have he : (∏ i, ENNReal.ofReal (referencePlanar_steinerWeight κ (R • p.1 i)).toReal) =
          ∏ i, referencePlanar_steinerWeight κ (R • p.1 i) :=
        Finset.prod_congr rfl fun _ _ => ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
      rw [he]
      ac_rfl
  let T (L : ι) := σ * L.1
  let hRT (L : ι) : Fact (0 < R * T L) := ⟨mul_pos hR (hF L).out⟩
  let W (L : ι) (z : (Fin t ⊕ Fin m) → ℝ × ℝ) :=
    haveI := hRT L
    referenceUV_torusSteinerWeight (R * T L) κ (R • z)
  have hW (L : ι) : Measurable (W L) := by
    haveI := hRT L
    exact (referenceUV_torusSteinerWeight_measurable (R * T L) κ).comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul R)
  have hWeights (L : ι) (p : Y × X) : W L (kL L p) ≤ V p ∧ W L (keep₀ p) ≤ V p := by
    as_aux_lemma =>
      haveI := hF L
      haveI := hRT L
      have hw₁ := referencePlanar_scaledTorusSteinerWeight_wrap_le_planar (T L) R κ hκ anchor (ret p)
      refine ⟨hw₁, ?_⟩
      have he : R • keep₀ p = referenceUV_reanchor anchor (R • ret p) := by
        funext i
        exact smul_sub R _ _
      change referenceUV_torusSteinerWeight (R * T L) κ (R • keep₀ p) ≤ V p
      rw [he]
      exact (referencePlanar_torusSteinerWeight_le_planar (R * T L) κ hκ _).trans
        (nativePositionPlanarSteinerWeight_reanchor_le κ hκ anchor _)
  let Q (L : ι) : Set (Y × X) := Set.univ ×ˢ S L
  let F (L : ι) := (Q L).indicator (DL L)
  have hQ (L : ι) : MeasurableSet (Q L) := MeasurableSet.univ.prod (hS L)
  have hRes (L : ι) : μ.variation.prod (mX.restrict (S L)) =
      (μ.variation.prod mX).restrict (Q L) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFi : ∀ᶠ L in l, Integrable (F L) (μ.variation.prod mX) := by
    filter_upwards [hDLi] with L hL
    exact (integrable_indicator_iff (hQ L)).2 (by simpa only [IntegrableOn, ← hRes L] using hL)
  have hFbound (L : ι) (hL : 1 ≤ R * L.1) (hzL : ‖z L.1‖ ≤ 1/2) (p : Y × X) : ‖F L p‖ ≤ Gd p := by
    by_cases hp : p ∈ Q L
    · rw [show F L p = DL L p from indicator_of_mem hp _]
      exact hDLbound L hL hzL p hp.2
    · rw [show F L p = 0 from indicator_of_notMem hp _, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg zero_le_one (hG0 _))
  have hCompare : Tendsto (fun L => ∫⁻ z, W L z ∂(pinnedHistoryPushforward μ mX (F L) (kL L) -
      pinnedHistoryPushforward μ mX D₀ keep₀).variation) l (𝓝 0) := by
    refine pinnedHistoryPushforward_weightedVariation_tendsto_of_domination
      μ mX F D₀ kL keep₀ W V hD₀ hD₀i hk₀
      (hFi.mono fun L hL => ⟨(hDL L).indicator (hQ L), hL, hkL L, hW L⟩)
      hV (Eventually.of_forall hWeights) (fun p => ‖envelope p‖ₑ)
      (hasFiniteIntegral_iff_enorm.mp hEnv.2) ?_ ?_
    · filter_upwards [hR1,hGuard] with L hL hzL
      refine ae_of_all _ fun p => ?_
      have hGd0 : 0 ≤ Gd p := (norm_nonneg _).trans (hD₀b p)
      constructor
      · refine le_trans ?_ (hEnvPay p)
        rw [← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)) le_rfl
        rw [two_mul]
        exact add_le_add (hFbound L hL hzL p) (hD₀b p)
      · refine le_trans ?_ (hEnvPay p)
        rw [← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((hD₀b p).trans ?_)) le_rfl
        rw [two_mul]
        exact le_add_of_nonneg_right hGd0
    · refine ae_of_all _ fun p => ⟨?_, (hpt p).2.1⟩
      refine (hpt p).2.2.congr' ((hpt p).1.mono fun L hL => ?_)
      exact (indicator_of_mem (show p ∈ Q L from ⟨trivial, hL⟩) _).symm
  refine hCompare.congr' (hDLi.mono fun L hInt => ?_)
  haveI := hF L
  haveI := hRT L
  have hrow : nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L.1) j L.1) A pick H
      root χ ψ dirs keepSource anchor U factor =
      pinnedHistoryPushforward μ (mX.restrict (S L)) (DL L) (kL L) := by
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    change pinnedHistoryPushforward μ (Measure.pi fun _ => (volume : Measure (ℝ × ℝ)).restrict
      (Metric.closedBall 0 (σ * L.1 / 2))) _ _ = _
    rw [← Measure.restrict_pi_pi]
    rfl
  change (∫⁻ z, W L z ∂(pinnedHistoryPushforward μ mX (F L) (kL L) -
    pinnedHistoryPushforward μ mX D₀ keep₀).variation) =
    ∫⁻ z, W L z ∂(nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L.1) j L.1) A pick H
      root χ ψ dirs keepSource anchor U factor - pinnedHistoryPushforward μ mX D₀ keep₀).variation
  rw [hrow, pinnedHistoryPushforward_restrict_eq_indicator μ mX (hS L) (DL L) hInt]

/-- A retained subset has a signed weighted variation limit at a
convergent prescribed incoming ratio, using the same Wick histories on both sides. -/
theorem selectedPositionRetainedSubset_weightedVariation_tendsto_of_movingRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℝ → ℂ) (z₀ : ℂ)
      (hz : ‖z₀‖ < 1/4) (hzLim : Tendsto z atTop (𝓝 z₀))
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
            ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
          haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
              (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
          ∫⁻ z, referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * L.1)) κ (R • z)
            ∂(K.coefficient (selectedTorusGeometryAtRatio D (z L.1) j L.1) root dirs keepSource
                  U inputScale orderFactor -
                K.coefficient (nativePositionShellGeometryPAtRatio D j z₀) root dirs keepSource
                  U inputScale orderFactor).variation)
          (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hHist⟩ := selectedPositionPlacedHistory_weightedVariation_tendsto_of_movingRatio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j z z₀ hz hzLim r m f src β K root dirs hDirs keepSource hSlots U _ inputScale orderFactor
    D R κ hκ hcap hWin
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
  let ι := {L : ℝ // 0 < L}
  let W (L : ι) (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
    haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
    referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * L.1)) κ (R • z)
  let rowT (L : ι) (H : Hist) :=
    haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
    nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L.1) j L.1)
      A K.pick H root χ ψ dirs keepSource anchor U factor
  let rowP (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let row (L : ι) (H : Hist) := rowT L H - rowP H
  have hRow (H : Hist) : Tendsto (fun L => ∫⁻ z, W L z ∂(row L H).variation)
      (comap Subtype.val atTop) (𝓝 0) :=
    hHist i j z z₀ hz hzLim A K.pick rfl rfl H root χ ψ dirs hDirs keepSource anchor hSlots U factor
      κ hκ hcap hWin
  have hSum : Tendsto (fun L => ∑ H : Hist, ∫⁻ z, W L z ∂(row L H).variation)
      (comap Subtype.val atTop) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun H _ => hRow H)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun L => ?_)
  change (∫⁻ z, W L z ∂((∑ H : Hist, rowT L H) - ∑ H : Hist, rowP H).variation) ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ (row L)) le_rfl).trans_eq
    (lintegral_finsetSum_measure _ _ _)

/-- A retained subset has a signed weighted variation limit at a
prescribed incoming ratio, using the same Wick histories on both sides. -/
theorem selectedPositionRetainedSubset_weightedVariation_tendsto_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
      (hz : ‖z‖ < 1/4)
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
            ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
          haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
              (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
          ∫⁻ z, referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * L.1)) κ (R • z)
            ∂(K.coefficient (selectedTorusGeometryAtRatio D z j L.1) root dirs keepSource
                  U inputScale orderFactor -
                K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource
                  U inputScale orderFactor).variation)
          (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨κ₀,hκ₀,h⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto_of_movingRatio P
  exact ⟨κ₀,hκ₀,fun i z j hz => h i j (fun _ => z) z hz tendsto_const_nhds⟩

end TiltedIsing.Impl.Reference.Packet7R1
