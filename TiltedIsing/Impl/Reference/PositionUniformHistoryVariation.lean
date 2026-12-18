-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlacedHistoryVariation
import TiltedIsing.Impl.Reference.PositionUniformPlacementLimit
import TiltedIsing.Impl.Reference.PositionVaryingHistoryVariation
import TiltedIsing.Impl.Reference.PositionUniformLineEnvelope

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

/-! # Weighted period comparison of a placed shell history -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem weightedTorusHistoryEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (iChart : W.weights × DressedSourceParameter s.val b) (j : ℕ)
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ} (A : GaussianOccurrenceFamily V (q+q+k))
    (Sf : Finset (ForestPair V)) (H : ContractionHistory q Sf.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (hde : ∀ h, (d (jetKernelOneStepHistoryBlackEmbedding H h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H h)).length ≤ 4)
    (κ κ₀ : ℝ) (hκ : 0 ≤ κ) (hcap : κ ≤ κ₀)
    (B : ℝ) (Hdom : ∀ a : ℕ, a ≤ 4 → ∃ G : ℝ × ℝ → ℝ,
      Continuous G ∧ (∀ y, 0 ≤ G y) ∧
      (∀ k, 0 ≤ k → k ≤ κ₀ → (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight k
        ((((2 : ℝ)^j)⁻¹) • x) (0 : ℝ × ℝ)) * ENNReal.ofReal (G x)) ≤
        ENNReal.ofReal (B * (((2 : ℝ)^j)⁻¹)^a / ((2 : ℝ)^j)⁻¹)) ∧
      ∀ g : ℂ, ‖nativeStepRatio (packet7C3SelectedChart P iChart) g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 1 ≤ ((2 : ℝ)^j)⁻¹ * L →
        ∀ {n : ℕ} (χ ψ : Fin n → Bool) (u v : Fin n → ℝ × ℝ)
          (d e : Fin n → List (Fin 2)) (i h : Fin n),
          (d i).length + (e h).length = a →
          v h - u i ∈ Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius
            (packet7C3SelectedChart P iChart) / 2 * L / 2) →
          ‖nativeOrdinaryLabelledPlacementCovariance (packet7C3SelectedChart P iChart)
            g j L χ ψ u v d e i h‖ ≤ G (v h - u i))
    {Y : Type*} (u v : Y × (Fin Sf.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hDisp : ∀ p h, v p (jetKernelOneStepHistoryWhiteEmbedding H h) -
      u p (jetKernelOneStepHistoryBlackEmbedding H h) = p.2 h) :
    let D := packet7C3SelectedChart P iChart
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    ∃ G : (Fin Sf.toList.length → ℝ × ℝ) → ℝ, (∀ x, 0 ≤ G x) ∧
      Integrable G (Measure.pi fun _ => volume) ∧
      Integrable (fun x => (∏ h, referenceUV_steinerEdgeWeight κ (R • x h) (0 : ℝ × ℝ)) * G x)
        (Measure.pi fun _ => volume) ∧
      ∀ g : ℂ, ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ L : ℝ, 0 < L → 1 ≤ R * L → ∀ p,
        (∀ h, p.2 h ∈ Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2)) →
        ‖nativePositionHistoryDensity A
          (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) Sf H‖ ≤
            G p.2 := by
  intro D R
  let n := Sf.toList.length
  let Bk := jetKernelOneStepHistoryBlackEmbedding H
  let Wk := jetKernelOneStepHistoryWhiteEmbedding H
  have hGex (h : Fin n) := Hdom _ (hde h)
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
  intro g hz L hL hRL p hp
  have hdens := norm_nativePositionTorusHistoryDensity_le D g j hL hz A χ ψ (u p) (v p) d e Sf H
  have hprod : ‖contractionCovarianceProduct
      (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) H‖ ≤
      ∏ h, G h (p.2 h) := by
    rw [jetKernelOneStep_history_covariance_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun h _ => ?_
    have hmem : v p (Wk h) - u p (Bk h) ∈
        Metric.closedBall (0 : ℝ × ℝ) (packet7InitialRadius D / 2 * L / 2) := by
      rw [hDisp]
      exact hp h
    have := hGdom h g hz hRL χ ψ (u p) (v p) d e (Bk h) (Wk h) rfl hmem
    rwa [hDisp] at this
  calc
    _ ≤ _ := hdens
    _ ≤ (∏ h, G h (p.2 h)) * Res := by gcongr
    _ = _ := mul_comm _ _

open scoped Classical in
/-- On each fixed history of the frozen input, weighted torus–plane variation
tends to zero along large periods, even when the guarded coupling varies. -/
theorem selectedPositionPlacedHistory_weightedVariation_tendsto_of_varyingCoupling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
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
    ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
      (side : ι → {L : ℝ // 0 < L}) (g : ι → ℂ),
    Tendsto (fun a => (side a).val) l atTop →
    (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
    Tendsto (fun a : ι =>
        let L := side a
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        ∫⁻ z, referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * L.1)) κ (R • z)
          ∂(nativePositionPlacedHistoryRow (nativePositionShellGeometryT D (g a) j L.1)
              A pick H root χ ψ dirs keepSource anchor U factor -
            nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g a) j)
              A pick H root χ ψ dirs keepSource anchor U factor).variation)
      l (𝓝 0) := by
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedOrdinaryLabelledPlacement_torusDomination_uniform P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j r q t m f src A pick hb hw H root χ ψ dirs hDirs keepSource anchor hSlots U
    _ factor D R κ hκ hcap hWin ι l _ _ side g hSide hz
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let σ := packet7InitialRadius D / 2
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  have hR : 0 < R := by positivity
  have hF (L : ι) : Fact (0 < σ * (side L).val) := ⟨mul_pos hσ (side L).property⟩
  have hTat : Tendsto (fun L : ι => σ * (side L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos hσ).2 hSide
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
  let S (L : ι) : Set X := Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) (σ * (side L).val / 2)
  let CL (L : ι) (p : Y × X) :=
    nativeOrdinaryLabelledPlacementCovariance D (g L) j (side L).val χ ψ (bl p) (wh p) dI eI
  let CP (a : ℂ) (p : Y × X) := nativeSquarePlanarPlacementCovariance D a j χ ψ (bl p) (wh p) dI eI
  let DL (L : ι) (p : Y × X) : ℂ :=
    haveI := hF L
    referenceUV_liftSign (referenceUV_wrapImages (σ * (side L).val) anchor (ret p)) *
      (factor * dens (CL L p))
  let kL (L : ι) (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    haveI := hF L
    referenceUV_wrapReanchor (σ * (side L).val) anchor (ret p)
  let D₀ (a : ℂ) (p : Y × X) : ℂ := 1 * (factor * dens (CP a p))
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
    have h := (measurable_nativeOrdinaryLabelledPlacementCovariance D (g L) j (side L).property χ ψ dI eI).comp hBW
    exact h
  have hCP (L : ι) : Measurable (CP (g L)) := by
    have h := (measurable_nativePositionPlaneCovariance D (g L) j (hz L) χ ψ dI eI).comp hBW
    exact h
  have hDL (L : ι) : Measurable (DL L) := by
    have := hF L
    exact ((measurable_of_countable (fun a : (Fin t ⊕ Fin m) → ℤ × ℤ => referenceUV_liftSign a)).comp
      ((referenceUV_wrapImages_measurable (σ * (side L).val) anchor).comp hRet)).mul
        (measurable_const.mul (hBBF.comp (hCL L)))
  have hkL (L : ι) : Measurable (kL L) := by
    have := hF L
    exact (referenceUV_wrapReanchor_measurable (σ * (side L).val) anchor).comp hRet
  have hD₀ (L : ι) : Measurable (D₀ (g L)) :=
    measurable_const.mul (measurable_const.mul (hBBF.comp (hCP L)))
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
    weightedTorusHistoryEnvelope P i j A H.1.val H.2.val χ ψ dI eI hn κ κ₀ hκ hcap B (hLine i j) bl wh hDisp
  let Gd (p : Y × X) : ℝ := ‖factor‖ * (1 * G p.2)
  have hGdi : Integrable Gd (μ.variation.prod mX) :=
    ((integrable_const (1 : ℝ)).mul_prod hGi).const_mul _
  have hDLbound (L : ι) (hL : 1 ≤ R * (side L).val) (p : Y × X) (hp : p.2 ∈ S L) :
      ‖DL L p‖ ≤ Gd p := by
    have := hF L
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages (σ * (side L).val) anchor (ret p))‖ = 1 := by
      rcases referenceUV_wrapSign_one_or_neg_one
        (referenceUV_wrapImages (σ * (side L).val) anchor (ret p)) with h1 | h1 <;> simp [h1]
    change ‖_ * (factor * dens (CL L p))‖ ≤ _
    rw [norm_mul, hsign, one_mul, norm_mul]
    simpa only [Gd, one_mul] using
      mul_le_mul_of_nonneg_left (hGdom (g L) (hz L) (side L).val (side L).property hL p fun h => hp h (Set.mem_univ _))
        (norm_nonneg _)
  have hSpt (p : Y × X) : ∀ᶠ L in l, p.2 ∈ S L := by
    filter_upwards [hTat.eventually_ge_atTop (2 * ∑ h, ‖p.2 h‖)] with L hL
    intro h _
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Finset.single_le_sum (f := fun h => ‖p.2 h‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ h)
    linarith
  have hWrap (p : Y × X) := hTat.eventually (referenceUV_wrap_eventually_planar anchor (ret p))
  have hpt (p : Y × X) : Tendsto (fun L => ‖DL L p - D₀ (g L) p‖ₑ) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    let b := ∑ i : Fin q, ∑ k : Fin q, ‖σ⁻¹ • (wh p k - bl p i)‖
    let E := (min ε 1).toReal
    have hE : 0 < E := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    have hContinuous : Continuous (fun C => factor * dens C) :=
      continuous_const.mul
        (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val)
    have hPlace := hSide.eventually (eventually_nativeSquarePlacement_signed_sub_le D j χ ψ dI eI
      (fun C => factor * dens C) hContinuous b E hE)
    filter_upwards [hWrap p, hPlace] with L hL hB
    have hsign := (hL (hF L)).2.2.1
    change ‖referenceUV_liftSign _ * (factor * dens (CL L p)) -
      1 * (factor * dens (CP (g L) p))‖ₑ ≤ ε
    rw [hsign, one_mul, one_mul, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hB (g L) (hz L) (bl p) (wh p) ?_)).trans ?_
    · intro i k
      exact (Finset.single_le_sum (fun k _ => norm_nonneg (σ⁻¹ • (wh p k - bl p i)))
        (Finset.mem_univ k)).trans (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg (σ⁻¹ • (wh p k - bl p i)))
          (Finset.mem_univ i))
    · rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
      exact min_le_left _ _
  -- dominated convergence
  have hR1 : ∀ᶠ L in l, 1 ≤ R * (side L).val :=
    ((tendsto_const_mul_atTop_of_pos hR).2 hSide).eventually_ge_atTop 1
  have hS (L : ι) : MeasurableSet (S L) :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hDLi : ∀ᶠ L in l, Integrable (DL L) (μ.variation.prod (mX.restrict (S L))) := by
    filter_upwards [hR1] with L hL
    have hres : μ.variation.prod (mX.restrict (S L)) =
        (μ.variation.prod mX).restrict (Set.univ ×ˢ S L) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hres]
    refine (hGdi.restrict (s := Set.univ ×ˢ S L)).mono' (hDL L).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (hS L))] with p hp
    exact hDLbound L hL p hp.2
  have hD₀b (a : ℂ) (ha : ‖nativeStepRatio D a j‖ ≤ 1/2) (p : Y × X) :
      ‖D₀ a p‖ ≤ Gd p := by
    let l₀ : Filter {L : ℝ // 0 < L} := comap Subtype.val atTop
    have : l₀.NeBot := comap_val_atTop_neBot
    have hcov := (tendsto_nativeSquarePlacementCovariance D a j ha χ ψ (bl p) (wh p) dI eI).comp
      (show Tendsto (fun L : {L : ℝ // 0 < L} => L.val) l₀ atTop from tendsto_comap)
    have hDen : Tendsto (fun L : {L : ℝ // 0 < L} =>
        factor * dens (nativeOrdinaryLabelledPlacementCovariance D a j L.val χ ψ (bl p) (wh p) dI eI))
        l₀ (𝓝 (factor * dens (CP a p))) :=
      tendsto_const_nhds.mul (((continuous_nativePositionHistoryDensity A H.1.val H.1.property
        H.2.val).tendsto _).comp hcov)
    simp only [D₀, one_mul]
    apply le_of_tendsto hDen.norm
    have hAt : Tendsto (fun L : {L : ℝ // 0 < L} => L.val) l₀ atTop := tendsto_comap
    filter_upwards [hAt.eventually_ge_atTop (R⁻¹),
      hAt.eventually_ge_atTop (2 * (∑ h, ‖p.2 h‖) / σ)] with L hR₁ hLoc
    rw [norm_mul]
    have hRL : 1 ≤ R * L.val := by
      simpa only [mul_inv_cancel₀ hR.ne'] using mul_le_mul_of_nonneg_left hR₁ hR.le
    have hh h : p.2 h ∈ closedBall (0 : ℝ × ℝ) (σ * L.val / 2) := by
      rw [mem_closedBall_zero_iff]
      have := Finset.single_le_sum (f := fun h => ‖p.2 h‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ h)
      nlinarith [(div_le_iff₀ hσ).mp hLoc]
    simpa only [Gd, one_mul] using
      mul_le_mul_of_nonneg_left (hGdom a ha L.val L.property hRL p hh) (norm_nonneg _)
  have hD₀i (L : ι) : Integrable (D₀ (g L)) (μ.variation.prod mX) :=
    hGdi.mono' (hD₀ L).aestronglyMeasurable (ae_of_all _ (hD₀b (g L) (hz L)))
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
  let T (L : ι) := σ * (side L).val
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
  have hFbound (L : ι) (hL : 1 ≤ R * (side L).val) (p : Y × X) : ‖F L p‖ ≤ Gd p := by
    by_cases hp : p ∈ Q L
    · rw [show F L p = DL L p from indicator_of_mem hp _]
      exact hDLbound L hL p hp.2
    · rw [show F L p = 0 from indicator_of_notMem hp _, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg zero_le_one (hG0 _))
  have hCompare : Tendsto (fun L => ∫⁻ z, W L z ∂(pinnedHistoryPushforward μ mX (F L) (kL L) -
      pinnedHistoryPushforward μ mX (D₀ (g L)) keep₀).variation) l (𝓝 0) := by
    refine pinnedHistoryPushforward_weightedVariation_tendsto_of_varyingDensity
      μ mX F (fun L => D₀ (g L)) kL keep₀ W V hk₀
      (hFi.mono fun L hL => ⟨(hDL L).indicator (hQ L), hL, hD₀ L, hD₀i L, hkL L, hW L⟩)
      hV (Eventually.of_forall hWeights) (fun p => ‖envelope p‖ₑ)
      (hasFiniteIntegral_iff_enorm.mp hEnv.2) ?_ ?_
    · filter_upwards [hR1] with L hL
      refine ae_of_all _ fun p => ?_
      have hGd0 : 0 ≤ Gd p := (norm_nonneg _).trans (hD₀b (g L) (hz L) p)
      constructor
      · refine le_trans ?_ (hEnvPay p)
        rw [← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)) le_rfl
        rw [two_mul]
        exact add_le_add (hFbound L hL p) (hD₀b (g L) (hz L) p)
      · refine le_trans ?_ (hEnvPay p)
        rw [← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((hD₀b (g L) (hz L) p).trans ?_)) le_rfl
        rw [two_mul]
        exact le_add_of_nonneg_right hGd0
    · refine ae_of_all _ fun p => ⟨?_, (hWrap p).mono fun L hL => (hL (hF L)).1⟩
      refine (hpt p).congr' ((hSpt p).mono fun L hL => ?_)
      change _ = ‖F L p - D₀ (g L) p‖ₑ
      rw [show F L p = DL L p from indicator_of_mem (show p ∈ Q L from ⟨trivial, hL⟩) _]
  refine hCompare.congr' (hDLi.mono fun L hInt => ?_)
  haveI := hF L
  haveI := hRT L
  have hrow : nativePositionPlacedHistoryRow (nativePositionShellGeometryT D (g L) j (side L).val) A pick H
      root χ ψ dirs keepSource anchor U factor =
      pinnedHistoryPushforward μ (mX.restrict (S L)) (DL L) (kL L) := by
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    change pinnedHistoryPushforward μ (Measure.pi fun _ => (volume : Measure (ℝ × ℝ)).restrict
      (Metric.closedBall 0 (σ * (side L).val / 2))) _ _ = _
    rw [← Measure.restrict_pi_pi]
    rfl
  change (∫⁻ z, W L z ∂(pinnedHistoryPushforward μ mX (F L) (kL L) -
    pinnedHistoryPushforward μ mX (D₀ (g L)) keep₀).variation) =
    ∫⁻ z, W L z ∂(nativePositionPlacedHistoryRow (nativePositionShellGeometryT D (g L) j (side L).val) A pick H
      root χ ψ dirs keepSource anchor U factor - pinnedHistoryPushforward μ mX (D₀ (g L)) keep₀).variation
  rw [hrow, pinnedHistoryPushforward_restrict_eq_indicator μ mX (hS L) (DL L) hInt]

end TiltedIsing.Impl.Reference.Packet7R1
