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

import all TiltedIsing.Impl.Reference.PositionUniformHistoryVariation
import TiltedIsing.Impl.Reference.PositionPlaneSignedRatio

/-! # Weighted plane history comparison under a change in ratio -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For fixed plane words, a retained signed history is continuous in the
incoming ratio in the planar Steiner weight. Two varying ratios can be
compared directly even when their common cluster point is unreached. -/
theorem selectedPositionPlacedHistory_planeWeightedVariation_tendsto_of_ratio_sub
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
    ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] (g g' : ι → ℂ),
    (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
    (∀ a, ‖nativeStepRatio D (g' a) j‖ ≤ 1/2) →
    Tendsto (fun a => ‖nativeStepRatio D (g a) j - nativeStepRatio D (g' a) j‖) l (𝓝 0) →
    Tendsto (fun a : ι =>
      ∫⁻ z, referencePlanar_steinerWeight κ (R • z)
        ∂(nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g a) j)
            A pick H root χ ψ dirs keepSource anchor U factor -
          nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g' a) j)
            A pick H root χ ψ dirs keepSource anchor U factor).variation) l (𝓝 0) := by
  obtain ⟨B, κ₀, _, hκ₀, hLine⟩ := selectedOrdinaryLabelledPlacement_torusDomination_uniform P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j r q t m f src A pick hb hw H root χ ψ dirs hDirs keepSource anchor hSlots U
    _ factor D R κ hκ hcap hWin ι l _ _ g g' hz hz' hRatio
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let σ := packet7InitialRadius D / 2
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  have hR : 0 < R := by positivity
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
  let CP (a : ℂ) (p : Y × X) := nativeSquarePlanarPlacementCovariance D a j χ ψ (bl p) (wh p) dI eI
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
  have hD₀ (a : ℂ) (ha : ‖nativeStepRatio D a j‖ ≤ 1/2) : Measurable (D₀ a) := by
    have h := (measurable_nativePositionPlaneCovariance D a j ha χ ψ dI eI).comp hBW
    exact measurable_const.mul (measurable_const.mul (hBBF.comp h))
  have hD₀i (a : ℂ) (ha : ‖nativeStepRatio D a j‖ ≤ 1/2) :
      Integrable (D₀ a) (μ.variation.prod mX) :=
    hGdi.mono' (hD₀ a ha).aestronglyMeasurable (ae_of_all _ (hD₀b a ha))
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
  let W (z : (Fin t ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • z)
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
  have hWV (p : Y × X) : W (keep₀ p) ≤ V p := by
    have he : R • keep₀ p = referenceUV_reanchor anchor (R • ret p) := by
      funext z
      exact smul_sub R _ _
    change referencePlanar_steinerWeight κ (R • keep₀ p) ≤ V p
    rw [he]
    exact nativePositionPlanarSteinerWeight_reanchor_le κ hκ anchor _
  have hContinuous : Continuous (fun C => factor * dens C) :=
    continuous_const.mul
      (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val)
  have hPoint (p : Y × X) : Tendsto (fun L => ‖D₀ (g L) p - D₀ (g' L) p‖ₑ) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    let a := min ε 1
    have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have ha' : 0 < a.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' ha
    obtain ⟨δ, hδ, hδ'⟩ := nativeSquarePlanarPlacement_signed_sub_le_of_ratio_close D j χ ψ dI eI
      (fun C => factor * dens C) hContinuous a.toReal ha'
    filter_upwards [hRatio.eventually (gt_mem_nhds hδ)] with L hL
    simp only [D₀, one_mul, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hδ' (g L) (g' L) (hz L) (hz' L) hL.le (bl p) (wh p))).trans
      (by rw [ENNReal.ofReal_toReal ha]; exact min_le_left _ _)
  refine pinnedHistoryPushforward_weightedVariation_tendsto_of_varyingDensity
    μ mX (fun L => D₀ (g L)) (fun L => D₀ (g' L)) (fun _ => keep₀) keep₀ (fun _ => W) V hk₀
    (Eventually.of_forall fun L => ⟨hD₀ (g L) (hz L), hD₀i (g L) (hz L),
      hD₀ (g' L) (hz' L), hD₀i (g' L) (hz' L), hk₀, hW⟩)
    hV (Eventually.of_forall fun _ p => ⟨hWV p, hWV p⟩) (fun p => ‖envelope p‖ₑ)
    (hasFiniteIntegral_iff_enorm.mp hEnv.2) ?_ ?_
  · refine Eventually.of_forall fun L => ae_of_all _ fun p => ?_
    have hGd0 := (norm_nonneg _).trans (hD₀b (g' L) (hz' L) p)
    constructor
    · refine le_trans ?_ (hEnvPay p)
      rw [← ofReal_norm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)) le_rfl
      rw [two_mul]
      exact add_le_add (hD₀b (g L) (hz L) p) (hD₀b (g' L) (hz' L) p)
    · refine le_trans ?_ (hEnvPay p)
      rw [← ofReal_norm, two_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((hD₀b (g' L) (hz' L) p).trans
        (le_add_of_nonneg_right hGd0))) le_rfl
  · exact ae_of_all _ fun p => ⟨hPoint p, Eventually.of_forall fun _ => rfl⟩

end TiltedIsing.Impl.Reference.Packet7R1
