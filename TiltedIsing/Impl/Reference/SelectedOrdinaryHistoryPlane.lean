-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumTorusPlacementLimit
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedLimit
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusLimit
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import Mathlib.Tactic

/-! # Variation transport for a signed native ordinary history -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- For a fixed ordinary history in oriented central-line coordinates,
the signed finite-period coefficient converges in variation to the
planar coefficient. The image sign multiplies the same Wick density
that enters the retained-position map. The input uses the product of
the signed relative-position measures (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeOrdinaryHistory_pinnedCoefficient_pair_tendsto
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q n d t : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (U : ℝ → ∀ i, VectorMeasure (X i) ℂ) (Uplane : ∀ i, VectorMeasure (X i) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (Uplane i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (Uplane i)) atTop (𝓝 0))
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → ℤˣ)
    (s : ℝ) (hs : 0 < s) (c : ℂ) (anchor : Fin t ⊕ Fin 0) :
    let Y := Fin S.toList.length → ℝ × ℝ
    let Z := (∀ i, X i) × Y
    ∀ (b w : Z → Fin q → ℝ × ℝ) (out : Z → (Fin t ⊕ Fin 0) → ℝ × ℝ),
      (∀ i, Measurable (fun x => b x i)) → (∀ i, Measurable (fun x => w x i)) →
      Measurable out →
      (∀ x i, b x (jetKernelOneStepHistoryBlackEmbedding H i) -
        w x (jetKernelOneStepHistoryWhiteEmbedding H i) = x.2 i) →
      let T (L : ℝ) := s*L
      let B (x : Z) (i : Fin q) := (χ i, b x i)
      let E (x : Z) (i : Fin q) := (ψ i, w x i)
      let sign (L : ℝ) (x : Z) :=
        if hT : 0 < T L then
          letI : Fact (0 < T L) := ⟨hT⟩
          c * referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (out x))
        else 0
      let keep (L : ℝ) (x : Z) :=
        if hT : 0 < T L then
          letI : Fact (0 < T L) := ⟨hT⟩
          referenceUV_wrapReanchor (T L) anchor (out x)
        else 0
      let DL (L : ℝ) := {x : Z | ‖x.2‖ ≤ L/2}.indicator fun x =>
        sign L x * referenceUV_markedDensity A id id e
          (nativeReceivingPlacementCovariance D g j L (B x) (E x)) u S H
      let Dplane (x : Z) := c * referenceUV_markedDensity A id id e
        (absorbedPlanarShellCovariance (packet7C3Parameters D) (packet7InitialRadius D)
          j (nativeStepRatio D g j) (B x) (E x)) u S H
      let keepPlane (x : Z) (l : Fin t ⊕ Fin 0) := out x l - out x anchor
      let m := Measure.pi (fun _ : Fin S.toList.length => (volume : Measure (ℝ × ℝ)))
      let ν (L : ℝ) := pinnedHistoryPushforward (referenceUV_coefficientProduct (U L)) m (DL L) (keep L)
      let νplane := pinnedHistoryPushforward (referenceUV_coefficientProduct Uplane) m Dplane keepPlane
      Tendsto (fun L => VectorMeasure.etvDist (ν L) νplane) atTop (𝓝 0) ∧
      IsFiniteMeasure νplane.variation ∧
      ∀ᶠ L : ℝ in atTop, IsFiniteMeasure (ν L).variation ∧
        ∀ (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ), Measurable F → ∀ K : ℝ, (∀ y, ‖F y‖ ≤ K) →
          (∫ᵛ o, F o ∂[ContinuousLinearMap.mul ℝ ℂ; ν L]) =
            ∫ᵛ y, (∫ z, F (keep L (y,z)) * DL L (y,z) ∂m)
              ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (U L)] := by
  intro Y Z b w out hb hw hOut hLines T B E sign keep DL Dplane keepPlane m ν νplane
  have hT : Tendsto T atTop atTop := tendsto_id.const_mul_atTop hs
  have hWrap (x : Z) : ∀ᶠ L : ℝ in atTop, ∀ hP : 0 < T L,
      let : Fact (0 < T L) := ⟨hP⟩
      referenceUV_wrapReanchor (T L) anchor (out x) = keepPlane x := by
    have hTop : Tendsto (fun L => T L/2) atTop atTop := hT.atTop_div_const (by norm_num)
    have hpos : ∀ᶠ L : ℝ in atTop, ∀ l, ‖keepPlane x l‖ < T L/2 := by
      rw [Filter.eventually_all]
      exact fun l => hTop.eventually (eventually_gt_atTop _)
    filter_upwards [hpos] with L hL hP
    let : Fact (0 < T L) := ⟨hP⟩
    funext l
    exact squareCellLift_eq_of_norm_lt (T L) _ (hL l)
  have hSign (L : ℝ) : Measurable (sign L) := by
    unfold sign
    split_ifs with hP
    · let : Fact (0 < T L) := ⟨hP⟩
      exact (((measurable_of_countable referenceUV_liftSign).comp
        ((referenceUV_wrapImages_measurable (T L) anchor).comp hOut))).const_mul c
    · exact measurable_const
  have hKeep (L : ℝ) : Measurable (keep L) := by
    unfold keep
    split_ifs with hP
    · let : Fact (0 < T L) := ⟨hP⟩
      exact (referenceUV_wrapReanchor_measurable (T L) anchor).comp hOut
    · exact measurable_const
  have hKeepPlane : Measurable keepPlane :=
    Measurable.of_eval fun l =>
      ((measurable_pi_apply l).comp hOut).sub ((measurable_pi_apply anchor).comp hOut)
  have hkeep (x : Z) : ∀ᶠ L : ℝ in atTop, keep L x = keepPlane x := by
    filter_upwards [hWrap x, hT.eventually (eventually_gt_atTop 0)] with L hw hP
    exact (dite_eq_left hP).trans (hw hP)
  have hSignNorm (L : ℝ) (x : Z) : ‖sign L x‖ ≤ ‖c‖ := by
    unfold sign
    split_ifs with hP
    · let : Fact (0 < T L) := ⟨hP⟩
      have he : ‖referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (out x))‖ = 1 := by
        rw [← toReal_enorm, referenceUV_liftSign_enorm, ENNReal.toReal_one]
      simp only [norm_mul, he, mul_one, le_rfl]
    · simp
  have hSignLim (x : Z) : Tendsto (fun L => sign L x) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hWrap x, hT.eventually (eventually_gt_atTop 0)] with L hw hP
    let : Fact (0 < T L) := ⟨hP⟩
    have hImg : referenceUV_wrapImages (T L) anchor (out x) = 0 := by
      funext l
      change referenceUV_liftImageIndex (T L) (keepPlane x l)
        (referenceUV_wrapReanchor (T L) anchor (out x) l) = _
      rw [hw hP]
      simp [referenceUV_liftImageIndex]
    rw [show sign L x = _ from dite_eq_left hP, hImg]
    simp [referenceUV_liftSign, referenceDensityTorusImageSign]
  obtain ⟨κ, hκ, cap⟩ := nativeReceiving_centralPlacement_dominated D
  obtain ⟨G, hG, hDlm, hDom, hLim⟩ := cap g j hz 0 0 le_rfl hκ.le le_rfl (by positivity)
    A e u S hS H χ ψ b w hb hw hLines sign (fun _ => c) (fun _ => ‖c‖)
    (fun _ => norm_nonneg _) hSign
    (fun L x => by simpa [referenceUV_steinerEdgeWeight] using hSignNorm L x) hSignLim
  have (L : ℝ) : IsFiniteMeasure (referenceUV_coefficientProduct (U L)).variation :=
    referenceUV_coefficientProduct_finite (U L)
  have : IsFiniteMeasure (referenceUV_coefficientProduct Uplane).variation := referenceUV_coefficientProduct_finite Uplane
  have hProd : Tendsto (fun L => VectorMeasure.etvDist (referenceUV_coefficientProduct (U L))
      (referenceUV_coefficientProduct Uplane)) atTop (𝓝 0) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro seq hseq
    have (k : ℕ) (i : Fin r) : IsFiniteMeasure ((U ∘ seq) k i).variation :=
      inferInstanceAs (IsFiniteMeasure (U (seq k) i).variation)
    exact referencePlanar_coefficientProduct_variation_tendsto (U ∘ seq) Uplane
      (fun i => (hU i).comp hseq)
  have hEnv := hG.const_mul ‖c‖
  have hPlaneM : Measurable Dplane := measurable_of_tendsto_metrizable' atTop hDlm
    (tendsto_pi_nhds.mpr hLim)
  have hFinite (μ : VectorMeasure (∀ i, X i) ℂ) [IsFiniteMeasure μ.variation]
      (F : Z → ℂ) (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ ‖c‖ * G p.2) :
      Integrable F (μ.variation.prod m) := by
    have h := (integrable_const (μ := μ.variation) (1 : ℝ)).mul_prod hEnv
    exact h.mono' hF.aestronglyMeasurable (ae_of_all _ fun p => by
      simpa only [Function.uncurry_apply_pair, one_mul] using hB p)
  have hPlaneI : Integrable Dplane ((referenceUV_coefficientProduct Uplane).variation.prod m) :=
    hFinite _ _ hPlaneM fun p => le_of_tendsto (hLim p).norm (hDom.mono fun _ hL => hL p)
  refine ⟨pinnedHistoryPushforward_etvDist_tendsto _ _ hProd m DL Dplane hDlm
    (fun y => ‖c‖ * G y) hEnv hDom hLim keep keepPlane hKeep hKeepPlane hkeep,
    (pinnedHistoryPushforward_spec _ m _ hPlaneM hPlaneI keepPlane hKeepPlane).1, ?_⟩
  filter_upwards [hDom] with L hL
  have h := pinnedHistoryPushforward_spec (referenceUV_coefficientProduct (U L)) m (DL L)
    (hDlm L) (hFinite _ _ (hDlm L) hL) (keep L) (hKeep L)
  exact ⟨h.1,h.2.2⟩

/-- The signed finite-period history converges in total variation on
the same retained-coordinate carrier as the plane history. -/
theorem nativeOrdinaryHistory_pinnedCoefficient_tendsto
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q n d t : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (U : ℝ → ∀ i, VectorMeasure (X i) ℂ) (Uplane : ∀ i, VectorMeasure (X i) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (Uplane i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (Uplane i)) atTop (𝓝 0))
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → ℤˣ)
    (s : ℝ) (hs : 0 < s) (c : ℂ) (anchor : Fin t ⊕ Fin 0) :
    let Y := Fin S.toList.length → ℝ × ℝ
    let Z := (∀ i, X i) × Y
    ∀ (b w : Z → Fin q → ℝ × ℝ) (out : Z → (Fin t ⊕ Fin 0) → ℝ × ℝ),
      (∀ i, Measurable (fun x => b x i)) → (∀ i, Measurable (fun x => w x i)) →
      Measurable out →
      (∀ x i, b x (jetKernelOneStepHistoryBlackEmbedding H i) -
        w x (jetKernelOneStepHistoryWhiteEmbedding H i) = x.2 i) →
      let T (L : ℝ) := s*L
      let B (x : Z) (i : Fin q) := (χ i, b x i)
      let E (x : Z) (i : Fin q) := (ψ i, w x i)
      let sign (L : ℝ) (x : Z) :=
        if hT : 0 < T L then
          letI : Fact (0 < T L) := ⟨hT⟩
          c * referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (out x))
        else 0
      let keep (L : ℝ) (x : Z) :=
        if hT : 0 < T L then
          letI : Fact (0 < T L) := ⟨hT⟩
          referenceUV_wrapReanchor (T L) anchor (out x)
        else 0
      let DL (L : ℝ) := {x : Z | ‖x.2‖ ≤ L/2}.indicator fun x =>
        sign L x * referenceUV_markedDensity A id id e
          (nativeReceivingPlacementCovariance D g j L (B x) (E x)) u S H
      let Dplane (x : Z) := c * referenceUV_markedDensity A id id e
        (absorbedPlanarShellCovariance (packet7C3Parameters D) (packet7InitialRadius D)
          j (nativeStepRatio D g j) (B x) (E x)) u S H
      let keepPlane (x : Z) (l : Fin t ⊕ Fin 0) := out x l - out x anchor
      let m := Measure.pi (fun _ : Fin S.toList.length => (volume : Measure (ℝ × ℝ)))
      let ν (L : ℝ) := pinnedHistoryPushforward (referenceUV_coefficientProduct (U L)) m (DL L) (keep L)
      let νplane := pinnedHistoryPushforward (referenceUV_coefficientProduct Uplane) m Dplane keepPlane
      Tendsto (fun L => VectorMeasure.etvDist (ν L) νplane) atTop (𝓝 0) := by
  intro Y Z b w out hb hw hOut hLines
  exact (nativeOrdinaryHistory_pinnedCoefficient_pair_tendsto D g j hz U Uplane hU
    A e u S hS H χ ψ s hs c anchor b w out hb hw hOut hLines).1

end TiltedIsing.Impl.Reference.Packet7R1
