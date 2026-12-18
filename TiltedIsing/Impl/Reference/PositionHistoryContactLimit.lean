-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import all TiltedIsing.Impl.Reference.ContinuumPinnedPair
import Mathlib.Tactic

/-! # Dominated convergence for pinned history pushforwards

A pinned history row is the pushforward of a signed density on the product of
the incoming coefficient variation with a translation measure. Tested against
a measurable function whose pullback times the density is integrable, it is the
Bochner integral of the pulled-back test times the density and the
Radon–Nikodym phase of the incoming coefficient. On a family of restricted
translation measures (the torus balls) this gives dominated convergence of the
tested rows to the tested plane row, with one dominating function on the plane
product. The two kinds of contact used by the kinetic label (coincident mass
and first moment of the moving field) are written as tests of the row, in
both trim geometries. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The Radon–Nikodym phase of a finite complex measure has norm at most one
almost everywhere on any product with its variation. -/
theorem ae_norm_rnDeriv_prod_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m] :
    ∀ᵐ p : X × Y ∂μ.variation.prod m, ‖ComplexMeasure.rnDeriv μ μ.variation p.1‖ ≤ 1 := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := μ.variation) (ν := m)).ae_eq_comp
    (enorm_complex_rnDeriv_variation μ)
  filter_upwards [h] with p hp
  simpa only [Function.comp_apply, toReal_enorm, ENNReal.toReal_one] using
    le_of_eq (congrArg ENNReal.toReal hp)

theorem measurable_complexRnDeriv {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) :
    Measurable (ComplexMeasure.rnDeriv μ μ.variation) := by
  apply measurable_of_re_im
  · exact SignedMeasure.measurable_rnDeriv _ _
  · exact SignedMeasure.measurable_rnDeriv _ _

/-- **Tested pinned row, integrable test.** -/
theorem pinnedHistoryPushforward_integral_eq {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (_hm : Measurable D) (hi : Integrable D (μ.variation.prod m))
    (keep : X × Y → Z) (hk : Measurable keep) (T : Z → ℂ) (hT : Measurable T)
    (hTi : Integrable (fun p => T (keep p) * D p) (μ.variation.prod m)) :
    (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ; pinnedHistoryPushforward μ m D keep]) =
      ∫ p, T (keep p) * (D p * ComplexMeasure.rnDeriv μ μ.variation p.1)
        ∂(μ.variation.prod m) := by
  let a := ComplexMeasure.rnDeriv μ μ.variation
  let M := μ.variation.prod m
  let F (p : X × Y) := D p * a p.1
  have ha : Measurable a := measurable_complexRnDeriv μ
  have ha₁ := ae_norm_rnDeriv_prod_le_one μ m
  have hA : AEStronglyMeasurable (fun p : X × Y => a p.1) M :=
    (ha.comp measurable_fst).aestronglyMeasurable
  have hFi : Integrable F M := hi.mul_bdd hA ha₁
  have hTF : Integrable (fun p => (T ∘ keep) p * F p) M := by
    refine (hTi.mul_bdd hA ha₁).congr (ae_of_all _ fun p => ?_)
    simp only [F, Function.comp_apply, mul_assoc]
  have hvar : (M.withDensityᵥ F).variation = M.withDensity (fun p => ‖F p‖ₑ) :=
    Measure.variation_withDensityᵥ hFi
  have hI : (M.withDensityᵥ F).Integrable (T ∘ keep) := by
    change Integrable (T ∘ keep) (M.withDensityᵥ F).variation
    rw [hvar]
    refine ⟨(hT.comp hk).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_withDensity_eq_lintegral_mul₀
      (hFi.1.enorm) (hT.comp hk).enorm.aemeasurable]
    have h := hasFiniteIntegral_iff_enorm.mp hTF.2
    refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) h
    simp only [Pi.mul_apply, Function.comp_apply, enorm_mul]
    ring
  change (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ; (M.withDensityᵥ F).map keep]) = _
  rw [VectorMeasure.integral_map hk hT.aestronglyMeasurable hI]
  exact referenceUV_pair_withDensityᵥ_of_integrable M F hFi (T ∘ keep) (hT.comp hk) hI hTF

/-- **Dominated convergence of tested pinned rows.** Translation measures
restricted to measurable sets `S L`, one dominating function on the full
product, and pointwise convergence on points eventually in `S L`. -/
theorem tendsto_pinnedHistoryPushforward_integral {ι X Y Z : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (S : ι → Set Y) (D : ι → X × Y → ℂ) (keep : ι → X × Y → Z) (T : ι → Z → ℂ)
    (D₀ : X × Y → ℂ) (keep₀ : X × Y → Z) (T₀ : Z → ℂ)
    (hD : ∀ᶠ L in l, MeasurableSet (S L) ∧ Measurable (D L) ∧
      Integrable (D L) (μ.variation.prod (m.restrict (S L))) ∧ Measurable (keep L) ∧
      Measurable (T L))
    (hD₀ : Measurable D₀) (hD₀i : Integrable D₀ (μ.variation.prod m))
    (hk₀ : Measurable keep₀) (hT₀ : Measurable T₀)
    (G : X × Y → ℝ) (hG0 : ∀ p, 0 ≤ G p) (hG : Integrable G (μ.variation.prod m))
    (hbound : ∀ᶠ L in l, ∀ p, p.2 ∈ S L → ‖T L (keep L p) * D L p‖ ≤ G p)
    (hlim : ∀ᵐ p ∂(μ.variation.prod m), (∀ᶠ L in l, p.2 ∈ S L) ∧
      Tendsto (fun L => T L (keep L p) * D L p) l (𝓝 (T₀ (keep₀ p) * D₀ p))) :
    Tendsto (fun L => ∫ᵛ z, T L z ∂[ContinuousLinearMap.mul ℝ ℂ;
        pinnedHistoryPushforward μ (m.restrict (S L)) (D L) (keep L)]) l
      (𝓝 (∫ᵛ z, T₀ z ∂[ContinuousLinearMap.mul ℝ ℂ; pinnedHistoryPushforward μ m D₀ keep₀])) := by
  let a := ComplexMeasure.rnDeriv μ μ.variation
  let M := μ.variation.prod m
  have ha : Measurable a := measurable_complexRnDeriv μ
  have ha₁ := ae_norm_rnDeriv_prod_le_one μ m
  let Φ (L : ι) (p : X × Y) : ℂ :=
    (Set.univ ×ˢ S L).indicator (fun p => T L (keep L p) * (D L p * a p.1)) p
  -- the plane limit is dominated
  have hlimB : ∀ᵐ p ∂M, ‖T₀ (keep₀ p) * D₀ p‖ ≤ G p := by
    filter_upwards [hlim] with p hp
    refine le_of_tendsto hp.2.norm ?_
    filter_upwards [hp.1, hbound] with L hL hB
    exact hB p hL
  have hP : Integrable (fun p => T₀ (keep₀ p) * D₀ p) M :=
    hG.mono' ((hT₀.comp hk₀).mul hD₀).aestronglyMeasurable hlimB
  rw [pinnedHistoryPushforward_integral_eq μ m D₀ hD₀ hD₀i keep₀ hk₀ T₀ hT₀ hP]
  have hEq : ∀ᶠ L in l, (∫ᵛ z, T L z ∂[ContinuousLinearMap.mul ℝ ℂ;
      pinnedHistoryPushforward μ (m.restrict (S L)) (D L) (keep L)]) = ∫ p, Φ L p ∂M := by
    filter_upwards [hD, hbound] with L ⟨hS, hDm, hDi, hk, hT⟩ hB
    have hres : μ.variation.prod (m.restrict (S L)) = M.restrict (Set.univ ×ˢ S L) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hTi : Integrable (fun p => T L (keep L p) * D L p) (μ.variation.prod (m.restrict (S L))) := by
      rw [hres]
      refine (hG.restrict (s := Set.univ ×ˢ S L)).mono'
        ((hT.comp hk).mul hDm).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hS)] with p hp
      exact hB p hp.2
    rw [pinnedHistoryPushforward_integral_eq μ (m.restrict (S L)) (D L) hDm hDi (keep L) hk
      (T L) hT hTi, hres, integral_indicator (MeasurableSet.univ.prod hS)]
  refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
  apply tendsto_integral_filter_of_dominated_convergence G
  · filter_upwards [hD] with L ⟨hS, hDm, _, hk, hT⟩
    exact (((hT.comp hk).mul (hDm.mul (ha.comp measurable_fst))).indicator
      (MeasurableSet.univ.prod hS)).aestronglyMeasurable
  · filter_upwards [hbound] with L hB
    filter_upwards [ha₁] with p hp
    by_cases hS : p ∈ Set.univ ×ˢ S L
    · simp only [Φ, Set.indicator_of_mem hS]
      rw [← mul_assoc, norm_mul]
      calc
        _ ≤ ‖T L (keep L p) * D L p‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ ≤ G p := by rw [mul_one]; exact hB p hS.2
    · simp only [Φ, Set.indicator_of_notMem hS, norm_zero]
      exact hG0 p
  · exact hG
  · filter_upwards [hlim] with p hp
    have h := hp.2.mul_const (a p.1)
    rw [← mul_assoc]
    refine h.congr' ?_
    filter_upwards [hp.1] with L hL
    simp only [Φ, Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hL⟩), mul_assoc]

/-- A complex vector measure of finite variation tested with one is its
total mass. -/
theorem vectorMeasure_integral_one {X : Type*} [MeasurableSpace X]
    (ν : VectorMeasure X ℂ) [IsFiniteMeasure ν.variation] :
    (∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = ν Set.univ := by
  rw [VectorMeasure.integral_const]
  simp

open scoped Classical in
/-- The torus coincident contact is the row tested with the wrap sign. -/
theorem nativePositionQuadraticContact_torus_eq (T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    nativePositionQuadraticContact (nativePositionTrimGeometryT T r hr) U =
      ∫ᵛ x, (referenceUV_positiveWrap T (.inl 0)).piecewise (fun _ => (1 : ℂ)) (fun _ => -1) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  let ν := referenceUV_wrappedCoefficientReanchor T (.inl 0 : Fin 2 ⊕ Fin 0) U
  have : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ ((referenceUV_wrappedCoefficientReanchor_variation_le T _ U).trans
      le_rfl)
  change ν Set.univ = _
  rw [← vectorMeasure_integral_one ν,
    referenceUV_wrappedCoefficientReanchor_complexPair T (.inl 0) U (fun _ => 1)
      measurable_const 1 (fun _ => by simp)]
  rfl

open scoped Classical in
/-- The torus slope contact is the row tested with the signed wrapped
displacement component. -/
theorem nativePositionQuadraticSlopeContact_torus_eq (T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (axis : Fin 2) :
    let g : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℂ := fun x =>
      (nativePositionQuadraticComponent (nativeSquareQuadraticDisplacement T x) axis : ℂ)
    nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT T r hr) U axis =
      ∫ᵛ x, (referenceUV_positiveWrap T (.inl 0)).piecewise
        (g ∘ referenceUV_wrapReanchor T (.inl 0)) (-(g ∘ referenceUV_wrapReanchor T (.inl 0))) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro g
  have hd : Measurable (nativeSquareQuadraticDisplacement T) :=
    (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T (.inl 0 : Fin 2 ⊕ Fin 0))
  have hg : Measurable g := by
    unfold g nativePositionQuadraticComponent
    fin_cases axis
    · exact Complex.measurable_ofReal.comp (measurable_fst.comp hd)
    · exact Complex.measurable_ofReal.comp (measurable_snd.comp hd)
  have hK : ∀ z, ‖g z‖ ≤ T/2 := fun z => by
    have hm : nativeSquareQuadraticDisplacement T z ∈ Metric.closedBall (0 : ℝ × ℝ) (T/2) :=
      referenceUV_squareCellLift_mem_closedBall T _
    rw [mem_closedBall_zero_iff] at hm
    refine le_trans ?_ hm
    unfold g nativePositionQuadraticComponent
    rw [Complex.norm_real]
    fin_cases axis
    · exact norm_fst_le _
    · exact norm_snd_le _
  exact referenceUV_wrappedCoefficientReanchor_complexPair T (.inl 0) U g hg (T/2) hK

/-- The plane coincident contact is the total mass of the row. -/
theorem nativePositionQuadraticContact_plane_eq
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    nativePositionQuadraticContact nativePositionTrimGeometryP U =
      ∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  rw [vectorMeasure_integral_one]
  change (U.map (referenceUV_reanchor (.inl 0))) Set.univ = U Set.univ
  rw [VectorMeasure.map_apply _ (referenceUV_reanchor_measurable (G := ℝ × ℝ) _)
    MeasurableSet.univ, Set.preimage_univ]

/-- The plane slope contact is the row tested with the planar
displacement component of the moving field. -/
theorem nativePositionQuadraticSlopeContact_plane_eq
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) (axis : Fin 2)
    (hU : U.Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ =>
      (nativePositionQuadraticComponent (x (.inl 1) - x (.inl 0)) axis : ℂ))) :
    nativePositionQuadraticSlopeContact nativePositionTrimGeometryP U axis =
      ∫ᵛ x, (nativePositionQuadraticComponent (x (.inl 1) - x (.inl 0)) axis : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  have hφ := referenceUV_reanchor_measurable (G := ℝ × ℝ) (.inl 0 : Fin 2 ⊕ Fin 0)
  have hg : Measurable fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ =>
      (nativePositionQuadraticComponent (x (.inl 1)) axis : ℂ) := by
    unfold nativePositionQuadraticComponent
    fin_cases axis
    · exact Complex.measurable_ofReal.comp (measurable_fst.comp (measurable_pi_apply _))
    · exact Complex.measurable_ofReal.comp (measurable_snd.comp (measurable_pi_apply _))
  change (∫ᵛ x, (nativePositionQuadraticComponent (x (.inl 1)) axis : ℂ)
    ∂[ContinuousLinearMap.mul ℝ ℂ; U.map (referenceUV_reanchor (.inl 0))]) = _
  rw [VectorMeasure.integral_map hφ hg.aestronglyMeasurable hU]
  rfl

open scoped Classical in
/-- **Contact amplitude of a degree-two label from the tested rows.** For an
ordinary trim and a local label of degree two, the torus contact amplitudes at
periods `T L` converge to the plane amplitude once the rows, tested with the
wrap sign and with the signed wrapped displacement components, converge to the
plane rows tested with one and with the planar displacement components. The
hypotheses are stated for every pair of slots of a row of any degree. -/
theorem tendsto_nativePositionContactAmplitude_of_tests {ι : Type*} {l : Filter ι}
    (T : ι → ℝ) (r : ℝ) (hr : 0 < r) [hT : ∀ L, Fact (0 < T L)] [hrT : ∀ L, Fact (0 < r * T L)]
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f (0 : Fin 2).val dirs)
    (β : Fin f → Bool × Bool) (W : ι → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (W L).variation]
    (W₀ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure W₀.variation]
    (lab : NativePositionLocalLabel 0) (hl : nativePositionLocalWordLabels.degree 0 lab = 2)
    (hc : ∀ i₀ : Fin f, Tendsto (fun L => ∫ᵛ x,
        (referenceUV_positiveWrap (T L) (.inl i₀)).piecewise (fun _ => (1 : ℂ)) (fun _ => -1) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; W L]) l
        (𝓝 (∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; W₀])))
    (hs : ∀ (i₀ i₁ : Fin f) (axis : Fin 2),
      let g (L : ι) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
        (nativePositionQuadraticComponent (referenceUV_wrapReanchor (T L) (.inl i₀) x (.inl i₁))
          axis : ℂ)
      W₀.Integrable (fun x => (nativePositionQuadraticComponent (x (.inl i₁) - x (.inl i₀))
        axis : ℂ)) ∧
      Tendsto (fun L => ∫ᵛ x, (referenceUV_positiveWrap (T L) (.inl i₀)).piecewise
          (g L ∘ referenceUV_wrapReanchor (T L) (.inl i₀))
          (-(g L ∘ referenceUV_wrapReanchor (T L) (.inl i₀))) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; W L]) l
        (𝓝 (∫ᵛ x, (nativePositionQuadraticComponent (x (.inl i₁) - x (.inl i₀)) axis : ℂ)
          ∂[ContinuousLinearMap.mul ℝ ℂ; W₀]))) :
    Tendsto (fun L => nativePositionContactAmplitude (m := 0) trim
        (nativePositionTrimGeometryT (T L) r hr) β 1 (W L) lab) l
      (𝓝 (nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP β 1 W₀ lab)) := by
  unfold nativePositionContactAmplitude
  by_cases h : f = nativePositionLocalWordLabels.degree 0 lab
  swap
  · simp only [dite_eq_right h]
    exact tendsto_const_nhds
  simp only [dite_eq_left h]
  apply Tendsto.const_mul
  cases trim with
  | keep _ =>
    simp only [NativePositionTrim.contactAmplitudes, List.map_nil, List.sum_nil]
    exact tendsto_const_nhds
  | quadratic hf hm _ =>
    cases hf
    have hc0 : Tendsto (fun L => nativePositionQuadraticContact
        (nativePositionTrimGeometryT (T L) r hr) (W L)) l
        (𝓝 (nativePositionQuadraticContact nativePositionTrimGeometryP W₀)) := by
      simp only [nativePositionQuadraticContact_torus_eq, nativePositionQuadraticContact_plane_eq]
      exact hc 0
    have hs0 (axis : Fin 2) : Tendsto (fun L => nativePositionQuadraticSlopeContact
        (nativePositionTrimGeometryT (T L) r hr) (W L) axis) l
        (𝓝 (nativePositionQuadraticSlopeContact nativePositionTrimGeometryP W₀ axis)) := by
      obtain ⟨hI, hlim⟩ := hs 0 1 axis
      simp only [nativePositionQuadraticSlopeContact_torus_eq,
        nativePositionQuadraticSlopeContact_plane_eq W₀ axis hI]
      exact hlim
    simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    exact (tendsto_const_nhds.mul hc0).add ((tendsto_const_nhds.mul (hs0 0)).add
      ((tendsto_const_nhds.mul (hs0 1)).add tendsto_const_nhds))
  | slope hf hm _ =>
    cases hf
    have hc0 : Tendsto (fun L => nativePositionQuadraticContact
        (nativePositionTrimGeometryT (T L) r hr) (W L)) l
        (𝓝 (nativePositionQuadraticContact nativePositionTrimGeometryP W₀)) := by
      simp only [nativePositionQuadraticContact_torus_eq, nativePositionQuadraticContact_plane_eq]
      exact hc 0
    simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    exact (tendsto_const_nhds.mul hc0).add tendsto_const_nhds
  | quartic hf _ _ =>
    exact absurd (h.symm.trans hf) (by rw [hl]; decide)
  | marked _ hm _ =>
    exact absurd hm (by decide)

end TiltedIsing.Impl.Reference.Packet7R1
