-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedProductLift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Tactic

/-! # Total-variation convergence of a signed retained history -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem pinnedHistoryPushforward_apply_of_sectionEnvelope
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hD : Measurable D) (M : Y → ℝ) (hM : Integrable M m)
    (hBound : ∀ p, ‖D p‖ ≤ M p.2)
    (keep : X × Y → Z) (hk : Measurable keep) (s : Set Z) (hs : MeasurableSet s) :
    pinnedHistoryPushforward μ m D keep s =
      ∫ᵛ x, (∫ y, s.indicator (fun _ : Z => (1 : ℂ)) (keep (x,y)) * D (x,y) ∂m)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hMp : Integrable (M ∘ Prod.snd) (μ.variation.prod m) :=
    (integrable_const (1 : ℝ)).mul_prod hM |>.congr (ae_of_all _ fun p => by simp)
  have hDi : Integrable D (μ.variation.prod m) :=
    hMp.mono' hD.aestronglyMeasurable (ae_of_all _ hBound)
  have hTest (z : Z) : ‖s.indicator (fun _ : Z => (1 : ℂ)) z‖ ≤ 1 := by
    by_cases hz : z ∈ s <;> simp [hz]
  have h := (pinnedHistoryPushforward_spec μ m D hD hDi keep hk).2.2 _
    (measurable_const.indicator hs) 1 hTest
  have : IsFiniteMeasure (pinnedHistoryPushforward μ m D keep).variation :=
    (pinnedHistoryPushforward_spec μ m D hD hDi keep hk).1
  rw [VectorMeasure.integral_indicator_const _ hs] at h
  change (1 : ℂ) * pinnedHistoryPushforward μ m D keep s = _ at h
  simpa only [one_mul] using h

/-- A uniform pinned-section envelope bounds the variation cost of replacing
the incoming signed product, with the retained coordinates held fixed. -/
theorem pinnedHistoryPushforward_etvDist_le_of_input
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ ν : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hD : Measurable D) (M : Y → ℝ) (hM : Integrable M m)
    (hBound : ∀ p, ‖D p‖ ≤ M p.2) (keep : X × Y → Z) (hk : Measurable keep) :
    VectorMeasure.etvDist (pinnedHistoryPushforward μ m D keep)
      (pinnedHistoryPushforward ν m D keep) ≤
      (∫⁻ y, ‖M y‖ₑ ∂m) * VectorMeasure.etvDist μ ν := by
  have : IsFiniteMeasure (μ - ν).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hDiff : pinnedHistoryPushforward μ m D keep - pinnedHistoryPushforward ν m D keep =
      pinnedHistoryPushforward (μ - ν) m D keep := by
    ext s hs : 1
    rw [sub_apply,
      pinnedHistoryPushforward_apply_of_sectionEnvelope μ m D hD M hM hBound keep hk s hs,
      pinnedHistoryPushforward_apply_of_sectionEnvelope ν m D hD M hM hBound keep hk s hs,
      pinnedHistoryPushforward_apply_of_sectionEnvelope (μ-ν) m D hD M hM hBound keep hk s hs]
    let T (x : X) := ∫ y, s.indicator (fun _ : Z => (1 : ℂ)) (keep (x,y)) * D (x,y) ∂m
    have hT : Measurable T :=
      (((measurable_const.indicator hs).comp hk).mul hD).stronglyMeasurable.integral_prod_right.measurable
    have hTb (x : X) : ‖T x‖ ≤ ∫ y, ‖M y‖ ∂m := by
      apply norm_integral_le_of_norm_le hM.norm
      apply ae_of_all
      intro y
      by_cases hy : keep (x,y) ∈ s
      · simpa only [T, indicator_of_mem hy, Pi.one_apply, one_mul, Real.norm_eq_abs] using
          (hBound (x,y)).trans (le_abs_self (M y))
      · simp [hy]
    exact (VectorMeasure.integral_sub_vectorMeasure
      (Integrable.of_bound hT.aestronglyMeasurable _ (ae_of_all _ hTb))
      (Integrable.of_bound hT.aestronglyMeasurable _ (ae_of_all _ hTb))).symm
  have hI : Integrable D ((μ-ν).variation.prod m) := by
    have h := (integrable_const (μ := (μ-ν).variation) (1 : ℝ)).mul_prod hM
    exact (h.congr (ae_of_all _ fun p => show 1 * M p.2 = M p.2 from one_mul _))
      |>.mono' hD.aestronglyMeasurable (ae_of_all _ hBound)
  unfold VectorMeasure.etvDist
  rw [hDiff]
  have h := (pinnedHistoryPushforward_spec (μ-ν) m D hD hI keep hk).2.1
    (fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at h
  refine h.trans ?_
  calc
    _ ≤ ∫⁻ p : X × Y, ‖M p.2‖ₑ ∂(μ-ν).variation.prod m :=
      lintegral_mono fun p => by
        simp only [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hBound p).trans (le_abs_self _))
    _ = _ := by
      rw [lintegral_prod _ (hM.aestronglyMeasurable.enorm.comp_snd)]
      change (∫⁻ _ : X, (∫⁻ y, ‖M y‖ₑ ∂m) ∂(μ-ν).variation) = _
      rw [lintegral_const]

private theorem pinnedHistoryPushforward_wrap_tendsto
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableEq Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (hD : Measurable D) (hDi : Integrable D (μ.variation.prod m))
    (keepL : ℝ → X × Y → Z) (keep : X × Y → Z)
    (hkL : ∀ L, Measurable (keepL L)) (hk : Measurable keep)
    (heq : ∀ p, ∀ᶠ L : ℝ in atTop, keepL L p = keep p) :
    Tendsto (fun L => VectorMeasure.etvDist (pinnedHistoryPushforward μ m D (keepL L))
      (pinnedHistoryPushforward μ m D keep)) atTop (𝓝 0) := by
  let τ := (μ.variation.prod m).withDensityᵥ
    (fun p => D p * ComplexMeasure.rnDeriv μ μ.variation p.1)
  let C (L : ℝ) := {p | keepL L p = keep p}
  have hC (L : ℝ) : MeasurableSet (C L) := measurableSet_eq_fun (hkL L) hk
  have hτ : IsFiniteMeasure τ.variation := by
    have h := (pinnedHistoryPushforward_spec μ m D hD hDi id measurable_id).1
    change IsFiniteMeasure (τ.map id).variation at h
    simpa only [VectorMeasure.map_id] using h
  have ht : Tendsto (fun L => τ.variation (C L)ᶜ) atTop (𝓝 0) := by
    have hlo (L : ℝ) : (∫⁻ p, (C L)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p ∂τ.variation) =
        τ.variation (C L)ᶜ := lintegral_indicator_one (hC L).compl
    simp_rw [← hlo]
    rw [← lintegral_zero (μ := τ.variation)]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun L => measurable_const.indicator (hC L).compl)
      (Eventually.of_forall fun L => ae_of_all _ fun p => by
        by_cases hp : p ∈ C L <;> simp [hp]) (by simp) ?_
    · apply ae_of_all
      intro p
      refine tendsto_const_nhds.congr' ((heq p).mono fun L hL => ?_)
      have hp : p ∈ C L := hL
      exact (indicator_of_notMem (not_not_intro hp) _).symm
  have h2 : Tendsto (fun L => 2 * τ.variation (C L)ᶜ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 2) ht (Or.inr (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun L => ?_)
  exact nativeUV_map_etvDist_le_of_eqOn τ (keepL L) keep (hkL L) hk (C L) (hC L) fun _ h => h

/-- The signed outgoing measure converges in total variation when the
incoming measures converge in variation, the central history densities
converge under one placement envelope, and the retained representatives
eventually agree at every fixed position. -/
theorem pinnedHistoryPushforward_etvDist_tendsto
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableEq Z]
    (μL : ℝ → VectorMeasure X ℂ) (μ : VectorMeasure X ℂ)
    [∀ L, IsFiniteMeasure (μL L).variation] [IsFiniteMeasure μ.variation]
    (hμ : Tendsto (fun L => VectorMeasure.etvDist (μL L) μ) atTop (𝓝 0))
    (m : Measure Y) [SigmaFinite m]
    (DL : ℝ → X × Y → ℂ) (D : X × Y → ℂ)
    (hDL : ∀ L, Measurable (DL L))
    (M : Y → ℝ) (hM : Integrable M m)
    (hBound : ∀ᶠ L in atTop, ∀ p, ‖DL L p‖ ≤ M p.2)
    (hLim : ∀ p, Tendsto (fun L => DL L p) atTop (𝓝 (D p)))
    (keepL : ℝ → X × Y → Z) (keep : X × Y → Z)
    (hkL : ∀ L, Measurable (keepL L)) (hk : Measurable keep)
    (hkeep : ∀ p, ∀ᶠ L : ℝ in atTop, keepL L p = keep p) :
    Tendsto (fun L => VectorMeasure.etvDist (pinnedHistoryPushforward (μL L) m (DL L) (keepL L))
      (pinnedHistoryPushforward μ m D keep)) atTop (𝓝 0) := by
  let N := μ.variation.prod m
  have hMh : Integrable (fun p : X × Y => M p.2) N :=
    (integrable_const (1 : ℝ)).mul_prod hM |>.congr (ae_of_all _ fun p => one_mul _)
  have hD : Measurable D := measurable_of_tendsto_metrizable' atTop hDL
    (tendsto_pi_nhds.mpr hLim)
  have hDb (p : X × Y) : ‖D p‖ ≤ M p.2 :=
    le_of_tendsto (hLim p).norm (hBound.mono fun _ hL => hL p)
  have hDi : Integrable D N := hMh.mono' hD.aestronglyMeasurable (ae_of_all _ hDb)
  have h1 : Tendsto (fun L => (∫⁻ y, ‖M y‖ₑ ∂m) * VectorMeasure.etvDist (μL L) μ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hμ
      (Or.inr (hasFiniteIntegral_iff_enorm.mp hM.hasFiniteIntegral).ne)
  have h2 : Tendsto (fun L => ∫⁻ p, ‖DL L p - D p‖ₑ ∂N) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := N)]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun p : X × Y => ‖2 * M p.2‖ₑ)
      (Eventually.of_forall fun L => ((hDL L).sub hD).enorm) ?_
      (hasFiniteIntegral_iff_enorm.mp (hMh.const_mul 2).hasFiniteIntegral).ne ?_
    · filter_upwards [hBound] with L hL
      exact ae_of_all _ fun p => by
        simp only [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        calc
          ‖DL L p - D p‖ ≤ M p.2 + M p.2 :=
            (norm_sub_le _ _).trans (add_le_add (hL p) (hDb p))
          _ = 2 * M p.2 := (two_mul _).symm
          _ ≤ ‖2 * M p.2‖ := le_abs_self _
    · apply ae_of_all
      intro p
      simpa only [sub_self, enorm_zero] using ((hLim p).sub (tendsto_const_nhds (x := D p))).enorm
  have h3 := pinnedHistoryPushforward_wrap_tendsto μ m D hD hDi keepL keep hkL hk hkeep
  have h123 := (h1.add h2).add h3
  simp only [add_zero] at h123
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h123
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hBound] with L hL
  let a := pinnedHistoryPushforward (μL L) m (DL L) (keepL L)
  let b := pinnedHistoryPushforward μ m (DL L) (keepL L)
  let c := pinnedHistoryPushforward μ m D (keepL L)
  let d := pinnedHistoryPushforward μ m D keep
  have hInt : Integrable (DL L) N := hMh.mono' (hDL L).aestronglyMeasurable (ae_of_all _ hL)
  have h12 := (VectorMeasure.etvDist_triangle a b c).trans (add_le_add
    (pinnedHistoryPushforward_etvDist_le_of_input (μL L) μ m _ (hDL L) M hM hL _ (hkL L))
    (by
      simpa only [VectorMeasure.etvDist, lintegral_one, mul_one] using
        pinnedHistoryPushforward_sub_variation_le μ m (DL L) D (hDL L) hD hInt hDi (keepL L)
          (hkL L) (fun _ => 1) measurable_const))
  exact (VectorMeasure.etvDist_triangle a c d).trans (add_le_add h12 le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
