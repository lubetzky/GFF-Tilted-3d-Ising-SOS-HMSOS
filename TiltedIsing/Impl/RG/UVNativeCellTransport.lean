-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVNativeCoordinates
public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
import TiltedIsing.Impl.RG.UVFixedPeriodWeight
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Signed transport to the lower-closed period cell -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

private noncomputable def centeredImage (L y : ℝ) : ℤ := -⌊y / L + 1/2⌋

private noncomputable def centeredCoordinate (L y : ℝ) : ℝ := y + L * (centeredImage L y : ℝ)

private theorem measurable_centeredImage (L : ℝ) : Measurable (centeredImage L) :=
  (Int.measurable_floor.comp ((measurable_id.div_const L).add_const (1/2))).neg

private theorem measurable_centeredCoordinate (L : ℝ) : Measurable (centeredCoordinate L) := by
  have hcast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
  exact measurable_id.add (measurable_const.mul (hcast.comp (measurable_centeredImage L)))

private theorem centeredCoordinate_mem {L : ℝ} (hL : 0 < L) (y : ℝ) :
    centeredCoordinate L y ∈ Ico (-L/2) (L/2) := by
  let t : ℝ := (⌊y / L + 1/2⌋ : ℤ)
  have h₁ : t ≤ y / L + 1/2 := Int.floor_le _
  have h₂ : y / L + 1/2 < t + 1 := Int.lt_floor_add_one _
  have h₁' : (t - 1/2) * L ≤ y := (le_div_iff₀ hL).mp (by linarith)
  have h₂' : y < (t + 1/2) * L := (div_lt_iff₀ hL).mp (by linarith)
  simp only [centeredCoordinate, centeredImage, Int.cast_neg, neg_div]
  change -(L/2) ≤ y + L * -t ∧ y + L * -t < L/2
  constructor <;> nlinarith only [h₁', h₂']

/-- Dilate the native pinned positions, choose the lower-closed representative
in each coordinate, and omit the pin. -/
@[expose] noncomputable def packet9UVNativeCellMap {f m : ℕ} (L dilation : ℝ)
    (x : (Fin f ⊕ Fin m) → ℝ × ℝ) : RelV2 (f + m) :=
  fun i =>
    let z := x (packet8UVNativeRelativeSlot i)
    let w (y : ℝ) := y + L * ((-⌊y / L + 1/2⌋ : ℤ) : ℝ)
    (w (dilation * z.1), w (dilation * z.2))

/-- The integer lifts of the field occurrences determine the antiperiodic sign
of the chart change. The periodic source occurrences cost no sign. -/
@[expose] noncomputable def packet9UVNativeCellPositive {f m : ℕ} (L dilation : ℝ) :
    Set ((Fin f ⊕ Fin m) → ℝ × ℝ) :=
  {x | referenceUV_liftSign (fun i =>
    (-⌊dilation * (x i).1 / L + 1/2⌋, -⌊dilation * (x i).2 / L + 1/2⌋)) = 1}

/-- The chart transition applies the character before pushing to relative
coordinates. Thus the sign acts even on atoms at a cell endpoint. -/
@[expose] noncomputable def packet9UVNativeCellMeasure {f m : ℕ} (L dilation : ℝ) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ →+ MeasuresV2 (f + m) :=
  (VectorMeasure.mapGm (packet9UVNativeCellMap L dilation)).comp
    (VectorMeasure.restrictGm (packet9UVNativeCellPositive L dilation) -
      VectorMeasure.restrictGm (packet9UVNativeCellPositive L dilation)ᶜ)

theorem measurable_packet9UVNativeCellMap {f m : ℕ} (L dilation : ℝ) :
    Measurable (packet9UVNativeCellMap (f := f) (m := m) L dilation) := by
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x (packet8UVNativeRelativeSlot i)) :=
    measurable_pi_apply _
  change Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ =>
    (centeredCoordinate L (dilation * (x (packet8UVNativeRelativeSlot i)).1),
      centeredCoordinate L (dilation * (x (packet8UVNativeRelativeSlot i)).2)))
  exact ((measurable_centeredCoordinate L).comp (measurable_const.mul hi.fst)).prodMk
    ((measurable_centeredCoordinate L).comp (measurable_const.mul hi.snd))

theorem measurableSet_packet9UVNativeCellPositive {f m : ℕ} (L dilation : ℝ) :
    MeasurableSet (packet9UVNativeCellPositive (f := f) (m := m) L dilation) := by
  let lift (x : (Fin f ⊕ Fin m) → ℝ × ℝ) (i : Fin f ⊕ Fin m) :=
    (centeredImage L (dilation * (x i).1), centeredImage L (dilation * (x i).2))
  have hLift : Measurable lift := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x i) := measurable_pi_apply i
    exact ((measurable_centeredImage L).comp (measurable_const.mul hi.fst)).prodMk
      ((measurable_centeredImage L).comp (measurable_const.mul hi.snd))
  change MeasurableSet ((referenceUV_liftSign ∘ lift) ⁻¹' {1})
  exact ((measurable_of_countable referenceUV_liftSign).comp hLift) (measurableSet_singleton 1)

/-- The absolute signed pushforward is dominated by the ordinary pushforward
of the native variation. -/
theorem variation_packet9UVNativeCellMeasure_le {f m : ℕ} (L dilation : ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    (packet9UVNativeCellMeasure L dilation μ).variation ≤
      μ.variation.map (packet9UVNativeCellMap L dilation) := by
  let E := packet9UVNativeCellPositive (f := f) (m := m) L dilation
  have hE : MeasurableSet E := measurableSet_packet9UVNativeCellPositive L dilation
  have hvar : (μ.restrict E - μ.restrict Eᶜ).variation ≤ μ.variation := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [VectorMeasure.variation_restrict hE, VectorMeasure.variation_restrict hE.compl,
      Measure.restrict_add_restrict_compl hE]
  exact VectorMeasure.variation_map_le.trans
    (Measure.map_mono hvar (measurable_packet9UVNativeCellMap L dilation))

/-- The signed pushforward satisfies the support clause, including when
a native coefficient has mass exactly on the upper cell boundary. -/
theorem packet9UVNativeCellMeasure_variation_compl_eq_zero {f m : ℕ}
    {L : ℝ} (hL : 0 < L) (dilation : ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    (packet9UVNativeCellMeasure L dilation μ).variation (cellV2 (f + m) L)ᶜ = 0 := by
  have hcell : MeasurableSet (cellV2 (f + m) L) := by
    have he : cellV2 (f + m) L = ⋂ i : Fin (f + m - 1),
        (fun x : RelV2 (f + m) => x i) ⁻¹' (Ico (-L/2) (L/2) ×ˢ Ico (-L/2) (L/2)) := by
      ext x
      simp [cellV2]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurable_pi_apply i (measurableSet_Ico.prod measurableSet_Ico)
  have hpre : (packet9UVNativeCellMap (f := f) (m := m) L dilation) ⁻¹'
      (cellV2 (f + m) L)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hx
    intro i
    exact ⟨centeredCoordinate_mem hL _, centeredCoordinate_mem hL _⟩
  refine le_antisymm ?_ bot_le
  apply (variation_packet9UVNativeCellMeasure_le L dilation μ _).trans
  rw [Measure.map_apply (measurable_packet9UVNativeCellMap L dilation) hcell.compl,
    hpre, measure_empty]

/-- Native total-variation convergence transports to the physical
weighted cutoff limit at the same fixed period. -/
theorem tendsto_tvV2_packet9UVNativeCellMeasure (D : AdaptedInfraredCutoffData)
    {f m : ℕ} {L c : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c) (dilation : ℝ) {ι : Type*} {F : Filter ι}
    {μ : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ}
    {ν : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ}
    (h : Tendsto (fun i => VectorMeasure.etvDist (μ i) ν) F (𝓝 0)) :
    Tendsto (fun i => tvV2 D c L univ
      (packet9UVNativeCellMeasure L dilation (μ i) - packet9UVNativeCellMeasure L dilation ν))
      F (𝓝 0) := by
  apply tendsto_tvV2_of_etvDist_fixedPeriod D hL hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro i
  change VectorMeasure.etvDist (packet9UVNativeCellMeasure L dilation (μ i))
    (packet9UVNativeCellMeasure L dilation ν) ≤ VectorMeasure.etvDist (μ i) ν
  unfold VectorMeasure.etvDist
  rw [← (packet9UVNativeCellMeasure L dilation).map_sub]
  refine (variation_packet9UVNativeCellMeasure_le L dilation (μ i - ν) univ).trans_eq ?_
  rw [Measure.map_apply (measurable_packet9UVNativeCellMap L dilation) MeasurableSet.univ,
    preimage_univ]

end TiltedIsing.Impl.RG.Weak51
