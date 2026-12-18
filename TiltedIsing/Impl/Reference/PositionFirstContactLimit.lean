-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
public import TiltedIsing.Impl.Reference.PositionSubsetVariation
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.PositionScaledLiftLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # The large-period limit of the signed first-order contact -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- With incoming coefficients converging in variation, the first-order
contact in the actual torus trim tends to its signed plane value. The
input may carry a source slot, which can serve as the coherent pin. -/
theorem nativePositionFirstContact_tendsto_of_variation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f m : ℕ} (pin : Fin f ⊕ Fin m) {R : ℝ} (hR : 0 < R)
    (T : ι → {T : ℝ // 0 < T}) (hT : Tendsto (fun i => (T i).val) l atTop)
    (U : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
    (hVar : Tendsto (fun i => (U i - V).variation univ) l (𝓝 0)) :
    Tendsto (fun i =>
        haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
        haveI : Fact (0 < R * (T i).val) := ⟨mul_pos hR (T i).property⟩
        nativePositionTrimFirstContact (nativePositionTrimGeometryT (T i).val R hR) pin (U i))
      l (𝓝 (nativePositionTrimFirstContact nativePositionTrimGeometryP pin V)) := by
  classical
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let A (i : ι) : Fact (0 < (T i).val) := ⟨(T i).property⟩
  let B (i : ι) : Fact (0 < R * (T i).val) := ⟨mul_pos hR (T i).property⟩
  let u (i : ι) : X → X :=
    have := A i
    have := B i
    (exists_nativeJet_scaledCoherentLift (T i).val R hR pin).choose
  let F (i : ι) (x : X) := referenceUV_liftSign
    (fun a => referenceUV_liftImageIndex (T i).val (x a - x pin) (u i x a))
  let S (i : ι) := {x | F i x = 1}
  have hu (i : ι) : Measurable (u i) := by
    have := A i
    have := B i
    exact (exists_nativeJet_scaledCoherentLift (T i).val R hR pin).choose_spec.1
  have hS (i : ι) : MeasurableSet (S i) := by
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun a => (referenceUV_liftImageIndex_measurable (T i).val).comp
        (((measurable_pi_apply a).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply a).comp (hu i))))
  have hPoint (x : X) : ∀ᶠ i in l, x ∈ S i := by
    filter_upwards [hT.eventually (eventually_scaledCoherentLift_eq_reanchor x pin R hR)] with i hi
    have := A i
    have := B i
    obtain ⟨_, hpin, hquot, hlen⟩ :=
      (exists_nativeJet_scaledCoherentLift (T i).val R hR pin).choose_spec
    exact (hi (u i x) (hpin x) (hquot x) (hlen x)).2
  have hTail : Tendsto (fun i => V.variation (S i)ᶜ) l (𝓝 0) := by
    have hInt (i : ι) :
      (∫⁻ x, (S i)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂V.variation) =
        V.variation (S i)ᶜ := lintegral_indicator_one (hS i).compl
    simp_rw [← hInt]
    rw [← lintegral_zero (μ := V.variation)]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun i => measurable_const.indicator (hS i).compl)
      (Eventually.of_forall fun i => ae_of_all _ fun x => ?_) (by simp) ?_
    · exact indicator_le_self' (fun _ _ => zero_le) x
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((hPoint x).mono fun i h => (indicator_of_notMem (not_not_intro h) _).symm)
  let C (i : ι) := (U i) (S i) - (U i) (S i)ᶜ
  have hC : Tendsto (fun i => C i - V univ) l (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hUpper : Tendsto (fun i => 2 * (U i - V).variation univ + 2 * V.variation (S i)ᶜ)
        l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (ENNReal.Tendsto.const_mul (a := 2) hVar (Or.inr (by norm_num))).add
          (ENNReal.Tendsto.const_mul (a := 2) hTail (Or.inr (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun i => ?_)
    have hp := congrArg (fun W : VectorMeasure X ℂ => W univ)
      (VectorMeasure.restrict_add_restrict_compl (v := V) (hS i))
    simp only [_root_.add_apply, VectorMeasure.restrict_apply_univ] at hp
    have he : C i - V univ = (U i - V) (S i) - (U i - V) (S i)ᶜ -
        (V (S i)ᶜ + V (S i)ᶜ) := by
      rw [← hp]
      simp only [C, _root_.sub_apply]
      abel
    rw [he]
    calc
      _ ≤ ‖(U i - V) (S i)‖ₑ + ‖(U i - V) (S i)ᶜ‖ₑ +
          (‖V (S i)ᶜ‖ₑ + ‖V (S i)ᶜ‖ₑ) :=
        (enorm_sub_le ..).trans (add_le_add (enorm_sub_le ..) (enorm_add_le ..))
      _ ≤ _ := by
        simp only [two_mul]
        exact add_le_add (add_le_add
          (((U i - V).enorm_measure_le_variation _).trans (measure_mono (subset_univ _)))
          (((U i - V).enorm_measure_le_variation _).trans (measure_mono (subset_univ _))))
          (add_le_add (V.enorm_measure_le_variation _) (V.enorm_measure_le_variation _))
  have hLim : Tendsto C l (𝓝 (V univ)) := by
    simpa only [sub_add_cancel, zero_add] using hC.add_const (V univ)
  refine hLim.congr (fun i => ?_)
  unfold nativePositionTrimFirstContact nativePositionTrimGeometryT nativePositionFirstSigned
  simp only [C, AddMonoidHom.sub_apply, _root_.sub_apply,
    VectorMeasure.restrictGm_apply, VectorMeasure.restrict_apply_univ]
  rfl

open scoped Classical in
/-- The signed coherent contact of a retained subset has its plane limit
on a fixed tuple of plane words. The pin may be a retained source slot. -/
theorem selectedPositionRetainedSubset_firstContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (_hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (pin : Fin K.degree ⊕ Fin m)
      (_hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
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
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
          nativePositionTrimFirstContact
            (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.1) R
              (inv_pos.mpr (pow_pos zero_lt_two _))) pin
            (K.coefficient (nativePositionShellGeometryT D g j L.1) root dirs keepSource
              U inputScale orderFactor))
          (comap Subtype.val atTop)
          (𝓝 (nativePositionTrimFirstContact nativePositionTrimGeometryP pin
            (K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource
              U inputScale orderFactor))) := by
  obtain ⟨κc, hκc, hCmp⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto P
  obtain ⟨_, κp, _, hκp, hPlane⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  refine ⟨min κc κp, lt_min hκc hκp, ?_⟩
  intro i g j hz r m f src β K root dirs hDirs keepSource pin hSlots U _ inputScale orderFactor
    D R κ hκ hcap hWin
  let ι := {L : ℝ // 0 < L}
  let l : Filter ι := comap Subtype.val atTop
  let V := K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let T (L : ι) : {T : ℝ // 0 < T} :=
    ⟨packet7InitialRadius D / 2 * L.1, mul_pos (packet7InitialRadius_half_pos D) L.2⟩
  let Vt (L : ι) :=
    haveI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    K.coefficient (nativePositionShellGeometryT D g j L.1) root dirs keepSource U inputScale orderFactor
  have hT : Tendsto (fun L => (T L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hV : IsFiniteMeasure V.variation := by
    as_aux_lemma =>
      let A := K.occurrences
      let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
      let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
      let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
      let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
      let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
      let row (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
        A K.pick H root χ ψ dirs keepSource anchor U factor
      have hRow (H : Hist) : IsFiniteMeasure (row H).variation :=
        (hPlane i g j hz κ hκ (hcap.trans (min_le_right ..)) A K.pick rfl rfl H root χ ψ dirs
          hDirs hSlots keepSource anchor U factor hWin).1
      have : IsFiniteMeasure (∑ H : Hist, (row H).variation) := by
        constructor
        rw [Measure.finsetSum_apply]
        exact ENNReal.sum_lt_top.mpr (fun H _ => (hRow H).measure_univ_lt_top)
      change IsFiniteMeasure (∑ H : Hist, row H).variation
      exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ row)
  have hVar : Tendsto (fun L => (Vt L - V).variation univ) l (𝓝 0) := by
    have hLim := hCmp i g j hz K root dirs hDirs keepSource hSlots U inputScale orderFactor
      κ hκ (hcap.trans (min_le_left ..)) hWin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun L => ?_)
    have : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
    let : Nonempty (Fin K.degree ⊕ Fin m) := ⟨pin⟩
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R * (T L).val) κ hκ (R • x)
  exact nativePositionFirstContact_tendsto_of_variation pin hR T hT Vt V hVar

end TiltedIsing.Impl.Reference.Packet7R1
