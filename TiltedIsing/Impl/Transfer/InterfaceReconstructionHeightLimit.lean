-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceGffCompleteConsumer
public import TiltedIsing.Impl.Transfer.InterfaceReconstructionPairLaw
import Mathlib.Tactic

/-! # Self-rooting the physical height after graph reconstruction -/

public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

/--
Statement (Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For locally converging full histories with sorting graph support eventually
in finite volume and almost surely in the limit, the sorting height at every
site converges jointly with every history cylinder and is tight.
-/
theorem interfaceDecodedIntegerJointConvergence_of_graphs
    (Q : ℕ+ → Measure InterfacePhysicalHistory) [∀ n, IsFiniteMeasure (Q n)]
    (μ : Measure InterfacePhysicalHistory) [IsFiniteMeasure μ]
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hQ : ∀ᶠ n in atTop, ∀ᵐ h ∂(Q n), IsGraphConfiguration h.sorting)
    (hμ : ∀ᵐ h ∂μ, IsGraphConfiguration h.sorting) :
    InterfaceDecodedIntegerJointConvergence Q μ := by
  have transition (x : ℤ × ℤ) (l u : ℤ) (A : Finset Cube) (η : Cube → Bool × Bool × Bool × Bool) :
      Tendsto (fun n => (Q n).real ({h | l ≤ TiltedIsing.columnHeight h.sorting x ∧
          TiltedIsing.columnHeight h.sorting x ≤ u} ∩ interfacePhysicalHistoryCylinder A η))
        atTop (𝓝 (μ.real ({h | l ≤ TiltedIsing.columnHeight h.sorting x ∧
          TiltedIsing.columnHeight h.sorting x ≤ u} ∩ interfacePhysicalHistoryCylinder A η))) := by
    let a : Cube := (x.1, x.2, l - 1)
    let b : Cube := (x.1, x.2, u)
    let E : Set InterfacePhysicalHistory :=
      {h | h.sorting a = true ∧ h.sorting b = false} ∩ interfacePhysicalHistoryCylinder A η
    have ht := interfacePhysicalHistory_box_event_tendsto Q μ hloc (insert a (insert b A)) E (by
      intro h g he
      have ha := (he a (by simp)).2.1
      have hb := (he b (by simp)).2.1
      have hC : h ∈ interfacePhysicalHistoryCylinder A η ↔ g ∈ interfacePhysicalHistoryCylinder A η := by
        unfold interfacePhysicalHistoryCylinder
        simp only [Set.mem_setOf_eq]
        constructor <;> intro hh c hc
        · obtain ⟨hi, hs, hm, hr⟩ := he c (by simp [hc])
          simpa only [← hi, ← hs, ← hm, ← hr] using hh c hc
        · obtain ⟨hi, hs, hm, hr⟩ := he c (by simp [hc])
          simpa only [hi, hs, hm, hr] using hh c hc
      simp only [E, Set.mem_inter_iff, Set.mem_setOf_eq, ha, hb, hC])
    have eq (ν : Measure InterfacePhysicalHistory)
        (hg : ∀ᵐ h ∂ν, IsGraphConfiguration h.sorting) :
        ν E = ν ({h | l ≤ TiltedIsing.columnHeight h.sorting x ∧
          TiltedIsing.columnHeight h.sorting x ≤ u} ∩ interfacePhysicalHistoryCylinder A η) := by
      apply measure_congr
      filter_upwards [hg] with h hh
      apply propext
      simp only [E, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, not_not]
      change ((h.sorting (x.1, x.2, l - 1) = true ∧ h.sorting (x.1, x.2, u) = false) ∧ _) ↔ _
      rw [hh x, hh x]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      have hi : (l - 1 < TiltedIsing.columnHeight h.sorting x ∧
          ¬ u < TiltedIsing.columnHeight h.sorting x) ↔
          l ≤ TiltedIsing.columnHeight h.sorting x ∧ TiltedIsing.columnHeight h.sorting x ≤ u := by omega
      rw [hi]
    rw [eq μ hμ] at ht
    have hh := ht.congr' (hQ.mono fun n hn => eq (Q n) hn)
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hh
  constructor
  · intro x k A η
    have he : {h : InterfacePhysicalHistory | k ≤ TiltedIsing.columnHeight h.sorting x ∧
        TiltedIsing.columnHeight h.sorting x ≤ k} = {h | TiltedIsing.columnHeight h.sorting x = k} := by
      ext h
      exact ⟨fun hh => le_antisymm hh.2 hh.1, fun hh => ⟨hh.ge, hh.le⟩⟩
    simpa only [he] using transition x k k A η
  · intro x ε hε
    let E (K : ℕ) : Set InterfacePhysicalHistory :=
      {h | (K : ℤ) < |TiltedIsing.columnHeight h.sorting x|}
    have hm (K : ℕ) : MeasurableSet (E K) :=
      ((measurable_columnHeight_cube x).comp measurable_interfacePhysicalHistory_sorting)
        (measurableSet_Ioi.preimage (measurable_of_countable (abs : ℤ → ℤ)))
    have hanti : Antitone E := fun i j hij _ hj =>
      (Int.ofNat_le.mpr hij).trans_lt hj
    have hzero : (⋂ K, E K) = ∅ := by
      ext h
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hh
      have H := hh (TiltedIsing.columnHeight h.sorting x).natAbs
      change ((TiltedIsing.columnHeight h.sorting x).natAbs : ℤ) <
        |TiltedIsing.columnHeight h.sorting x| at H
      rw [Int.natCast_natAbs] at H
      exact (lt_irrefl _) H
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (hm K).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hzero, measure_empty] at ht
    have ht' : Tendsto (fun K => μ.real (E K)) atTop (𝓝 0) :=
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp ht
    obtain ⟨K, hK⟩ := (ht'.eventually (Iio_mem_nhds hε)).exists
    refine ⟨K, ?_⟩
    have hT := transition x (-(K : ℤ)) (K : ℤ) ∅ (fun _ => (false, false, false, false))
    have hc : interfacePhysicalHistoryCylinder ∅ (fun _ => (false, false, false, false)) = Set.univ := by
      ext h
      simp [interfacePhysicalHistoryCylinder]
    have he : {h : InterfacePhysicalHistory | -(K : ℤ) ≤ TiltedIsing.columnHeight h.sorting x ∧
        TiltedIsing.columnHeight h.sorting x ≤ (K : ℤ)} = (E K)ᶜ := by
      ext h
      simp [E, abs_le]
    rw [hc, Set.inter_univ, he] at hT
    have htQ := hloc ∅ (fun _ => (false, false, false, false))
    rw [hc] at htQ
    have htR := (ENNReal.continuousAt_toReal (measure_ne_top μ Set.univ)).tendsto.comp htQ
    have hC : ∀ ν : Measure InterfacePhysicalHistory, ∀ [IsFiniteMeasure ν],
        ν.real (E K) = ν.real Set.univ - ν.real (E K)ᶜ := by
      intro ν _
      rw [measureReal_compl (hm K)]
      ring
    have htE : Tendsto (fun n => (Q n).real (E K)) atTop (𝓝 (μ.real (E K))) := by
      simpa only [hC, Function.comp_def, measureReal_def] using htR.sub hT
    exact htE.eventually (Iio_mem_nhds hK)

/--
Statement (Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The common-rooted histories converge locally with graph support as above.
The conclusion identifies the local limit of the actual self-rooted
finite-volume height laws as the self-rooted height under the decoded pair.
-/
theorem interfaceCanonicalRootedHeightLimit_of_graphs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (μ : ProbabilityMeasure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally
      (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) (μ : Measure _))
    (hQ : ∀ᶠ n in atTop, ∀ᵐ h ∂(interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n),
      IsGraphConfiguration h.sorting)
    (hμ : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), IsGraphConfiguration h.sorting) :
    TiltedIsing.ConvergesLocally (interfaceCanonicalRootedHeightLawSequence U β Θ)
      (((μ : Measure _).map interfaceHistoryHeightPair).map hmsosPhysicalRootedHeight) := by
  let Q := interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ
  haveI (n : ℕ+) : IsZeroOrProbabilityMeasure (Q n) := by
    haveI := interfacePhysicalHistoryLawSequence_isZeroOrProbability U β θ₁ θ₂ Θ n
    unfold Q interfaceReferenceRootedHistoryLawSequence
    infer_instance
  have hs := interfaceDecodedIntegerJointConvergence_of_graphs Q μ hloc hQ hμ
  have hconv := interfaceRerootBySorting_convergesLocally Q μ hloc hs
  simp only [Q, ← interfacePhysicalHistoryLawSequence_eq_reroot U β θ₁ θ₂ Θ] at hconv
  have hgt := ae_graph_rootedBySorting _ hμ
  have hheight := interfaceSortingHeight_convergesLocally _ _
    (fun n => interfacePhysicalHistoryLawSequence_ae_graph U β θ₁ θ₂ Θ n)
    (hgt.mono fun _ h => h.1) hconv
  have he : (interfacePhysicalHistoryHeight 0 ∘ interfaceHistoryRerootBySorting) =ᵐ[(μ : Measure _)]
      hmsosPhysicalRootedHeight ∘ interfaceHistoryHeightPair := by
    filter_upwards [hμ] with h hg
    funext z
    have hz : HasEnds (fun k : ℤ => h.sorting (z.1, z.2, k)) := by
      rw [funext (hg z)]
      exact hasEnds_graphColumn _
    exact columnHeight_interfaceHistoryRerootField _ h.sorting z hz
  rw [Measure.map_map hmsosPhysicalRootedHeight_continuous.measurable
    measurable_interfaceHistoryHeightPair, ← Measure.map_congr he,
    ← Measure.map_map (measurable_interfacePhysicalHistoryHeight 0)
      measurable_interfaceHistoryRerootBySorting]
  simpa only [← interfaceCanonicalRootedHeightLawSequence_eq_map U β θ₁ θ₂ Θ] using hheight

end TiltedIsing.Impl.Transfer
end
