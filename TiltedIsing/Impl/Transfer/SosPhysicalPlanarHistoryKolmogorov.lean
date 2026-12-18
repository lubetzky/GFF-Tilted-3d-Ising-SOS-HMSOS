-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import TiltedIsing.Impl.Probability.JointLimitCore
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Extension of compatible SOS code marginals

A countable product of discrete alphabets admits the Kolmogorov
extension of its compatible probability marginals. Padding the finite
laws and applying countable-product tightness also handles the
countable alphabet obtained by taking the union over all SOS radii.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open scoped Classical ENNReal NNReal
noncomputable section

section Extension
variable {I : Type*} [Countable I] {V : I → Type*}
    [∀ i, Countable (V i)] [∀ i, Nonempty (V i)]
    [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, DiscreteMeasurableSpace (V i)]

private def extendRecord (A : Finset I) (x : ∀ i : A, V i) (i : I) : V i :=
  if hi : i ∈ A then x ⟨i, hi⟩ else Classical.choice inferInstance

private theorem restrict_extendRecord {A B : Finset I} (h : A ⊆ B) :
    A.restrict ∘ extendRecord (V := V) B = Finset.restrict₂ h := by
  funext x i
  exact dif_pos (h i.property)

/-- The compatible window marginals determine one probability law on
the countable product. This is the Kolmogorov extension used for the SOS
history-code carrier. -/
theorem sosHistoryCode_kolmogorovExtension
    (p : ∀ A : Finset I, Measure (∀ i : A, V i))
    [∀ A, IsProbabilityMeasure (p A)] (hp : IsProjectiveMeasureFamily p) :
    ∃! Q : Measure (∀ i, V i), IsProjectiveLimit Q p := by
  let : Encodable I := Encodable.ofCountable I
  let A (n : ℕ) : Finset I := Finset.filterMap (Encodable.decode₂ I) (Finset.range n)
    (fun _ _ _ h₁ h₂ => (Encodable.decode₂_eq_some.mp h₁).symm.trans (Encodable.decode₂_eq_some.mp h₂))
  have hA (B : Finset I) : ∀ᶠ n in atTop, B ⊆ A n := by
    let e := (Encodable.encode : I → ℕ)
    filter_upwards [eventually_gt_atTop (B.sup e)] with n hn i hi
    exact (Finset.mem_filterMap _).mpr ⟨e i,
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup hi) hn),
      Encodable.encodek₂ i⟩
  let P (n : ℕ) : ProbabilityMeasure (∀ i, V i) :=
    ⟨(p (A n)).map (extendRecord (A n)), (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable _).aemeasurable).mpr inferInstance⟩
  have hmap (B : Finset I) : ∀ᶠ n in atTop,
      (P n : Measure _).map B.restrict = p B := by
    filter_upwards [hA B] with n hn
    change ((p (A n)).map (extendRecord (A n))).map B.restrict = _
    rw [Measure.map_map (Finset.measurable_restrict _) (measurable_of_countable _),
      restrict_extendRecord hn]
    exact (hp (A n) B hn).symm
  have hcoord (i : I) (ε : ℝ≥0) (hε : 0 < ε) :
      ∃ F : Finset (V i), ∀ n, (P n : Measure (∀ j, V j)) {x | x i ∉ F} ≤ ε := by
    let B : Finset I := {i}
    let eval : (∀ j : B, V j) → V i := fun x => x ⟨i, by simp [B]⟩
    let M (n : ℕ) := (P n : Measure (∀ j, V j)).map (fun x => x i)
    let μ := (p B).map eval
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
    let : ∀ n, IsProbabilityMeasure (M n) := fun n =>
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have hm : ∀ᶠ n in atTop, M n = μ := by
      filter_upwards [hmap B] with n hn
      have he := congrArg (fun ν : Measure (∀ j : B, V j) => ν.map eval) hn
      rw [Measure.map_map (measurable_of_countable _) (Finset.measurable_restrict _)] at he
      exact he
    obtain ⟨F, hF⟩ := jointLimit_tight_of_atoms M μ
      (fun x => tendsto_const_nhds.congr' (hm.mono fun _ hn => congrArg (fun ν : Measure (V i) => ν {x}) hn.symm))
      (ε : ℝ) hε
    refine ⟨F, fun n => ?_⟩
    have hS : MeasurableSet (F : Set (V i)) := F.measurableSet
    have hcomp := probReal_add_probReal_compl (μ := M n) hS
    have hle : (M n) (F : Set (V i))ᶜ ≤ ε := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
      change (M n).real (F : Set (V i))ᶜ ≤ (ε : ℝ)
      linarith [hF n]
    rwa [Measure.map_apply (measurable_pi_apply i) hS.compl] at hle
  have htight : IsTightMeasureSet (Set.range fun n => (P n : Measure (∀ i, V i))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' I
    choose F hF using fun i => hcoord i (δ i) (hδ i)
    let K : Set (∀ i, V i) := {x | ∀ i, x i ∈ F i}
    refine ⟨K, isCompact_pi_infinite (fun i => (F i).finite_toSet.isCompact), ?_⟩
    rintro μ ⟨n, rfl⟩
    have hK : Kᶜ = ⋃ i, {x | x i ∉ F i} := by
      ext x
      simp [K]
    rw [hK]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun i => hF i n)).trans hsum.le)
  have htight' : IsTightMeasureSet
      {((ν : ProbabilityMeasure (∀ i, V i)) : Measure (∀ i, V i)) | ν ∈ Set.range P} := by
    convert htight using 1
    ext μ
    constructor
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨P n, Set.mem_range_self n, rfl⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet htight'
  obtain ⟨Q, -, f, hf, hQ⟩ := hcompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have hproj : IsProjectiveLimit (Q : Measure _) p := by
    intro B
    have hd : Continuous (B.restrict (π := V)) := continuous_pi fun i => continuous_apply i.val
    apply Measure.ext_of_singleton
    intro x
    have hc : IsClopen (B.restrict (π := V) ⁻¹' {x}) :=
      (isClopen_discrete {x}).preimage hd
    have ht := ENNReal.tendsto_coe.mpr
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hQ hc)
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at ht
    have he (ν : ProbabilityMeasure (∀ i, V i)) :
        (ν : Measure _).map B.restrict {x} = (ν : Measure _) (B.restrict ⁻¹' {x}) :=
      Measure.map_apply hd.measurable (measurableSet_singleton x)
    simp_rw [← he] at ht
    have hu : ∀ᶠ n in atTop, ((P (f n) : Measure _).map B.restrict) {x} = p B {x} :=
      (hf.tendsto_atTop.eventually (hmap B)).mono fun n hn => by rw [hn]
    exact (tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hu)))
  exact ⟨Q, hproj, fun R hR => hR.unique hproj⟩

end Extension

end
end TiltedIsing.Impl.Transfer
end
