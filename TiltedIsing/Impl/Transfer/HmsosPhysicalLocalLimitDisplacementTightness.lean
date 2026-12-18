-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMomentsStatement
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Tightness and passage of integer displacement tails to the limit

§6.3.1 [`sec:hmsos-reconstruction`]. A fixed-radius bound is only needed eventually along
the winding sequence. The finitely many earlier volumes are handled by
their probability normalization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section

private def strictTail (M : ℕ) : Set ℤ := {r | (M : ℤ) < |r|}

private theorem strictTail_antitone : Antitone strictTail := by
  intro m n h x hx
  exact (Int.ofNat_le.mpr h).trans_lt hx

private theorem prob_strictTail_tendsto_zero (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    Tendsto (fun M => μ (strictTail M)) atTop (𝓝 0) := by
  have h : (⋂ M, strictTail M) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hh := hx x.natAbs
    rw [strictTail, Set.mem_setOf_eq, Int.natCast_natAbs] at hh
    exact (lt_irrefl _ hh)
  simpa only [Function.comp_def, h, measure_empty] using tendsto_measure_iInter_atTop
    (μ := μ) (s := strictTail) (fun _ => (MeasurableSet.of_discrete).nullMeasurableSet)
    strictTail_antitone ⟨0, measure_ne_top _ _⟩

/-- Eventual upper bounds on each fixed integer tail give tightness when
the bounds themselves vanish with the radius. -/
theorem hmsosDisplacementsTight_of_eventual_tail (μ : ℕ → Measure ℤ)
    (hμ : ∀ k, IsProbabilityMeasure (μ k))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (ht : ∀ r : ℕ, 1 ≤ r → ∀ᶠ k in atTop,
      μ k {x | (r : ℤ) ≤ |x|} ≤ ENNReal.ofReal (b r)) :
    HmsosDisplacementsTight μ := by
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hb.eventually (gt_mem_nhds hε))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht r hr)
  have hearly (k : ℕ) : ∃ M : ℕ, μ k (strictTail M) ≤ ENNReal.ofReal ε := by
    letI := hμ k
    have hε' : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    obtain ⟨M, hM⟩ := ((prob_strictTail_tendsto_zero (μ k)).eventually
      (gt_mem_nhds hε')).exists
    exact ⟨M, hM.le⟩
  choose M hM using hearly
  refine ⟨max r ((Finset.range N).sup M), fun k => ?_⟩
  by_cases hk : N ≤ k
  · exact (measure_mono (fun x hx =>
      ((Int.ofNat_le.mpr (le_max_left _ _)).trans_lt hx).le)).trans
      ((hN k hk).trans (ENNReal.ofReal_le_ofReal hrε.le))
  · have hmax : M k ≤ max r ((Finset.range N).sup M) :=
      (Finset.le_sup (f := M) (Finset.mem_range.mpr (lt_of_not_ge hk))).trans (le_max_right _ _)
    exact (measure_mono (strictTail_antitone hmax)).trans (hM k)

/-- An eventual upper bound passes to any atomic subsequence limit. Test
first on finite subsets of the event, and then exhaust the whole event. -/
theorem hmsosDisplacementSubsequentialLimit_event_le
    (μ : ℕ → Measure ℤ) (ν : ProbabilityMeasure ℤ)
    (hν : HmsosDisplacementSubsequentialLimit μ ν)
    (E : Set ℤ) (b : ℝ)
    (ht : ∀ᶠ k in atTop, μ k E ≤ ENNReal.ofReal b) :
    (ν : Measure ℤ) E ≤ ENNReal.ofReal b := by
  classical
  obtain ⟨a, ha, hatom⟩ := hν
  let F (M : ℕ) := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ∈ E)
  have hFsub (M : ℕ) : (F M : Set ℤ) ⊆ E := fun x hx => (Finset.mem_filter.mp hx).2
  have hF (M : ℕ) : (ν : Measure ℤ) (F M : Set ℤ) ≤ ENNReal.ofReal b := by
    have hsum : Tendsto (fun k => μ (a k) (F M : Set ℤ)) atTop
        (𝓝 ((ν : Measure ℤ) (F M : Set ℤ))) := by
      have hsum (m : Measure ℤ) :
          m (F M : Set ℤ) = ∑ x ∈ F M, m {x} := by
        have hset : (⋃ x ∈ F M, ({x} : Set ℤ)) = (F M : Set ℤ) := by ext x; simp
        rw [← hset, measure_biUnion_finset]
        · intro x _ y _ hxy
          exact Set.disjoint_singleton.mpr hxy
        · exact fun x _ => measurableSet_singleton x
      simp_rw [hsum]
      exact tendsto_finset_sum _ fun x _ => hatom x
    exact le_of_tendsto hsum ((ha.tendsto_atTop.eventually ht).mono
      fun k hk => (measure_mono (hFsub M)).trans hk)
  have hmono : Monotone (fun M => (F M : Set ℤ)) := by
    intro m n h x hx
    obtain ⟨hx, hxE⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(neg_le_neg (Int.ofNat_le.mpr h)).trans hl,
        hu.trans (Int.ofNat_le.mpr h)⟩, hxE⟩
  have hcover : (⋃ M, (F M : Set ℤ)) = E := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨M,hM⟩ => hFsub M hM, fun hx => ⟨x.natAbs, ?_⟩⟩
    apply Finset.mem_filter.mpr
    rw [Finset.mem_Icc, Int.natCast_natAbs]
    exact ⟨abs_le.mp le_rfl, hx⟩
  rw [← hcover]
  exact le_of_tendsto (tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall hF)

end
end TiltedIsing.Impl.Transfer
end
