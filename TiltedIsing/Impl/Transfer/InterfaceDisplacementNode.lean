-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementFiniteBound
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementSpinLimit

/-! # The displacement tails from the primitive-group tail

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The finite-volume result and its physical spin
limit use the same constants. The only remaining quantitative input
is the primitive-group estimate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

private theorem interfaceHorizontalConditioning_of_local
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hloc : InterfaceJointConvergesLocally (fun n => (P n : Measure _)) (μJ : Measure _))
    (hpos : 0 < (μJ : Measure InterfaceJointLimitConfiguration).real interfaceJointHorizontalFace) :
    InterfaceJointHorizontalConditioningStatement P μJ := by
  have hface := interfaceJoint_event_tendsto hloc interfaceJointHorizontalFace {0} (by
    intro x y hxy
    change x.2 0 = 2 ↔ y.2 0 = 2
    rw [(hxy 0 (by simp)).2])
  refine ⟨hpos, hface, ?_⟩
  intro A C S
  have ht := interfaceJoint_event_tendsto hloc
    (interfaceJointHorizontalFace ∩ jointLimitProjection A C ⁻¹' S) (insert 0 (A ∪ C)) (by
      intro x y hxy
      have horigin : x.2 0 = y.2 0 := (hxy 0 (by simp)).2
      have hA : A.restrict x.1 = A.restrict y.1 := by
        funext a
        exact (hxy a (Finset.mem_insert_of_mem (Finset.mem_union_left _ a.2))).1
      have hC : C.restrict x.2 = C.restrict y.2 := by
        funext c
        exact (hxy c (Finset.mem_insert_of_mem (Finset.mem_union_right _ c.2))).2
      change (x.2 0 = 2 ∧ (A.restrict x.1, C.restrict x.2) ∈ S) ↔
        (y.2 0 = 2 ∧ (A.restrict y.1, C.restrict y.2) ∈ S)
      rw [horigin, hA, hC])
  exact ht.div hface hpos.ne'

private theorem interfaceCompactSlopeBox
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (hne : K.Nonempty) :
    ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ K, a < p.1 ∧ p.1 < b ∧ a < p.2 ∧ p.2 < b := by
  obtain ⟨p, hp, hmin⟩ := hK.1.exists_isMinOn hne
    (continuous_fst.min continuous_snd).continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.1.exists_isMaxOn hne
    (continuous_fst.max continuous_snd).continuousOn
  have hpp := hK.2 p hp
  have hpos : 0 < min p.1 p.2 := lt_min hpp.1 hpp.2
  refine ⟨min p.1 p.2 / 2, max q.1 q.2 + 1, by positivity, fun x hx => ?_⟩
  have hl : min p.1 p.2 ≤ min x.1 x.2 := hmin hx
  have hh : max x.1 x.2 ≤ max q.1 q.2 := hmax hx
  have h₁ := hl.trans (min_le_left x.1 x.2)
  have h₂ := hl.trans (min_le_right x.1 x.2)
  have h₃ := (le_max_left x.1 x.2).trans hh
  have h₄ := (le_max_right x.1 x.2).trans hh
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The primitive-group tail gives both the finite-volume and limiting
displacement tails for the actual conditioned law. -/
theorem interfaceDisplacementTails_of_primitiveGroup
    (hGroup : InterfaceActualPrimitiveGroupTailStatement) : InterfaceDisplacementTailStatement := by
  intro C₀ U K hK
  by_cases hne : K.Nonempty
  · obtain ⟨a, b, ha, hbox⟩ := interfaceCompactSlopeBox K hK hne
    let K' : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
    have hK' : CompactPositiveSlopes K' := by
      refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
      intro p hp
      exact ⟨ha.trans_le hp.1.1, ha.trans_le hp.2.1⟩
    obtain ⟨C, c, β₁, hC, hc, hβ₁, hfinite⟩ :=
      interfaceFiniteDisplacementTail_of_primitiveGroups hGroup U K' hK'
    obtain ⟨β₂, hBase⟩ := interfaceLimit_base_hypotheses U
    obtain ⟨β₃, _, hGraph⟩ := interfacePhysicalLowerGraphs_eventually_actual U
    obtain ⟨β₄, _, hRoot⟩ := interfacePhysicalRooted_eventually_actual U
    obtain ⟨β₅, hProb⟩ := eventually_isProbabilityMeasure_interfaceReferenceRootedHistoryLawSequence U
    let β₀ := max β₁ (max β₂ (max β₃ (max β₄ β₅)))
    refine ⟨C, c, 1 / 2, β₀, hC, hc, by norm_num, hβ₁.trans (le_max_left _ _), ?_⟩
    intro β hβ θ₁ θ₂ hθ Θ hΘ
    have hB₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
    have hBrest : max β₂ (max β₃ (max β₄ β₅)) ≤ β := (le_max_right _ _).trans hβ
    have hB₂ : β₂ ≤ β := (le_max_left _ _).trans hBrest
    have hBrest' : max β₃ (max β₄ β₅) ≤ β := (le_max_right _ _).trans hBrest
    have hB₃ : β₃ ≤ β := (le_max_left _ _).trans hBrest'
    have hBrest'' : max β₄ β₅ ≤ β := (le_max_right _ _).trans hBrest'
    have hB₄ : β₄ ≤ β := (le_max_left _ _).trans hBrest''
    have hB₅ : β₅ ≤ β := (le_max_right _ _).trans hBrest''
    obtain ⟨ha₁, hb₁, ha₂, hb₂⟩ := hbox (θ₁, θ₂) hθ
    have hratio : ∀ᶠ n : ℕ+ in atTop,
        (((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)),
          ((((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ))) ∈ K' := by
      filter_upwards [hΘ.1 (Ioo_mem_nhds ha₁ hb₁), hΘ.2 (Ioo_mem_nhds ha₂ hb₂)] with n hn₁ hn₂
      exact ⟨⟨hn₁.1.le, hn₁.2.le⟩, ⟨hn₂.1.le, hn₂.2.le⟩⟩
    obtain ⟨N, hN⟩ := hfinite β hB₁
    let Q := interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ
    have hFinite : ∀ᶠ n : ℕ+ in atTop, ∀ r : ℕ, 1 ≤ r → 2 * r ≤ (n : ℕ) →
        Q n (interfacePhysicalDisplacementEvent r) ≤
          ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
      filter_upwards [hratio, eventually_ge_atTop (Nat.succPNat N)] with n hn hnN
      have hNn : N ≤ (n : ℕ) := by
        change (Nat.succPNat N : ℕ) ≤ (n : ℕ) at hnN
        rw [Nat.succPNat_coe] at hnN
        omega
      exact hN θ₁ θ₂ Θ n hNn hn
    refine ⟨?_, ?_⟩
    · filter_upwards [hFinite] with n hn
      intro r hr hnr
      apply hn r hr
      have hnr' : (2 : ℝ) * (r : ℝ) ≤ ((n : ℕ) : ℝ) := by linarith
      exact_mod_cast hnr'
    · intro μJ hconv hmix _hplanar hdecode
      obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ hθ
      obtain ⟨_, hpositive⟩ := hBase β hB₂ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
      have hcond := interfaceHorizontalConditioning_of_local
        (interfaceJointLaw U β θ₁ θ₂ Θ) μJ hconv (hpositive 2)
      have hLocal := interfacePhysicalHistoryLocalLimit_of_decoding hcond hdecode
        (hProb β hB₅ θ₁ θ₂ Θ)
      intro r hr
      have ht := interfacePhysicalDisplacementTail_limit_of_spinLocal Q _ hLocal
        (hGraph β hB₃ θ₁ θ₂ Θ) (hRoot β hB₄ θ₁ θ₂ Θ) β C c hFinite r hr
      have hEvent : MeasurableSet (interfacePhysicalDisplacementEvent r) :=
        measurable_interfacePhysicalDisplacementMagnitude 0 (measurableSet_Ici (a := r))
      rw [Measure.map_apply hdecode.measurable hEvent] at ht
      exact ht
  · refine ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, le_rfl, ?_⟩
    intro β hβ θ₁ θ₂ hθ
    exact (hne ⟨_, hθ⟩).elim

/-! ## Statement

```lean
theorem interfaceDisplacementTails_of_primitiveGroup
    (hGroup : InterfaceActualPrimitiveGroupTailStatement) : InterfaceDisplacementTailStatement
```

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The input is the exact primitive-group tail on the
complete history law. The physical law is the actual
horizontal Palm law. The finite-volume range uses `η = 1/2`, and the
bound passes to the conditioned decoded limit at every integer radius.
The prefactor is uniform on the compact slope range. Moments are the
separate consequence `interfacePhysicalDisplacement_moments_of_limit_tail`.
-/

end TiltedIsing.Impl.Transfer
end
