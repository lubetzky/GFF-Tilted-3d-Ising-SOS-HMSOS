-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderFiniteVolume

/-! # The finite-volume agreement of the decoder in the limit

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]: "This finite decoding again agrees on all sufficiently large tori"), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
(every limiting group is finite and planar; horizontal-face conditioning has the same convergence).
This file passes to the limit in the exact finite-volume bound `interfaceDecoder_fv_bound` of
`InterfaceDecoderFiniteVolume.lean` and proves `InterfaceDecoderFiniteVolumeAgreement` for the actual
laws `P_n = interfaceJointLaw` and `Q_n = interfaceReferenceRootedHistoryLawSequence`.

Source: as above.  Lean: `interfaceDecoderFiniteVolumeAgreement_of_limit`.
Quantifier order: `U`, `beta_0`, `beta >= beta_0`, `theta_1 theta_2 > 0`, an admissible winding sequence
`Theta`, a probability measure `mu_J` on the joint-limit carrier.  Premises (clauses of
`InterfaceJointDiagonalLimitStatement`, not proved here): `InterfaceJointConvergesLocally` of the
actual laws to `mu_J`, `InterfaceJointStationaryMixing mu_J`, `InterfaceJointGroupsFinitePlanar mu_J`.
Conclusion: `InterfaceDecoderFiniteVolumeAgreement` for `P`, `Q` and `interfaceDecode`.  Constants: `beta_0`
depends only on `U`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

noncomputable section

theorem interfaceDecEsc_antitone (A : Finset Cube) : Antitone (fun N => InterfaceDecEsc A N) := by
  intro N N' h x hx
  obtain ⟨c, hc, hw⟩ := hx
  exact ⟨c, hc, fun m hm => hw m (lt_of_lt_of_le hm h)⟩

theorem measurableSet_interfaceDecEsc (A : Finset Cube) (N : ℕ) :
    MeasurableSet (InterfaceDecEsc A N) :=
  measurableSet_of_box (interfaceDecAnchorBox A N) (fun x => x ∈ InterfaceDecEsc A N)
    (interfaceDecEsc_box_iff A N)

/-- **The escape events decrease to a null set**: when a witness exists for every column, for every
finite set of cubes some cutoff `N` contains the least witness of every column. -/
theorem interfaceDecEsc_iInter_subset (A : Finset Cube) :
    (⋂ N, InterfaceDecEsc A N) ⊆
      {x : InterfaceJointLimitConfiguration | ¬ ∀ v : ℤ × ℤ, ∃ k : ℤ,
        InterfaceDecAnchorWitness x.2 v k} := by
  intro x hx hall
  have hex : ∀ c : Cube, ∃ m : ℕ, InterfaceDecAnchorWitness x.2 (c.1, c.2.1) (interfaceDecCand m) := by
    intro c
    obtain ⟨k, hk⟩ := hall (c.1, c.2.1)
    exact ⟨Equiv.intEquivNat k, by simpa [interfaceDecCand] using hk⟩
  choose m hm using hex
  have hx' := Set.mem_iInter.mp hx (A.sup fun c => m c + 1)
  obtain ⟨c, hc, hw⟩ := hx'
  exact hw (m c) (Nat.lt_of_succ_le (Finset.le_sup (f := fun c => m c + 1) hc)) (hm c)

/-- The mass of the escape event tends to `0` when a witness exists almost surely. -/
theorem interfaceDecEsc_tendsto (μ : Measure InterfaceJointLimitConfiguration)
    [IsProbabilityMeasure μ]
    (hwit : ∀ᵐ c ∂μ, ∀ v : ℤ × ℤ, ∃ k : ℤ, InterfaceDecAnchorWitness c.2 v k) (A : Finset Cube) :
    Tendsto (fun N => μ.real (InterfaceDecEsc A N)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (fun N => (measurableSet_interfaceDecEsc A N).nullMeasurableSet)
    (interfaceDecEsc_antitone A) ⟨0, measure_ne_top μ _⟩
  have h0 : μ (⋂ N, InterfaceDecEsc A N) = 0 :=
    measure_mono_null (interfaceDecEsc_iInter_subset A) (ae_iff.1 hwit)
  rw [h0] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, Measure.real] using this

/-- The bad event has no more mass than the escape event when the groups are almost surely planar. -/
theorem interfaceDecBad_real_le (μ : Measure InterfaceJointLimitConfiguration)
    [IsProbabilityMeasure μ] (hplanar : ∀ᵐ x ∂μ, ∀ s, (x.1 s).isSome) (A : Finset Cube) (N : ℕ) :
    μ.real (InterfaceDecBad A N) ≤ μ.real (InterfaceDecEsc A N) := by
  have hnp : μ (InterfaceDecNonPlanar A N) = 0 := by
    have hsub : InterfaceDecNonPlanar A N ⊆ {x : InterfaceJointLimitConfiguration |
        ¬ ∀ s, (x.1 s).isSome} := by
      intro x hx hall
      obtain ⟨s, -, hs⟩ := hx
      have := hall s
      rw [hs] at this
      simp at this
    exact measure_mono_null hsub (ae_iff.1 hplanar)
  have h : μ (InterfaceDecBad A N) ≤ μ (InterfaceDecEsc A N) := by
    calc μ (InterfaceDecBad A N) ≤ μ (InterfaceDecNonPlanar A N) + μ (InterfaceDecEsc A N) :=
          measure_union_le _ _
      _ = μ (InterfaceDecEsc A N) := by rw [hnp, zero_add]
  exact ENNReal.toReal_mono (measure_ne_top μ _) h

/-- **The finite-volume agreement of the decoder for the actual laws, for a local limit with almost
surely finite planar groups.** -/
theorem interfaceDecoderFiniteVolumeAgreement_of_limit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        InterfaceJointStationaryMixing μJ → InterfaceJointGroupsFinitePlanar μJ →
        InterfaceDecoderFiniteVolumeAgreement
          (fun n => interfaceJointLaw U β θ₁ θ₂ Θ n)
          (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) interfaceDecode := by
  obtain ⟨β₁, hfv⟩ := interfaceDecoder_fv_bound U
  obtain ⟨β₂, hbase⟩ := interfaceLimit_base_hypotheses U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hstat hplanar A η => ?_⟩
  have hb1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  obtain ⟨hvalid, hpos⟩ := hbase β ((le_max_right _ _).trans hβ) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
  have hwit := interfaceDecAnchorWitness_ae μJ hvalid hstat hpos
  have hFpos : 0 < (μJ : Measure InterfaceJointLimitConfiguration).real
      interfaceJointHorizontalFace := hpos 2
  have hFlim : Tendsto (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n :
      Measure InterfaceJointLimitConfiguration).real interfaceJointHorizontalFace) atTop
      (𝓝 ((μJ : Measure InterfaceJointLimitConfiguration).real interfaceJointHorizontalFace)) :=
    interfaceJoint_event_tendsto hconv interfaceJointHorizontalFace {0} (fun x y h => by
      change x.2 0 = 2 ↔ y.2 0 = 2
      rw [(h 0 (Finset.mem_singleton_self 0)).2])
  have hBadlim : ∀ N, Tendsto (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n :
      Measure InterfaceJointLimitConfiguration).real (InterfaceDecBad A N)) atTop
      (𝓝 ((μJ : Measure InterfaceJointLimitConfiguration).real (InterfaceDecBad A N))) :=
    fun N => interfaceJoint_event_tendsto hconv (InterfaceDecBad A N)
      (interfaceDecSites A N ∪ interfaceDecAnchorBox A N) (interfaceDecBad_box A N)
  have hEsc := interfaceDecEsc_tendsto (μJ : Measure InterfaceJointLimitConfiguration) hwit A
  have hq : ∀ N, Tendsto (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n :
      Measure InterfaceJointLimitConfiguration).real (InterfaceDecBad A N) /
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
        interfaceJointHorizontalFace) atTop
      (𝓝 ((μJ : Measure InterfaceJointLimitConfiguration).real (InterfaceDecBad A N) /
        (μJ : Measure InterfaceJointLimitConfiguration).real interfaceJointHorizontalFace)) :=
    fun N => (hBadlim N).div hFlim hFpos.ne'
  have hsmall : Tendsto (fun N => (μJ : Measure InterfaceJointLimitConfiguration).real
      (InterfaceDecBad A N) / (μJ : Measure InterfaceJointLimitConfiguration).real
        interfaceJointHorizontalFace) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun N => (μJ : Measure InterfaceJointLimitConfiguration).real
      (InterfaceDecEsc A N) / (μJ : Measure InterfaceJointLimitConfiguration).real
        interfaceJointHorizontalFace)
      (fun N => div_nonneg measureReal_nonneg hFpos.le) (fun N => ?_) ?_
    · exact div_le_div_of_nonneg_right (interfaceDecBad_real_le _ hplanar A N) hFpos.le
    · simpa using hEsc.div_const ((μJ : Measure InterfaceJointLimitConfiguration).real
        interfaceJointHorizontalFace)
  have key : ∀ N, ∀ᶠ n in atTop, |(interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n).real
        (interfacePhysicalHistoryCylinder A η) -
      ((interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)[|
        interfaceJointHorizontalFace]).real
        (interfaceDecode ⁻¹' interfacePhysicalHistoryCylinder A η)| ≤
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
          (InterfaceDecBad A N) /
        (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
          interfaceJointHorizontalFace := by
    intro N
    refine Filter.eventually_atTop.2 ⟨3, fun n hn => ?_⟩
    exact (hfv β hb1 θ₁ θ₂ Θ n (by exact_mod_cast hn) A η N).2
  refine tendsto_order.2 ⟨fun a' ha' => Filter.Eventually.of_forall fun n => lt_of_lt_of_le ha'
    (abs_nonneg _), fun a' ha' => ?_⟩
  obtain ⟨N, hN⟩ := (hsmall.eventually (gt_mem_nhds ha')).exists
  filter_upwards [key N, (hq N).eventually (gt_mem_nhds hN)] with n h1 h2
  exact lt_of_le_of_lt h1 h2

end

end TiltedIsing.Impl.Transfer

end
