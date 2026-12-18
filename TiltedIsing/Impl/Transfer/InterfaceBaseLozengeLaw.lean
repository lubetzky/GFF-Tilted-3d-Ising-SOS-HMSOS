-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceBaseValidity
public import TiltedIsing.Impl.Transfer.InterfaceBaseDensity
public import TiltedIsing.Impl.Transfer.ProperLiftUnconditional

/-! # The base marginal of a stationary mixing limit is a stationary ergodic lozenge law

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and Lemma 6.15 [`lem:physical-reconstruction`].  The decoder reads the reference from the base orientations of the joint
carrier.  To place the limiting base field in the setting of the proper-lift theorem
(`positive_density_proper_lift_unconditional`) we realize its law as a `StationaryErgodicLozengeLaw`.

Let `μ` be a probability measure on the joint carrier such that (i) almost every configuration has a valid
base field (`InterfaceBaseValid`, `interfaceBaseValid_ae_of_convergesLocally`); (ii) `μ` is stationary and
mixing under reindexing of the sites (`InterfaceJointStationaryMixing`); (iii) the three orientations have
positive density at the origin (`interfaceBaseDensity_limit`).  The push-forward of `μ` under
`c ↦ interfaceInv c.2` (the matching of the base field) is stationary under all translations of the plane
(the translation of the matching of a valid field is the matching of the shifted field,
`translatePlaneMatching_interfaceInv`), ergodic (mixing implies ergodicity: an invariant event `E` satisfies
`μ(E ∩ shift_v⁻¹ E) = μ(E)` for all `v`, so `μ(E) = μ(E)²`), and has positive orientation densities.

Source: Lemma 6.15 [`lem:physical-reconstruction`] and Lemma 6.5 [`lem:positive-density-proper-lift`]
(the setting of the stationary ergodic lozenge law).  Lean: `interfaceLozengeLaw μ hvalid hstat hpos` is a
`StationaryErgodicLozengeLaw` whose measure is the push-forward `interfaceBaseMatchingLaw μ`.  Premises:
`hvalid` (discharged by `interfaceBaseValid_ae_of_convergesLocally`), `hstat` (a premise of the decoding
contract), `hpos` (discharged by `interfaceBaseDensity_limit` and the positivity of the slopes).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

noncomputable section

/-- The law on plane matchings of the matching of the base field. -/
def interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) :
    Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  μ.map (fun c => interfaceInv c.2)

theorem measurable_interfaceInvConfig :
    Measurable (fun c : InterfaceJointLimitConfiguration => interfaceInv c.2) :=
  measurable_interfaceInv.comp measurable_snd

theorem interfaceBaseMatchingLaw_apply (μ : Measure InterfaceJointLimitConfiguration)
    {A : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching} (hA : MeasurableSet A) :
    interfaceBaseMatchingLaw μ A = μ {c | interfaceInv c.2 ∈ A} := by
  unfold interfaceBaseMatchingLaw
  rw [Measure.map_apply measurable_interfaceInvConfig hA]
  rfl

instance (μ : Measure InterfaceJointLimitConfiguration) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (interfaceBaseMatchingLaw μ) :=
  by unfold interfaceBaseMatchingLaw; infer_instance

/-- The matching law is translation invariant. -/
theorem interfaceBaseMatchingLaw_translate (μ : Measure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂μ, InterfaceBaseValid c.2)
    (hstat : ∀ v : ℤ × ℤ, MeasurePreserving (interfaceJointLimitShift v) μ μ) (k : HexCoord)
    {A : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching} (hA : MeasurableSet A) :
    interfaceBaseMatchingLaw μ ((translatePlaneMatching (-k)) ⁻¹' A) =
      interfaceBaseMatchingLaw μ A := by
  have hT : Measurable (fun M => translatePlaneMatching (-k) M) :=
    measurable_translatePlaneMatching (-k)
  have hE : MeasurableSet {c : InterfaceJointLimitConfiguration | interfaceInv c.2 ∈ A} :=
    hA.preimage measurable_interfaceInvConfig
  rw [interfaceBaseMatchingLaw_apply μ (hT hA), interfaceBaseMatchingLaw_apply μ hA]
  have hae : {c : InterfaceJointLimitConfiguration |
      interfaceInv c.2 ∈ (translatePlaneMatching (-k)) ⁻¹' A} =ᵐ[μ]
      interfaceJointLimitShift k ⁻¹' {c | interfaceInv c.2 ∈ A} := by
    filter_upwards [hvalid] with c hc
    change (translatePlaneMatching (-k) (interfaceInv c.2) ∈ A) =
      (interfaceInv (interfaceJointLimitShift k c).2 ∈ A)
    rw [translatePlaneMatching_interfaceInv hc k]
    rfl
  rw [measure_congr hae, (hstat k).measure_preimage hE.nullMeasurableSet]

/-- **Mixing implies ergodicity for the matching law.** -/
theorem interfaceBaseMatchingLaw_ergodic (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    {A : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching} (hA : MeasurableSet A)
    (hinv : ∀ k : HexCoord, (translatePlaneMatching (-k)) ⁻¹' A = A) :
    interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) A = 0 ∨
      interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) Aᶜ = 0 := by
  set E : Set InterfaceJointLimitConfiguration := {c | interfaceInv c.2 ∈ A} with hEdef
  have hE : MeasurableSet E := hA.preimage measurable_interfaceInvConfig
  have hae : ∀ v : ℤ × ℤ, interfaceJointLimitShift v ⁻¹' E =ᵐ[(μ : Measure _)] E := by
    intro v
    filter_upwards [hvalid] with c hc
    change (interfaceInv (interfaceJointLimitShift v c).2 ∈ A) = (interfaceInv c.2 ∈ A)
    have h1 : interfaceInv (interfaceJointLimitShift v c).2 =
        translatePlaneMatching (-v) (interfaceInv c.2) :=
      (translatePlaneMatching_interfaceInv hc v).symm
    rw [h1]
    have h2 := Set.ext_iff.mp (hinv v) (interfaceInv c.2)
    exact propext h2
  have hconst : ∀ v : ℤ × ℤ, (μ : Measure InterfaceJointLimitConfiguration).real
      (E ∩ interfaceJointLimitShift v ⁻¹' E) = (μ : Measure InterfaceJointLimitConfiguration).real E := by
    intro v
    have : E ∩ interfaceJointLimitShift v ⁻¹' E =ᵐ[(μ : Measure _)] E := by
      filter_upwards [hae v] with c hc
      change (c ∈ E ∧ c ∈ interfaceJointLimitShift v ⁻¹' E) = (c ∈ E)
      have hc' : (c ∈ interfaceJointLimitShift v ⁻¹' E) = (c ∈ E) := hc
      rw [hc', and_self]
    rw [Measure.real, Measure.real, measure_congr this]
  have hlim := hstat.2 E E hE hE
  have hlim' : Tendsto (fun _ : ℤ × ℤ => (μ : Measure InterfaceJointLimitConfiguration).real E)
      cofinite (𝓝 ((μ : Measure InterfaceJointLimitConfiguration).real E *
        (μ : Measure InterfaceJointLimitConfiguration).real E)) :=
    hlim.congr (fun v => hconst v)
  have hr := tendsto_nhds_unique hlim' tendsto_const_nhds
  set r := (μ : Measure InterfaceJointLimitConfiguration).real E with hr_def
  have hr01 : r = 0 ∨ r = 1 := by
    have : r * (r - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hnu : interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) A =
      (μ : Measure InterfaceJointLimitConfiguration) E :=
    interfaceBaseMatchingLaw_apply _ hA
  rcases hr01 with h | h
  · left
    rw [hnu]
    have hfin : (μ : Measure InterfaceJointLimitConfiguration) E ≠ ∞ := measure_ne_top _ _
    rcases (ENNReal.toReal_eq_zero_iff _).mp h with h0 | h0
    · exact h0
    · exact absurd h0 hfin
  · right
    have : IsProbabilityMeasure (interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)) :=
      inferInstance
    have h1 : interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) A = 1 := by
      rw [hnu]
      have hfin : (μ : Measure InterfaceJointLimitConfiguration) E ≠ ∞ := measure_ne_top _ _
      have : ((μ : Measure InterfaceJointLimitConfiguration) E).toReal = 1 := h
      rw [← ENNReal.toReal_eq_one_iff]
      exact this
    exact (prob_compl_eq_zero_iff hA).mpr h1

theorem interfaceBaseMatchingLaw_density (μ : Measure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂μ, InterfaceBaseValid c.2) (i : Fin 3) :
    interfaceBaseMatchingLaw μ {M | M.val (blackVertex (0, 0)) = i} =
      μ (interfaceBaseEvent 0 i) := by
  rw [interfaceBaseMatchingLaw_apply μ (orientation_event_measurable _ i)]
  refine measure_congr ?_
  filter_upwards [hvalid] with c hc
  change ((interfaceInv c.2).val (blackVertex (0, 0)) = i) = (c.2 0 = i)
  have := congrFun (interfaceBlackOrientationField_interfaceInv hc) 0
  simp only [interfaceBlackOrientationField] at this
  have h0 : ((0 : ℤ × ℤ)) = (0, 0) := rfl
  rw [h0] at this
  rw [this]
  rfl

/-- **The stationary ergodic lozenge law of the base field of a stationary mixing limit.** -/
def interfaceLozengeLaw (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    StationaryErgodicLozengeLaw where
  measure := interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)
  probability := inferInstance
  stationary_integral := by
    intro k g hg
    have hmap : (interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)).map
        (fun M => translatePlaneMatching (-k) M) =
          interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) := by
      ext A hA
      rw [Measure.map_apply (measurable_translatePlaneMatching (-k)) hA]
      exact interfaceBaseMatchingLaw_translate _ hvalid hstat.1 k hA
    have hgaes : AEStronglyMeasurable g ((interfaceBaseMatchingLaw
        (μ : Measure InterfaceJointLimitConfiguration)).map
          (fun M => translatePlaneMatching (-k) M)) := by
      rw [hmap]
      exact hg.aestronglyMeasurable
    calc (∫ M, g (translatePlaneMatching (-k) M)
          ∂interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)) =
        ∫ M, g M ∂(interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)).map
          (fun M => translatePlaneMatching (-k) M) :=
          (integral_map (measurable_translatePlaneMatching (-k)).aemeasurable hgaes).symm
      _ = ∫ M, g M ∂interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration) := by
          rw [hmap]
  stationary_set := fun k A hA => interfaceBaseMatchingLaw_translate _ hvalid hstat.1 k hA
  ergodic := fun A hA hinv => interfaceBaseMatchingLaw_ergodic μ hvalid hstat hA hinv
  density_positive := by
    intro i
    have h := interfaceBaseMatchingLaw_density (μ : Measure InterfaceJointLimitConfiguration)
      hvalid i
    have hr : (interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)).real
        {M | M.val (blackVertex (0, 0)) = i} =
        (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i) := by
      rw [Measure.real, Measure.real, h]
    rw [hr]
    exact hpos i

/-- **The base orientation field of a stationary mixing limit is almost surely the orientation field of a
plane tiling whose matching surface is a graph**: the proper-lift theorem applied to the lozenge law of the
base field. -/
theorem interfaceBase_graph_ae (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration),
      IsGraphConfiguration (matchingSurface (interfaceInv c.2)) := by
  have h := positive_density_proper_lift_unconditional (interfaceLozengeLaw μ hvalid hstat hpos)
  have h2 : ∀ᵐ M ∂(interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)),
      IsGraphConfiguration (matchingSurface M) := by
    filter_upwards [h] with M hM
    exact hM.2.1.2.2.1
  exact ae_of_ae_map measurable_interfaceInvConfig.aemeasurable h2

end

end TiltedIsing.Impl.Transfer

end
