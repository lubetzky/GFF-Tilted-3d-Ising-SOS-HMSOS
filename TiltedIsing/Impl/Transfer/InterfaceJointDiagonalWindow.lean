-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalBase
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeWindow
import TiltedIsing.Impl.Probability.JointLimitTVEvents

/-! # Group-law pushforwards in the interface annealed estimate -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory TiltedIsing.Impl TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal InterfaceDiscreteMeasurable

noncomputable section

/-- At each positive-mass reference tiling, the complete conditional
window law is the site observation of the complete visible-group law
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). -/
theorem interfaceJointLaw_conditionalWindow_eq_largeBeta {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2),
      interfaceImageMeasure U β hn {M} ≠ 0 → ∀ A : Finset (ℤ × ℤ),
      let P := interfaceJointLaw U β θ₁ θ₂ Θ n
      letI : IsProbabilityMeasure (P : Measure InterfaceJointLimitConfiguration) := P.property
      let enl := interfaceWitnessEnlargement U β M
      let T := A.image (fun x => quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex x))
      jointLimitConditional (P : Measure InterfaceJointLimitConfiguration) A
        (interfaceJointBaseField M) =
        (interfaceCompleteMeasure U β hn M enl T).map
          (fun G => interfaceKernelLawPhysicalSites enl G A) := by
  obtain ⟨β₀, hcond⟩ := interfaceJointLaw_condDistrib_at_base_largeBeta U
  refine ⟨β₀, fun β hβ θ₁ θ₂ Θ n hn M hM A => ?_⟩
  dsimp only
  let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n
  let : IsProbabilityMeasure P := (interfaceJointLaw U β θ₁ θ₂ Θ n).property
  have hc : jointLimitConditional P A (interfaceJointBaseField M) =
      (interfaceCompleteHistoryMeasure U β hn M).map
        (fun X => A.restrict (interfaceJointEncode U β M X).1) :=
    hcond β hβ θ₁ θ₂ Θ n hn M hM A.restrict (Finset.measurable_restrict A)
  change jointLimitConditional P A (interfaceJointBaseField M) = _
  rw [hc]
  apply Measure.ext fun E hE => ?_
  rw [Measure.map_apply measurable_from_top hE, Measure.map_apply measurable_from_top hE]
  unfold interfaceCompleteHistoryMeasure interfaceCompleteMeasure
  rw [Measure.smul_apply, Measure.smul_apply, Measure.sum_apply _ (measurable_from_top hE),
    Measure.sum_apply _ (measurable_from_top hE)]
  congr 1
  apply tsum_congr
  intro X
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurable_from_top hE)]
  congr 1
  simp only [Set.indicator, Set.mem_preimage, interfaceKernelLawPhysicalSites_window_eq_encoder,
    Finset.restrict_def, Pi.one_apply]

/-- A realization of the prescribed period identifies the selected finite
kernel whenever the comparison of its site observations holds
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceJointWindowKt_eq_of_realization_comparison {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin n : ℕ}
    {A : Finset (ℤ × ℤ)} {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b) (hq : (q.n : ℕ) = n)
    (hcompare : ∀ q' : InterfaceKernelLawRealization U β margin A r b,
      (q'.n : ℕ) = n → interfaceKernelLawRealizationLaw q' = interfaceKernelLawRealizationLaw q) :
    interfaceKernelLawKt U β margin n A r b = (interfaceKernelLawRealizationLaw q).toMeasure := by
  have h : ∃ q' : InterfaceKernelLawRealization U β margin A r b, (q'.n : ℕ) = n := ⟨q, hq⟩
  change interfaceKernelLawFiniteMeasure U β margin n A r b = _
  rw [interfaceKernelLawFiniteMeasure, dite_eq_left h,
    hcompare h.choose h.choose_spec]

/-- A physical realization's restricted site law is the site observation
of the normalized restricted visible-group measure (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceJointWindowRealizationLaw_toMeasure {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ}
    {A : Finset (ℤ × ℤ)} {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b) :
    let enl := interfaceWitnessEnlargement U β q.M
    let T := A.image (fun x => quotientHex (diagonalLattice q.n q.a q.c) (blackVertex x))
    (interfaceKernelLawRealizationLaw q).toMeasure =
      (interfaceRestrictedMeasure U β q.hn q.M enl (flatTorusProjection q.n q.a q.c 0) r T).map
        (fun G => interfaceKernelLawPhysicalSites enl G A) := by
  dsimp only
  unfold interfaceKernelLawRealizationLaw interfaceKernelLawRestrictedSites
    interfacePerturbedRestrictedKernelOfFiniteSum interfaceRestrictedMeasure interfaceWindowMeasure
  rw [PMF.map_comp]
  apply Measure.ext_of_singleton
  intro s
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
    Measure.map_apply measurable_from_top (measurableSet_singleton _),
    Measure.smul_apply, Measure.sum_apply _ (measurable_from_top (measurableSet_singleton _))]
  rw [smul_eq_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro X
  simp only [PMF.normalize_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurable_from_top (measurableSet_singleton _))]
  simp only [Set.indicator, Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff]
  split_ifs <;> simp_all [eq_comm, mul_comm]

/-- A site observation costs at most a factor two when the annealed
estimate in event total variation is read in the consumer's full ℓ¹
convention (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]; Lemma 6.7 [`lem:joint-limit`]). -/
theorem interfaceJointWindowTV_le_of_eventTV {O Y : Type*}
    [MeasurableSpace O] [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ ν : Measure O) (read : O → Y) (hread : Measurable read)
    [IsProbabilityMeasure (μ.map read)] [IsProbabilityMeasure (ν.map read)]
    (hfinite : interfaceEventTV μ ν ≠ ∞) :
    jointLimitTV (μ.map read) (ν.map read) ≤ 2 * (interfaceEventTV μ ν).toReal := by
  have h := jointLimitTV_toMeasure_le_two_mul (μ.map read).toPMF (ν.map read).toPMF
    (interfaceEventTV μ ν).toReal (fun E => by
      have hE : MeasurableSet E := (Set.to_countable E).measurableSet
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE,
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE, Measure.toPMF_toMeasure,
        Measure.toPMF_toMeasure, Measure.map_apply hread hE, Measure.map_apply hread hE]
      change |μ.real (read ⁻¹' E) - ν.real (read ⁻¹' E)| ≤ _
      have he : ENNReal.ofReal |μ.real (read ⁻¹' E) - ν.real (read ⁻¹' E)| ≤
          interfaceEventTV μ ν := by
        unfold interfaceEventTV
        exact le_iSup (fun F : Set O => ENNReal.ofReal |μ.real F - ν.real F|) (read ⁻¹' E)
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
        rw [ENNReal.ofReal_toReal hfinite]
        exact he))
  simpa only [Measure.toPMF_toMeasure] using h

end

end TiltedIsing.Impl.Transfer
