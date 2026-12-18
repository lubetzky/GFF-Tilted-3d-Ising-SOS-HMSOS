-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalWindow

/-! # Annealed TV on the encoded interface carrier -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal InterfaceDiscreteMeasurable

noncomputable section

/-- The geometric annealed event bound transfers to the actual joint law once
the selected finite kernel has been identified at the sampled base tilings.
The full ℓ¹ convention doubles the bound (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/
theorem interfaceJointLaw_annealedTV_le_of_kernelRestrictedComparison {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)) (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) (d : ℝ),
      ∀ (K : Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV)
        (A → InterfaceKernelLawW)) [IsMarkovKernel K],
      let law := interfaceJointLaw U β θ₁ θ₂ Θ n
      let P := (law : Measure InterfaceJointLimitConfiguration)
      letI : IsProbabilityMeasure P := law.property
      let T := A.image (fun x => quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex x))
      let B := interfaceKernelLawPatch margin A r
      let o := flatTorusProjection n (Θ n).1 (Θ n).2 0
      (∀ M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2,
        interfaceImageMeasure U β hn {M} ≠ 0 →
        K (B.restrict (interfaceJointBaseField M)) =
          (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T).map
            (fun G => interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) G A)) →
      interfaceImageExpectationENN U β hn (fun M =>
        interfaceEventTV
          (interfaceCompleteMeasure U β hn M (interfaceWitnessEnlargement U β M) T)
          (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T)) ≤
        ENNReal.ofReal d →
      0 ≤ d →
      ∫ p, jointLimitTV (jointLimitConditional P A p.2) (K (B.restrict p.2)) ∂P ≤ 2 * d := by
  obtain ⟨β₁, hbase⟩ := interfaceJointLaw_baseMarginal_largeBeta U
  obtain ⟨β₂, hcomplete⟩ := interfaceJointLaw_conditionalWindow_eq_largeBeta U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ Θ n hn margin A r d K _ => ?_⟩
  dsimp only
  intro hcompare hbound hd
  let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n
  let : IsProbabilityMeasure P := (interfaceJointLaw U β θ₁ θ₂ Θ n).property
  let μ := interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn
  let T := A.image (fun x => quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex x))
  let B := interfaceKernelLawPatch margin A r
  let o := flatTorusProjection n (Θ n).1 (Θ n).2 0
  let obs (b : (ℤ × ℤ) → InterfaceJointLimitBase) :=
    jointLimitTV (jointLimitConditional P A b) (K (B.restrict b))
  let tv (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2) :=
    interfaceEventTV
      (interfaceCompleteMeasure U β hn M (interfaceWitnessEnlargement U β M) T)
      (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T)
  have hm : Measurable obs := by
    unfold obs jointLimitTV Measure.real
    exact Measurable.tsum fun s =>
      (((jointLimitConditional P A).measurable_coe (measurableSet_singleton s)).ennreal_toReal.sub
        (((K.measurable_coe (measurableSet_singleton s)).comp
          (Finset.measurable_restrict B)).ennreal_toReal)).abs
  have hnonneg : ∀ᵐ M ∂μ, 0 ≤ obs (interfaceJointBaseField M) :=
    Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _
  change (∫ p : InterfaceJointLimitConfiguration, obs p.2 ∂P) ≤ _
  rw [← integral_map_of_stronglyMeasurable measurable_snd hm.stronglyMeasurable,
    show P.map Prod.snd = μ.map interfaceJointBaseField from
      hbase β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n hn,
    integral_map_of_stronglyMeasurable measurable_from_top hm.stronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnonneg
      (hm.comp measurable_from_top).aestronglyMeasurable]
  change (∫⁻ M, tv M ∂μ) ≤ ENNReal.ofReal d at hbound
  have htv : ∀ᵐ M ∂μ, ENNReal.ofReal (obs (interfaceJointBaseField M)) ≤ 2 * tv M := by
    refine ae_iff_of_countable.mpr fun M hM => ?_
    by_cases htop : tv M = ∞
    · simp [htop]
    let read (G : InterfaceObservationOf M) :=
      interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) G A
    let full := interfaceCompleteMeasure U β hn M (interfaceWitnessEnlargement U β M) T
    let rest := interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T
    have hc : jointLimitConditional P A (interfaceJointBaseField M) = full.map read :=
      hcomplete β ((le_max_right _ _).trans hβ) θ₁ θ₂ Θ n hn M hM A
    have hr : K (B.restrict (interfaceJointBaseField M)) = rest.map read := hcompare M hM
    let : IsProbabilityMeasure (full.map read) := hc ▸ inferInstance
    let : IsProbabilityMeasure (rest.map read) := hr ▸ inferInstance
    have hread : Measurable read := measurable_from_top
    have hle := interfaceJointWindowTV_le_of_eventTV full rest read hread htop
    change ENNReal.ofReal (jointLimitTV (jointLimitConditional P A (interfaceJointBaseField M))
      (K (B.restrict (interfaceJointBaseField M)))) ≤ 2 * tv M
    rw [hc, hr]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal htop]
      norm_num)
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc
    _ ≤ ∫⁻ M, 2 * tv M ∂μ := lintegral_mono_ae htv
    _ = 2 * ∫⁻ M, tv M ∂μ := lintegral_const_mul _ measurable_from_top
    _ ≤ ENNReal.ofReal (2 * d) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      gcongr

/-- The geometric annealed event bound transfers to the actual joint law once
the selected finite kernel has been identified at the sampled base tilings.
The full ℓ¹ convention doubles the bound (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/
theorem interfaceJointLaw_annealedTV_le_of_restrictedComparison {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)) (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) (d : ℝ),
      let law := interfaceJointLaw U β θ₁ θ₂ Θ n
      let P := (law : Measure InterfaceJointLimitConfiguration)
      letI : IsProbabilityMeasure P := law.property
      let T := A.image (fun x => quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex x))
      let K := interfaceKernelLawKt U β margin n A r
      let B := interfaceKernelLawPatch margin A r
      let o := flatTorusProjection n (Θ n).1 (Θ n).2 0
      (∀ M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2,
        interfaceImageMeasure U β hn {M} ≠ 0 →
        K (B.restrict (interfaceJointBaseField M)) =
          (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T).map
            (fun G => interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) G A)) →
      interfaceImageExpectationENN U β hn (fun M =>
        interfaceEventTV
          (interfaceCompleteMeasure U β hn M (interfaceWitnessEnlargement U β M) T)
          (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T)) ≤
        ENNReal.ofReal d →
      0 ≤ d →
      ∫ p, jointLimitTV (jointLimitConditional P A p.2) (K (B.restrict p.2)) ∂P ≤ 2 * d := by
  obtain ⟨β₀, htransfer⟩ := interfaceJointLaw_annealedTV_le_of_kernelRestrictedComparison U
  refine ⟨β₀, fun β hβ θ₁ θ₂ Θ n hn margin A r d => ?_⟩
  let K := interfaceKernelLawKt U β margin n A r
  let : IsMarkovKernel K := by
    constructor
    intro b
    change IsProbabilityMeasure (interfaceKernelLawFiniteMeasure U β margin n A r b)
    unfold interfaceKernelLawFiniteMeasure
    split <;> infer_instance
  exact htransfer β hβ θ₁ θ₂ Θ n hn margin A r d K

end

end TiltedIsing.Impl.Transfer
