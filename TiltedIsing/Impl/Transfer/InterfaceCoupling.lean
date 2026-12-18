-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderProbability
public import TiltedIsing.Impl.Transfer.InterfacePhysicalHistoryCarrier

/-! # The coupling of the encoded configuration with the physical history

Proposition 6.19 [`prop:physical-interface-law`] (the rooted interface law at finite and infinite height, jointly with the sorting history) and
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The finite-volume diagonal history law of `Transfer/InterfaceJointEncoder.lean` is
the law of the encoded configuration `interfaceJointEncode U β M X` for a tiling `M ∼ ν` and a
complete history `X ∼ K_M`.  The same pair `(M, X)` carries the physical history `(I, S, H, phi)`
(`interfaceHistoryRead`): the interface `X.interface`, its two sorting images, and the monotone
reference `phi_M`.  `interfaceCoupling` is the joint law of the encoded configuration and the
physical history; its first marginal is `interfaceJointMeasure`.  Every mass of the coupling is the
normalized weight `exp(-β(A(φ_M)-N₀)+U(φ_M)) · exp(-βE(X)+U(I_X)-U(φ_M))` of the pair
(`interfaceCoupling_apply`), which is the weight of the diagonal history of the source
(`eq:interface-image-weight` times the complete history law).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The physical history `(I, S, H, φ)` of a complete history over the reference of `M`. -/
def interfaceHistoryRead {M : RootingVolumeTorusTiling n Θ₁ Θ₂} (X : InterfaceHistoryOf M) :
    InterfacePhysicalHistory :=
  ⟨X.interface, X.lower.finalSurface, X.lower.intermediate, (interfaceReferenceSurface M).1⟩

/-- The pair (encoded configuration, history reading `r`) of a tiling and a complete history. -/
def interfacePairReadWith {C₀ : ℕ} (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) → InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) :
    InterfaceJointLimitConfiguration × InterfacePhysicalHistory :=
  (interfaceJointEncode U β M X, r ⟨M, X⟩)

/-- The coupling of the encoded configuration with a reading `r` of the physical history. -/
def interfaceCouplingOf {C₀ : ℕ} (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) → InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) :
    Measure (InterfaceJointLimitConfiguration × InterfacePhysicalHistory) :=
  Measure.sum fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
    interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn {M} •
      (interfaceCompleteHistoryMeasure U β hn M).map (interfacePairReadWith r U β M)

theorem measurable_interfacePairReadWith {C₀ : ℕ} (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) → InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : Measurable (interfacePairReadWith r U β M) :=
  measurable_from_top

/-- The pair (encoded configuration, unrooted physical history `(I,S,H,φ_M)`). -/
abbrev interfacePairRead {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) :
    InterfaceJointLimitConfiguration × InterfacePhysicalHistory :=
  interfacePairReadWith (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) =>
    interfaceHistoryRead p.2) U β M X

/-- The coupling of the encoded configuration with the unrooted physical history. -/
abbrev interfaceCoupling {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ)) :
    Measure (InterfaceJointLimitConfiguration × InterfacePhysicalHistory) :=
  interfaceCouplingOf (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) =>
    interfaceHistoryRead p.2) U β hn

/-- The first marginal of the coupling is the diagonal history law on the joint carrier. -/
theorem interfaceCouplingOf_map_fst {C₀ : ℕ} (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) → InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) :
    (interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) r U β hn).map Prod.fst =
      interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn := by
  unfold interfaceCouplingOf interfaceJointMeasure
  rw [Measure.map_sum measurable_fst.aemeasurable]
  refine congrArg Measure.sum (funext fun M => ?_)
  rw [Measure.map_smul, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (measurable_interfacePairReadWith r U β M).aemeasurable]
  all_goals first | rfl | exact measurable_fst.aemeasurable

/-- The weight of a pair `(M, X)`: the reference weight of `M` times the complete history weight of
`X` (`eq:interface-image-weight` and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePairWeight {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) : ℝ≥0∞ :=
  interfaceReferenceWeight U β hn M *
    interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X

/-- The total mass of the image weights. -/
def interfaceImageTotal {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (hn : 3 ≤ (n : ℕ)) : ℝ≥0∞ :=
  ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn M

theorem interfaceImageMeasure_singleton {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn {M} =
      (interfaceImageTotal U β n Θ₁ Θ₂ hn)⁻¹ * interfaceImageMass U β hn M := by
  unfold interfaceImageMeasure interfaceImageTotal
  rw [Measure.smul_apply, Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  simp only [smul_eq_mul]
  congr 1
  rw [tsum_eq_single M]
  · simp
  · intro M' hM'
    simp [Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top), hM'.symm]

theorem interfaceCompleteHistoryMeasure_apply {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (S : Set (InterfaceHistoryOf M)) :
    interfaceCompleteHistoryMeasure U β hn M S =
      (interfaceCompleteHistoryNormalizer U β hn M)⁻¹ *
        ∑' X : InterfaceHistoryOf M,
          S.indicator (fun X => interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2
            (fun _ => True) X) X := by
  unfold interfaceCompleteHistoryMeasure interfaceCompleteHistoryNormalizer
  rw [Measure.smul_apply, Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  simp only [smul_eq_mul]
  congr 1
  refine tsum_congr fun X => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top)]
  by_cases h : X ∈ S <;> simp [h, Set.indicator]

/-- **Every mass of the coupling is a normalized pair weight** (valid whenever the normalizers of
the complete history laws are finite and nonzero, i.e. for `β ≥ β₀`). -/
theorem interfaceCouplingOf_apply {C₀ : ℕ} (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) → InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧ interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (B : Set (InterfaceJointLimitConfiguration × InterfacePhysicalHistory))
    (hB : MeasurableSet B) :
    interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) r U β hn B =
      (interfaceImageTotal U β n Θ₁ Θ₂ hn)⁻¹ *
        ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, ∑' X : InterfaceHistoryOf M,
          if interfacePairReadWith r U β M X ∈ B then interfacePairWeight U β hn M X else 0 := by
  unfold interfaceCouplingOf
  rw [Measure.sum_apply _ hB, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun M => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_interfacePairReadWith r U β M) hB,
    interfaceCompleteHistoryMeasure_apply, interfaceImageMeasure_singleton]
  simp only [smul_eq_mul]
  have hmass : interfaceImageMass U β hn M =
      interfaceReferenceWeight U β hn M * interfaceCompleteHistoryNormalizer U β hn M :=
    interfaceImageWeight_eq_reference_mul_normalizer U β hn M
  have hZ0 := (hZ M).1
  have hZ1 := (hZ M).2
  have hcancel : interfaceCompleteHistoryNormalizer U β hn M *
      (interfaceCompleteHistoryNormalizer U β hn M)⁻¹ = 1 := ENNReal.mul_inv_cancel hZ0 hZ1
  have hsum : ∑' X : InterfaceHistoryOf M,
      (if interfacePairReadWith r U β M X ∈ B then interfacePairWeight U β hn M X else 0) =
      interfaceReferenceWeight U β hn M * ∑' X : InterfaceHistoryOf M,
        (interfacePairReadWith r U β M ⁻¹' B).indicator
          (fun X => interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X) X := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun X => ?_
    by_cases h : interfacePairReadWith r U β M X ∈ B <;>
      simp [h, Set.indicator, interfacePairWeight]
  rw [hsum, hmass]
  generalize (interfaceImageTotal U β n Θ₁ Θ₂ hn)⁻¹ = a
  generalize interfaceCompleteHistoryNormalizer U β hn M = Z at hcancel ⊢
  generalize interfaceReferenceWeight U β hn M = w
  generalize (∑' X : InterfaceHistoryOf M,
        (interfacePairReadWith r U β M ⁻¹' B).indicator
          (fun X => interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X) X) = s
  calc a * (w * Z) * (Z⁻¹ * s) = a * w * (Z * Z⁻¹) * s := by ring
    _ = a * (w * s) := by rw [hcancel]; ring

end

end TiltedIsing.Impl.Transfer

end
