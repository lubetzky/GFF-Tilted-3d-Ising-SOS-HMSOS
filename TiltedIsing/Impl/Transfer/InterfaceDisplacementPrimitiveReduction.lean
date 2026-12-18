-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementPeriodicGeometry

/-! # Reduction to the actual primitive-group tail

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The group event is on the complete
history itself and includes winding groups. Horizontal conditioning
costs the exact probability factor from the Palm identity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {n Θ₁ Θ₂ : ℕ+}

/-- The primitive group event in the actual complete history. -/
def interfacePrimitiveGroupEvent {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : Set (InterfaceHistoryOf M) :=
  {X | ∃ G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X,
    let P := EnlargedGas.mixedFamilyPattern (interfaceWitnessEnlargement U β M) G
    x ∈ interfaceFaceFootprint P ∧ s ≤ P.card}

/-- The probability of the group event under the positive joint law of
the matching and its actual conditional complete history. -/
noncomputable def interfacePrimitiveGroupProbability {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : ℝ≥0∞ :=
  ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn {M} *
      interfaceCompleteHistoryMeasure U β hn M (interfacePrimitiveGroupEvent U β M x s)

/-- The actual primitive-group tail, with the interface
budget. The slope range precedes the constants and the finite-size
threshold may depend on the temperature. -/
def InterfaceActualPrimitiveGroupTailStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ), ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
          1 ≤ s → interfacePrimitiveGroupProbability U β hn x s ≤
            ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c s)

/-- A finite-volume Palm displacement tail is bounded by the corresponding
primitive-group probability at the diagonal origin (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceDisplacement_finite_le_primitiveGroup {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) (hn : 3 ≤ (n : ℕ))
        (r : ℕ), 1 ≤ r → 2 * r ≤ (n : ℕ) →
        interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n
          (interfacePhysicalDisplacementEvent r) ≤
          (ENNReal.ofReal (((n : ℕ) : ℝ) ^ 2 /
            ((n : ℕ) * ((n : ℕ) + ((Θ n).1 : ℕ) + ((Θ n).2 : ℕ)) : ℕ)))⁻¹ *
            interfacePrimitiveGroupProbability U β hn
              (quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex 0)) ((r + 3) / 4) := by
  obtain ⟨β₀, hβ₀, hPalm⟩ := interface_palm_conditional_actual U
  refine ⟨β₀, hβ₀, fun β hβ θ₁ θ₂ Θ n hn r hr hrn => ?_⟩
  let ρ := interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) interfacePalmHistory U β hn
  let F := interfaceJointHorizontalFace
  let B := interfacePhysicalDisplacementEvent r
  let x := quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex 0)
  have hF : MeasurableSet F := measurableSet_interfaceJointHorizontalFace
  have hB : MeasurableSet B :=
    measurable_interfacePhysicalDisplacementMagnitude 0 (measurableSet_Ici (a := r))
  have hFB : MeasurableSet (F ×ˢ B) := hF.prod hB
  obtain ⟨hFace, hPalmAt⟩ := hPalm β hβ θ₁ θ₂ Θ n hn
  change ρ (F ×ˢ Set.univ) = _ at hFace
  have hLe : ρ (F ×ˢ B) ≤ interfacePrimitiveGroupProbability U β hn x ((r + 3) / 4) := by
    unfold ρ interfaceCouplingOf interfacePrimitiveGroupProbability
    rw [Measure.sum_apply _ hFB]
    apply ENNReal.tsum_le_tsum
    intro M
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply
      (measurable_interfacePairReadWith interfacePalmHistory U β M) hFB]
    apply mul_le_mul_right
    apply measure_mono
    intro X hX
    obtain ⟨G, hG, hx, hGsize⟩ :=
      interfacePalmDisplacement_requires_large_group U β M X hX.1 r hr hrn hX.2
    exact ⟨G, hG, hx, by omega⟩
  have he := hPalmAt B hB
  change ProbabilityTheory.cond ρ (F ×ˢ Set.univ) (Set.univ ×ˢ B) = _ at he
  rw [ProbabilityTheory.cond_apply (hF.prod MeasurableSet.univ)] at he
  have hInter : (F ×ˢ (Set.univ : Set InterfacePhysicalHistory)) ∩ (Set.univ ×ˢ B) = F ×ˢ B := by
    ext p
    simp
  rw [hInter, hFace] at he
  change interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n B ≤ _
  rw [← he]
  gcongr

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The conditional probability
comparison `interfaceDisplacement_finite_le_primitiveGroup` bounds
the physical tail by the actual primitive group probability at
threshold `ceil(r / 4)`, times the exact reciprocal `N₀/n²`.
It uses all complete histories and all groups in the quotient.
-/

end TiltedIsing.Impl.Transfer
end
