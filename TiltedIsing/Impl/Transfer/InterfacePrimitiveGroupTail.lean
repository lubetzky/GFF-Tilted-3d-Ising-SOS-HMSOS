-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementPrimitiveReduction
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionThinGeometry

/-! # Primitive group tails for the complete interface history law

The thin-group sum and the fat-group witness implication are the two
parts of the estimate. Both use the geometry at
the original inverse temperature and the interface budget.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ}

/-- The part of the actual primitive group event contributed by groups
passing the high-cost mass test. -/
def interfacePrimitiveThinEvent (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : Set (InterfaceHistoryOf M) :=
  {X | ∃ G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X,
    interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
      (interfaceWitnessEnlargement U β M) G ∧
    let P := mixedFamilyPattern (interfaceWitnessEnlargement U β M) G
    x ∈ interfaceFaceFootprint P ∧ s ≤ P.card}

/-- The tiling event corresponding to a rooted member of the actual
six-class family, of size at least `s`. -/
def interfacePrimitiveWitnessEvent (U : InterfacePerturbation C₀) (β : ℝ)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  {M | interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂ x s
    (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))}

/-- Remaining inputs for the primitive tail on the actual laws. The thin estimate is conditional on the reference,
and the fat implication is pointwise in the complete history. -/
structure InterfacePrimitiveGroupTailInputs (U : InterfacePerturbation C₀)
    (β A C c : ℝ) (hn : 3 ≤ (n : ℕ))
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : Prop where
  thinMass : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    interfaceCompleteHistoryMeasure U β hn M (interfacePrimitiveThinEvent U β M x s) ≤
      ENNReal.ofReal (2 * Real.exp (-A * β ^ (2 / 5 : ℝ) * s))
  fatWitness : ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
      (G : Finset (Finset (InterfaceAtomOf M))),
    G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X →
    ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
      (interfaceWitnessEnlargement U β M) G →
    let P := mixedFamilyPattern (interfaceWitnessEnlargement U β M) G
    x ∈ interfaceFaceFootprint P → s ≤ P.card → M ∈ interfacePrimitiveWitnessEvent U β x s
  witnessMass : interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s) ≤
    ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β)))

/-- The actual primitive tail from its thin and witness inputs.
The normalization inequalities allow averaging over all physical tilings. -/
theorem interfacePrimitiveGroupProbability_le_of_tailInputs
    (U : InterfacePerturbation C₀) (β A C c : ℝ) (hn : 3 ≤ (n : ℕ))
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (hC : 0 ≤ C)
    (hK : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryMeasure U β hn M Set.univ ≤ 1)
    (h : InterfacePrimitiveGroupTailInputs U β A C c hn x s) :
    interfacePrimitiveGroupProbability U β hn x s ≤
      ENNReal.ofReal (2 * Real.exp (-A * β ^ (2 / 5 : ℝ) * s) +
        C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β))) := by
  let ν := interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn
  let B := interfacePrimitiveWitnessEvent U β x s
  let t := ENNReal.ofReal (2 * Real.exp (-A * β ^ (2 / 5 : ℝ) * s))
  have hlocal (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceCompleteHistoryMeasure U β hn M (interfacePrimitiveGroupEvent U β M x s) ≤
        t + B.indicator (fun _ => (1 : ℝ≥0∞)) M := by
    have hcover : interfacePrimitiveGroupEvent U β M x s ⊆
        interfacePrimitiveThinEvent U β M x s ∪ {X | M ∈ B} := by
      rintro X ⟨G, hG, hx, hs⟩
      by_cases hg : interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) G
      · exact Or.inl ⟨G, hG, hg, hx, hs⟩
      · exact Or.inr (h.fatWitness M X G hG hg hx hs)
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add (h.thinMass M) ?_))
    by_cases hm : M ∈ B
    · rw [Set.indicator_of_mem hm]
      exact (measure_mono (Set.subset_univ _)).trans (hK M)
    · rw [Set.indicator_of_notMem hm]
      simp [hm]
  have : Finite (RootingVolumeTorusTiling n Θ₁ Θ₂) := (gammaCompatible_finite n Θ₁ Θ₂).to_subtype
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  have hsum : ∑ M, ν {M} = ν Set.univ := by
    rw [sum_measure_singleton, Finset.coe_univ]
  have hset : ∑ M, ν {M} * B.indicator (fun _ => (1 : ℝ≥0∞)) M = ν B := by
    let T := Finset.univ.filter (· ∈ B)
    have hT : (T : Set (RootingVolumeTorusTiling n Θ₁ Θ₂)) = B := by
      ext M
      simp [T]
    calc
      _ = ∑ M : RootingVolumeTorusTiling n Θ₁ Θ₂, if M ∈ B then ν {M} else 0 := by
        apply Finset.sum_congr rfl
        intro M _
        by_cases hm : M ∈ B <;> simp [hm]
      _ = ∑ M ∈ T, ν {M} := (Finset.sum_filter ..).symm
      _ = ν B := (sum_measure_singleton (μ := ν)).trans (congrArg ν hT)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  calc
    interfacePrimitiveGroupProbability U β hn x s
        ≤ ∑' M, ν {M} * (t + B.indicator (fun _ => (1 : ℝ≥0∞)) M) :=
      ENNReal.tsum_le_tsum fun M => mul_le_mul' le_rfl (hlocal M)
    _ = ν Set.univ * t + ν B := by
      rw [tsum_fintype]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, hset]
    _ ≤ _ := add_le_add
      ((mul_le_mul' (interfaceImageMeasure_univ_le_one U β hn) (le_refl t)).trans_eq (one_mul _))
      h.witnessMass

/-- The source witness event is unchanged by raising the size test to the
interface budget, since every member of the actual family already meets it. -/
theorem interfacePrimitiveWitnessEvent_max_budget (U : InterfacePerturbation C₀) (β : ℝ)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    interfacePrimitiveWitnessEvent U β x (max s ⌈interfaceHistoryBudget β⌉₊) =
      interfacePrimitiveWitnessEvent U β x s := by
  ext M
  change (∃ W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂,
    (∃ e ∈ W, x ∈ e) ∧ max s ⌈interfaceHistoryBudget β⌉₊ ≤ W.card ∧
      (W : Set _) ⊆ sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M)) ↔
    (∃ W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂,
    (∃ e ∈ W, x ∈ e) ∧ s ≤ W.card ∧
      (W : Set _) ⊆ sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))
  constructor
  · rintro ⟨W, hW, hx, hs, hsub⟩
    exact ⟨W, hW, hx, (le_max_left _ _).trans hs, hsub⟩
  · rintro ⟨W, hW, hx, hs, hsub⟩
    have hB := (interfaceSixClassFamily_properties hW).1
    exact ⟨W, hW, hx, max_le hs (Nat.ceil_le.mpr hB), hsub⟩

/-- Specialize the existing RG witness-tail premise to the actual six-class
family and recover the interface-budget exponent. -/
theorem interfacePrimitiveWitnessMass_of_interactingWitnessTail
    (U : InterfacePerturbation C₀) (β C c : ℝ) (hc : 0 ≤ c)
    (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (h : interfaceInteractingWitnessProbability U (interfaceSixClassFamily U) β hn x
        (max s ⌈interfaceHistoryBudget β⌉₊) ≤
      C * Real.exp (-c * max ((max s ⌈interfaceHistoryBudget β⌉₊ : ℕ) : ℝ) (historyBudget β)))
    (hC : 0 ≤ C) :
    interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s) ≤
      ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β))) := by
  let m := max s ⌈interfaceHistoryBudget β⌉₊
  have hm : max (s : ℝ) (interfaceHistoryBudget β) ≤ (m : ℝ) := by
    refine max_le ?_ ?_
    · exact_mod_cast (le_max_left s ⌈interfaceHistoryBudget β⌉₊)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right s ⌈interfaceHistoryBudget β⌉₊))
  have hfinite : interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x m) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans (interfaceImageMeasure_univ_le_one U β hn))
  change (interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x m)).toReal ≤ _ at h
  rw [← interfacePrimitiveWitnessEvent_max_budget U β x s, ← ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (hm.trans (le_max_left _ _)) (neg_nonpos.mpr hc)

end TiltedIsing.Impl.Transfer
end
