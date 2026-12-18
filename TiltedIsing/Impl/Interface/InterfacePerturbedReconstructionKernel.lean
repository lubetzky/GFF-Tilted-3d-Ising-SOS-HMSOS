-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionRegrouping
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionWeights
public import TiltedIsing.Impl.Interface.HistoryWeightedComparison
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryEquiv
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetExpansion
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent

/-! # Normalization of the restricted geometric history law -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- Complete component collections whose final, regrouped patterns lie in the window.
Old-footprint containment follows when the enlargement contains each expanded component
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
abbrev InterfacePerturbedWindowHistories (enlarge : Finset Atom → Finset Face) (W : Finset Face) :=
  {S : InterfaceCompatibleComponentCollection (φ := φ) (hφ := hφ) W //
    ∀ G ∈ interfacePerturbedRegroupedComponents S.1 enlarge, mixedFamilyPattern enlarge G ⊆ W}

/-- Record each complete geometric group whose pattern is visible from the observation set.
The member of the output finset is the group of full isolated history states. -/
def interfacePerturbedWindowObservation
    (enlarge : Finset Atom → Finset Face) (visible : Finset Face → Prop)
    {W : Finset Face} (S : InterfacePerturbedWindowHistories enlarge W) :
    Finset (Finset (Finset Atom)) :=
  (interfacePerturbedRegroupedComponents S.1.1 enlarge).filter
    (fun G => visible (mixedFamilyPattern enlarge G))

/-- Restricted relative weight evaluated on the reassembled physical interface
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedWindowWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (W : Finset Face)
    (S : InterfacePerturbedWindowHistories enlarge W) : ℝ≥0∞ :=
  let H := (interfaceBudgetCompatibleCollectionHistoryEquiv W S.1).1
  ENNReal.ofReal (interfacePerturbedRelativeHistoryWeight U β (interfacePhysicalContactWorld U hn M)
    keep (interfacePhysicalContactFaces U hn M hM H.periodicInterface)
    (interfacePhysicalContactFaces U hn M hM φ) H.excess)

/-- The empty history gives a positive term in the restricted normalizer. -/
theorem interfacePerturbedWindowWeight_normalizer_ne_zero {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (W : Finset Face) :
    (∑' S, interfacePerturbedWindowWeight U β hn M hM keep enlarge W S) ≠ 0 := by
  have hempty {α δ : Type} [DecidableEq α] [DecidableEq δ] (Q : α → Finset δ) :
      mixedComponents Q ∅ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨C, rfl⟩ := (mem_mixedComponents Q ∅ B).mp hB
    obtain ⟨a, ha⟩ := mixedComponent_nonempty Q ∅ C
    exact Finset.notMem_empty a (mixedComponent_subset Q ∅ C ha)
  let S : InterfacePerturbedWindowHistories enlarge W :=
    ⟨⟨∅, by simp, by simp⟩, by
      simp [interfacePerturbedRegroupedComponents, interfacePerturbedExpandedComponents, hempty]⟩
  have hp : 0 < interfacePerturbedWindowWeight U β hn M hM keep enlarge W S := by
    unfold interfacePerturbedWindowWeight interfacePerturbedRelativeHistoryWeight
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact (hp.trans_le (ENNReal.le_tsum S)).ne'

/-- Restricting the final patterns only removes histories from the old-footprint sum
at the same retained label set. This comparison makes no positivity assumption on the
contact activity. -/
theorem interfacePerturbedWindowWeight_sum_le {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (W : Finset Face) :
    (∑' S, interfacePerturbedWindowWeight U β hn M hM keep enlarge W S) ≤
      interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W := by
  let e : InterfacePerturbedWindowHistories enlarge W →
      InterfaceHistoriesIn (φ := φ) (hφ := hφ) W :=
    fun S => interfaceBudgetCompatibleCollectionHistoryEquiv W S.1
  have hinj : Function.Injective e := fun _ _ h =>
    Subtype.ext ((interfaceBudgetCompatibleCollectionHistoryEquiv W).injective h)
  unfold interfaceWeightedHistorySum
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  apply le_of_eq
  apply tsum_congr
  intro S
  unfold interfacePerturbedWindowWeight interfacePerturbedRelativeHistoryWeight
  dsimp only [e]
  congr 2
  ring

/-- The probability law on complete observed group lists, formed once finiteness of the
old-window sum has been established. Geometry chooses the enlargement, retained labels,
and visibility test (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedRestrictedKernelOfFiniteSum {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (W : Finset Face) (visible : Finset Face → Prop)
    (hfinite : interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W ≠ ∞) :
    PMF (Finset (Finset (Finset Atom))) :=
  (PMF.normalize (interfacePerturbedWindowWeight U β hn M hM keep enlarge W)
    (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn M hM keep enlarge W)
    (ne_top_of_le_ne_top hfinite
      (interfacePerturbedWindowWeight_sum_le U β hn M hM keep enlarge W))).map
    (interfacePerturbedWindowObservation enlarge visible)

/-- Finiteness of the restricted law at large inverse temperature, using the interface
positive budget. This also controls the larger old-footprint sum for cutoff comparison. -/
theorem interfacePerturbedKernelSummability {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1} (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
        (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
        (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
        interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W ≠ ∞ := by
  obtain ⟨C, t₀, _, hb⟩ := interfacePositiveBudget_prop
  refine ⟨max 0 (max U.threshold (t₀ + U.normC)), ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ hn M hM keep W hW
  have hβ₀ : 0 ≤ β := (le_max_left _ _).trans hβ
  have hthreshold : U.threshold ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have ht₀ : t₀ + U.normC ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have he : Real.exp (-U.normc * β) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le) hβ₀)
  have ht : t₀ ≤ β - U.normC * Real.exp (-U.normc * β) := by
    linarith only [ht₀, mul_le_mul_of_nonneg_left he U.normC_pos.le]
  have hseries := (hb (β - U.normC * Real.exp (-U.normc * β)) ht n Θ₁ Θ₂ φ hφ).1 W hW
  rw [interfacePositiveBudgetComponentSum_eq_historySum] at hseries
  refine ne_of_lt ((interfaceWeightedHistorySum_le_shifted U β hthreshold hn M hM keep W hW).trans_lt ?_)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hseries.trans_lt ENNReal.ofReal_lt_top)

/-- The complete positive primitive history law over a reference surface.
It uses all contact labels and the whole reference patch, with no height
cutoff or restriction on the homotopy of a history.
Subtracting the reference potential is a constant shift of the exponent. -/
theorem interfacePerturbedPrimitiveLaw_of_positive_budget {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1} (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂),
      let Ω := CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ
      let world := interfacePhysicalContactWorld U hn M
      let weight (X : Ω) := ENNReal.ofReal (interfacePerturbedRelativeHistoryWeight U β world
        (fun _ => True) (interfacePhysicalContactFaces U hn M hM X.periodicInterface)
        (interfacePhysicalContactFaces U hn M hM φ) X.excess)
      let Z := ∑' X, weight X
      Z ≠ 0 ∧ Z ≠ ∞ ∧ ∃ π : PMF Ω, ∀ X, π X = weight X * Z⁻¹ := by
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedKernelSummability U
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ hn M hM Ω world weight Z
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  have hW : (↑W : Set _) = interfaceQuotientFaces n Θ₁ Θ₂ φ.1 :=
    interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ φ
  let e : Ω ≃ InterfaceHistoriesIn (φ := φ) (hφ := hφ) W :=
    { toFun := fun X => ⟨X, fun C => by
        rw [hW]
        exact Set.image_mono (interfaceBaseFootprintComponents_subset
          X.lower X.verticalDefects C)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun X => Subtype.ext rfl }
  have heq : Z = interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM
      (fun _ => True) W := by
    unfold Z interfaceWeightedHistorySum
    rw [← e.symm.tsum_eq weight]
    apply tsum_congr
    intro X
    have hX : e.symm X = X.1 := rfl
    rw [hX]
    simp only [weight, world, interfacePerturbedRelativeHistoryWeight, add_sub_assoc]
  have hZ : Z ≠ ∞ := by rw [heq]; exact hβ₀ β hβ hn M hM _ W hW.le
  have hZ₀ : Z ≠ 0 := by
    intro hzero
    have hle := interfacePerturbedWindowWeight_sum_le (φ := φ) (hφ := hφ)
      U β hn M hM (fun _ => True) (fun _ => ∅) W
    rw [← heq, hzero, nonpos_iff_eq_zero] at hle
    exact interfacePerturbedWindowWeight_normalizer_ne_zero (φ := φ) (hφ := hφ)
      U β hn M hM (fun _ => True) (fun _ => ∅) W hle
  exact ⟨hZ₀, hZ, PMF.normalize weight hZ₀ hZ, fun X => PMF.normalize_apply hZ₀ hZ X⟩

end

end TiltedIsing.Impl.Interface
