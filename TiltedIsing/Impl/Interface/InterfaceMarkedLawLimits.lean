-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedHistoryBijection
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetTheorems
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetExpansion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Exhaustion limits of the marked laws

See the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`] (removal of the truncations
by exhausting the finite label lists and the finite lists of allowed geometric groups).

The complete history law and the restricted window law are the limits, as the label list and the
list of allowed groups exhaust their carriers, of the finite normalized laws on pairs
(compatible group list, mark list).  This file proves the limits in the form needed for the
switching bound: a bounded observation of the group list has finite-cutoff normalized means
converging to the infinite-history means, under the summable majorant provided by the positive
budget.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff ENNReal
noncomputable section

section Abstract

/-- Normalized sums with a common summable majorant converge: if nonnegative weights `a j`
converge pointwise to `alim`, are dominated by a summable `m`, and `alim` has positive total mass,
then the normalized mass of every event of an observation converges. -/
theorem interfaceNormalizedEventSum_tendsto {ι H O : Type*} {l : Filter ι}
    (a : ι → H → ℝ) (alim m : H → ℝ) (hm : Summable m)
    (ha0 : ∀ j X, 0 ≤ a j X) (ham : ∀ j X, a j X ≤ m X)
    (hpos : 0 < ∑' X, alim X)
    (hpt : ∀ X, Tendsto (fun j => a j X) l (𝓝 (alim X))) (obs : H → O) (E : O → Prop) :
    Tendsto (fun j => (∑' X, if E (obs X) then a j X else 0) / ∑' X, a j X) l
      (𝓝 ((∑' X, if E (obs X) then alim X else 0) / ∑' X, alim X)) := by
  have hnum : Tendsto (fun j => ∑' X, if E (obs X) then a j X else 0) l
      (𝓝 (∑' X, if E (obs X) then alim X else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hm ?_ (Eventually.of_forall fun j X => ?_)
    · intro X
      by_cases h : E (obs X)
      · simpa [h] using hpt X
      · simp only [h, ite_false]
        exact tendsto_const_nhds
    · by_cases h : E (obs X)
      · simpa [h, Real.norm_of_nonneg (ha0 j X)] using ham j X
      · simp only [h, ite_false, norm_zero]
        exact (ha0 j X).trans (ham j X)
  have hden : Tendsto (fun j => ∑' X, a j X) l (𝓝 (∑' X, alim X)) :=
    tendsto_tsum_of_dominated_convergence hm hpt (Eventually.of_forall fun j X => by
      simpa only [Real.norm_of_nonneg (ha0 j X)] using ham j X)
  exact hnum.div hden hpos.ne'

end Abstract

section Weights

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- Finite label lists exhaust the restricted contact energy (copy of the private statement of
`InterfacePerturbedReconstructionExhaustion`). -/
theorem interfaceRestrictedContactEnergy_finset_tendsto (β : ℝ) (hβ : U.threshold ≤ β)
    (w : Option U.family.Sector) (keep : U.family.Label w → Prop)
    (I : Finset (U.family.Plaquette w)) :
    Tendsto (fun J : Finset (U.family.Label w) =>
      restrictedContactEnergy U.family β w (fun x => keep x ∧ x ∈ J) I)
      atTop (𝓝 (restrictedContactEnergy U.family β w keep I)) := by
  classical
  have hs := (interfaceContactVariation U.family U.normC U.normc U.threshold U.normC_pos
    U.normc_pos U.threshold_pos U.contactNorm β hβ w keep (fun _ => True) I I).2.2.2.2.2.1
  have heq (J : Finset (U.family.Label w)) :
      restrictedContactEnergy U.family β w (fun x => keep x ∧ x ∈ J) I =
        ∑ x ∈ J, restrictedContactTerm U.family β w keep I x := by
    unfold restrictedContactEnergy
    rw [tsum_eq_sum (s := J)]
    · apply Finset.sum_congr rfl
      intro x hx
      simp [restrictedContactTerm, hx]
    · intro x hx
      simp [restrictedContactTerm, hx]
  simp_rw [heq]
  exact hs.hasSum

/-- The real relative weight of a complete history, `exp(-β E(X) + U(I_X) - U(φ))`, with the labels
restricted by `keep`. -/
def interfaceHistoryRealWeight (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ :=
  interfacePerturbedRelativeHistoryWeight U β (interfacePhysicalContactWorld U hn M) keep
    (interfacePhysicalContactFaces U hn M hM X.periodicInterface)
    (interfacePhysicalContactFaces U hn M hM φ) X.excess

theorem interfaceHistoryRealWeight_pos (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    0 < interfaceHistoryRealWeight U hn M hM β keep X :=
  Real.exp_pos _

theorem interfacePerturbedCompleteHistoryWeight_toReal (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (interfacePerturbedCompleteHistoryWeight U β hn M hM keep X).toReal =
      interfaceHistoryRealWeight U hn M hM β keep X := by
  unfold interfacePerturbedCompleteHistoryWeight interfaceHistoryRealWeight
  exact ENNReal.toReal_ofReal (Real.exp_nonneg _)

/-- The summable majorant `exp(2ε|P|) exp(-(β-ε)E(X))` dominates every restricted weight
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceHistoryRealWeight_le (β : ℝ) (hβ : U.threshold ≤ β)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceHistoryRealWeight U hn M hM β keep X ≤
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
          (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card) *
        Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * X.excess) := by
  have hv := interfacePerturbedRestrictedHistory_variation U β hβ hn M hM keep X
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
    (by rw [interfacePositiveBudgetReferencePatch_coe])
    (interfacePositiveBudget_historyFootprintsInReference X)
  unfold interfaceHistoryRealWeight interfacePerturbedRelativeHistoryWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [(abs_le.mp hv).2]

/-- Pointwise convergence of the finite-list weights. -/
theorem interfaceHistoryRealWeight_tendsto (β : ℝ) (hβ : U.threshold ≤ β)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Tendsto (fun J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M)) =>
      interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X) atTop
      (𝓝 (interfaceHistoryRealWeight U hn M hM β keep X)) := by
  have hI := interfaceRestrictedContactEnergy_finset_tendsto U β hβ
    (interfacePhysicalContactWorld U hn M) keep
    (interfacePhysicalContactFaces U hn M hM X.periodicInterface)
  have hR := interfaceRestrictedContactEnergy_finset_tendsto U β hβ
    (interfacePhysicalContactWorld U hn M) keep (interfacePhysicalContactFaces U hn M hM φ)
  have harg := (tendsto_const_nhds (x := -β * X.excess)).add (hI.sub hR)
  exact (Real.continuous_exp.tendsto _).comp harg

end Weights

section Budget

variable {C₀ : ℕ}

/-- Finiteness of the unweighted history sum at the shifted temperature over the full reference
patch, for large `β`, from the positive budget (Proposition 3.28 [`prop:interface-perturbed-history-budget`]). -/
theorem interfaceUnweightedShiftedSum_ne_top (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
      {hφ : IsMonotoneSurface φ.1},
      interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
        (β - U.normC * Real.exp (-U.normc * β))
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞ := by
  obtain ⟨C, t₀, _, hb⟩ := interfacePositiveBudget_prop
  refine ⟨max 0 (max U.threshold (t₀ + U.normC)), ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ
  have hβ₀ : 0 ≤ β := (le_max_left _ _).trans hβ
  have ht₀ : t₀ + U.normC ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have he : Real.exp (-U.normc * β) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le) hβ₀)
  have ht : t₀ ≤ β - U.normC * Real.exp (-U.normc * β) := by
    linarith only [ht₀, mul_le_mul_of_nonneg_left he U.normC_pos.le]
  have hseries := (hb (β - U.normC * Real.exp (-U.normc * β)) ht n Θ₁ Θ₂ φ hφ).1
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
    (by rw [interfacePositiveBudgetReferencePatch_coe])
  rw [interfacePositiveBudgetComponentSum_eq_historySum] at hseries
  exact ne_of_lt (hseries.trans_lt ENNReal.ofReal_lt_top)

end Budget

section Majorant

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ}

/-- The majorant of the restricted weights is summable over all complete histories when the
shifted unweighted history sum is finite. -/
theorem interfaceHistoryMajorant_summable (U : InterfacePerturbation C₀) (β : ℝ)
    (hbudget : interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞) :
    Summable (fun X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ =>
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
          (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card) *
        Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * X.excess)) := by
  have hs := ENNReal.summable_toReal hbudget
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hs
  let e : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ ≃
      InterfaceHistoriesIn (φ := φ) (hφ := hφ) (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) :=
    (Equiv.subtypeUnivEquiv (fun X => interfacePositiveBudget_historyFootprintsInReference X)).symm
  have hs' : Summable (fun X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ =>
      Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * X.excess)) :=
    (e.summable_iff (f := fun Y : InterfaceHistoriesIn (φ := φ) (hφ := hφ)
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) =>
        Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * Y.1.excess))).mpr hs
  exact hs'.mul_left _

end Majorant

section Exhaustion

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Grp" => Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))
local notation "Lab" => U.family.Label (interfacePhysicalContactWorld U hn M)

/-- A group is genuine when it is a regrouped group of some complete history. -/
def interfaceGenuineGroup
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (g : Grp) : Prop :=
  ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ, g ∈ interfaceHistoryGroups enlarge X

/-- The pair-switch exceptional mass of the finite cutoff `(groups, restricted; marks, retained)`:
the normalized mass of the exceptional pairs of the full and the restricted marked states
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), the right-hand side of `interfacePerturbedMarkedEventDifference_le`. -/
def interfaceMarkedExceptionalMass (β : ℝ)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (groups restricted : Finset Grp) (marks retained : Finset Lab) : ℝ :=
  haveI := interfacePerturbedMarkedState_finite U.family
    (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    groups marks
  haveI := interfacePerturbedMarkedState_finite U.family
    (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    restricted retained
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    groups marks) := Fintype.ofFinite _
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    restricted retained) := Fintype.ofFinite _
  let wt := interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
    (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
    (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ))
  let Z₁ := ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    groups marks, wt s.1
  let Z₂ := ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    restricted retained, wt s.1
  ∑ ω : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        groups marks ×
      InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        restricted retained,
    if interfacePerturbedSwitchExceptional U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        (interfaceGroupContactChange' U hn M hM) ω.1.1.1 ω.2.1.1 ω.1.1.2 ω.2.1.2
        (fun g : Grp => visible (mixedFamilyPattern enlarge g)) restricted retained
    then wt ω.1.1 / Z₁ * (wt ω.2.1 / Z₂) else 0

/-- **Observation identification and finite normalized law.** For a finite list `L` of genuine
groups and a finite label list `J`, the normalized finite marked law of the observed group list
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) is the ratio of two sums over complete histories whose groups lie in `L`
(the positive prefactor of `interfaceHistorySum_finite_eq_marked_sum` cancels).  The observation of
a history is the observed part of its group list by definition
(`interfacePerturbedCompleteObservation`). -/
theorem interfaceMarkedRatio_eq (β : ℝ) (keep : Lab → Prop) (J : Finset Lab)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (L : Finset Grp) (hgen : ∀ g ∈ L, interfaceGenuineGroup enlarge g)
    (E : Finset Grp → Prop)
    [Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
      (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
      L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J))] :
    (∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
      if E (s.1.1.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g)))
      then interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
          (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
          (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) s.1 /
        (∑ s' : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
            (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g)
              (mixedFamilyPattern enlarge g'))
            L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
          interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
            (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
            (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) s'.1)
      else 0) =
    (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        if E (interfacePerturbedCompleteObservation enlarge visible X) then
          (if interfaceHistoryGroups enlarge X ⊆ L then
            interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X else 0)
        else 0) /
      ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ L then
          interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X else 0) := by
  classical
  let wt := interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
    (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
    (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ))
  let c := interfaceFiniteListPrefactor (φ := φ) U hn M hM β keep J
  have hc : 0 < c := interfaceFiniteListPrefactor_pos U hn M hM β keep J
  have hweight : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      (interfacePerturbedCompleteHistoryWeight U β hn M hM
        (interfaceFiniteKeep U.family (interfacePhysicalContactWorld U hn M) keep J) X).toReal =
        interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X :=
    fun X => interfacePerturbedCompleteHistoryWeight_toReal U hn M hM β _ X
  have hden := interfaceHistorySum_finite_eq_markedSum U hn M hM β keep J enlarge hcover L hgen
    (fun _ => 1)
  have hnum := interfaceHistorySum_finite_eq_markedSum U hn M hM β keep J enlarge hcover L hgen
    (fun L' => if E (L'.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g)))
      then 1 else 0)
  simp only [hweight, mul_one] at hden
  simp only [hweight] at hnum
  have hnum' : (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        if E (interfacePerturbedCompleteObservation enlarge visible X) then
          (if interfaceHistoryGroups enlarge X ⊆ L then
            interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X else 0)
        else 0) =
      c * ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
        if E (s.1.1.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g)))
        then wt s.1 else 0 := by
    calc _ = ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          (if interfaceHistoryGroups enlarge X ⊆ L then
            interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X *
              (if E ((interfaceHistoryGroups enlarge X).filter
                (fun g : Grp => visible (mixedFamilyPattern enlarge g))) then 1 else 0)
            else 0) := by
          refine tsum_congr fun X => ?_
          have hobs : interfacePerturbedCompleteObservation enlarge visible X =
              (interfaceHistoryGroups enlarge X).filter
                (fun g : Grp => visible (mixedFamilyPattern enlarge g)) := rfl
          rw [hobs]
          by_cases h1 : interfaceHistoryGroups enlarge X ⊆ L <;>
            by_cases h2 : E ((interfaceHistoryGroups enlarge X).filter
              (fun g : Grp => visible (mixedFamilyPattern enlarge g))) <;> simp [h1, h2]
      _ = _ := hnum
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> simp [wt]
  have hZ : (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ L then
          interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X else 0)) =
      c * ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
        wt s.1 := by
    refine hden.trans ?_
    congr 1
  rw [hnum', hZ, mul_div_mul_left _ _ hc.ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [wt]

/-- The groups of the empty history: none, so every window predicate holds vacuously and the
restricted law has positive total mass. -/
theorem interfaceHistory_exists_inWindow
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) :
    ∃ X₀ : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ, ∀ g ∈ interfaceHistoryGroups enlarge X₀,
      inWin g := by
  classical
  let P := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  let S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ P := ⟨∅, by simp, by simp⟩
  refine ⟨interfaceBudgetComposeHistory P S, ?_⟩
  have h := congrArg Subtype.val (interfaceBudgetDecomposeCompose_collection P S)
  have h' : (interfaceBudgetDecomposeCollection P (interfaceBudgetComposeHistory P S)
      (interfacePositiveBudget_historyFootprintsInReference _)).1 = ∅ := h
  intro g hg
  unfold interfaceHistoryGroups at hg
  rw [h'] at hg
  exfalso
  have hempty : ∀ {α δ : Type} [DecidableEq α] [DecidableEq δ] (Q : α → Finset δ),
      mixedComponents Q ∅ = ∅ := by
    intro α δ _ _ Q
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨C, rfl⟩ := (mem_mixedComponents Q ∅ B).mp hB
    obtain ⟨a, ha⟩ := mixedComponent_nonempty Q ∅ C
    exact Finset.notMem_empty a (mixedComponent_subset Q ∅ C ha)
  simp [interfacePerturbedRegroupedComponents, interfacePerturbedExpandedComponents,
    hempty] at hg

/-- The cutoffs `(j.1, j.2)` exhaust: a finite set of genuine groups eventually lies in the group
cutoff. -/
theorem interfaceCutoff_eventually_groups
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    ∀ᶠ j in (atTop : Filter (Finset Grp × Finset Lab)),
      interfaceHistoryGroups enlarge X ⊆ j.1.filter (interfaceGenuineGroup enlarge) := by
  refine Filter.eventually_atTop.2 ⟨(interfaceHistoryGroups enlarge X, ∅), fun j hj => ?_⟩
  intro g hg
  exact Finset.mem_filter.2 ⟨hj.1 hg, ⟨X, hg⟩⟩

/-- The weight of a history at the cutoff `j` of the window `inWin` with the labels `keep`:
the real relative weight if every group of the history is a genuine group of the cutoff list
lying in the window, and `0` otherwise. -/
def interfaceCutoffWeight (β : ℝ)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop) (j : Finset Grp × Finset Lab)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ :=
  if interfaceHistoryGroups enlarge X ⊆
      (j.1.filter (interfaceGenuineGroup enlarge)).filter inWin then
    interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ j.2) X else 0

/-- The weight of a history in the infinite window law. -/
def interfaceWindowWeight (β : ℝ)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ :=
  if (∀ g ∈ interfaceHistoryGroups enlarge X, inWin g) then
    interfaceHistoryRealWeight U hn M hM β keep X else 0

theorem interfaceCutoffWeight_nonneg (β : ℝ)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop) (j : Finset Grp × Finset Lab)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    0 ≤ interfaceCutoffWeight U hn M hM β enlarge inWin keep j X := by
  unfold interfaceCutoffWeight
  split_ifs
  · exact (interfaceHistoryRealWeight_pos U hn M hM β _ X).le
  · exact le_rfl

theorem interfaceWindowWeight_nonneg (β : ℝ)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop) (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    0 ≤ interfaceWindowWeight U hn M hM β enlarge inWin keep X := by
  unfold interfaceWindowWeight
  split_ifs
  · exact (interfaceHistoryRealWeight_pos U hn M hM β _ X).le
  · exact le_rfl

theorem interfaceCutoffWeight_le (β : ℝ) (hβ : U.threshold ≤ β)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop) (j : Finset Grp × Finset Lab)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceCutoffWeight U hn M hM β enlarge inWin keep j X ≤
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
          (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card) *
        Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * X.excess) := by
  unfold interfaceCutoffWeight
  split_ifs
  · exact interfaceHistoryRealWeight_le U hn M hM β hβ _ X
  · positivity

theorem interfaceWindowWeight_le (β : ℝ) (hβ : U.threshold ≤ β)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop) (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceWindowWeight U hn M hM β enlarge inWin keep X ≤
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
          (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).card) *
        Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) * X.excess) := by
  unfold interfaceWindowWeight
  split_ifs
  · exact interfaceHistoryRealWeight_le U hn M hM β hβ _ X
  · positivity

/-- Pointwise convergence of the cutoff weights to the window weight. -/
theorem interfaceCutoffWeight_tendsto (β : ℝ) (hβ : U.threshold ≤ β)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop) (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Tendsto (fun j : Finset Grp × Finset Lab =>
      interfaceCutoffWeight U hn M hM β enlarge inWin keep j X) atTop
      (𝓝 (interfaceWindowWeight U hn M hM β enlarge inWin keep X)) := by
  by_cases hX : ∀ g ∈ interfaceHistoryGroups enlarge X, inWin g
  · have hev := interfaceCutoff_eventually_groups U hn M enlarge X
    have hsnd : Tendsto (fun j : Finset Grp × Finset Lab => j.2) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun J => ⟨(∅, J), fun j hj => hj.2⟩
    have hT := (interfaceHistoryRealWeight_tendsto U hn M hM β hβ keep X).comp hsnd
    have hlim : interfaceWindowWeight U hn M hM β enlarge inWin keep X =
        interfaceHistoryRealWeight U hn M hM β keep X := by
      unfold interfaceWindowWeight
      rw [if_pos hX]
    rw [hlim]
    refine hT.congr' ?_
    filter_upwards [hev] with j hj
    have hsub : interfaceHistoryGroups enlarge X ⊆
        (j.1.filter (interfaceGenuineGroup enlarge)).filter inWin := by
      intro g hg
      exact Finset.mem_filter.2 ⟨hj hg, hX g hg⟩
    unfold interfaceCutoffWeight
    rw [if_pos hsub]
    rfl
  · have hnsub : ∀ j : Finset Grp × Finset Lab, ¬ interfaceHistoryGroups enlarge X ⊆
        (j.1.filter (interfaceGenuineGroup enlarge)).filter inWin := by
      intro j hsub
      exact hX fun g hg => (Finset.mem_filter.1 (hsub hg)).2
    have hlim : interfaceWindowWeight U hn M hM β enlarge inWin keep X = 0 := by
      unfold interfaceWindowWeight
      rw [if_neg hX]
    rw [hlim]
    have : ∀ j : Finset Grp × Finset Lab,
        interfaceCutoffWeight U hn M hM β enlarge inWin keep j X = 0 := fun j => by
      unfold interfaceCutoffWeight
      rw [if_neg (hnsub j)]
    simp only [this]
    exact tendsto_const_nhds

/-- **Exhaustion limit.** Along the cutoffs (finite group list, finite label list), the normalized
finite-cutoff mass of an event of the observation converges to its mass under the infinite history
law of the window `inWin` with the labels `keep` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the limit weights are
dominated by the summable majorant of the positive budget). -/
theorem interfaceMarkedLaw_ratio_tendsto (β : ℝ) (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (inWin : Grp → Prop) (keep : Lab → Prop) (E : Finset Grp → Prop) :
    Tendsto (fun j : Finset Grp × Finset Lab =>
      (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          if E (interfacePerturbedCompleteObservation enlarge visible X) then
            interfaceCutoffWeight U hn M hM β enlarge inWin keep j X else 0) /
        ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceCutoffWeight U hn M hM β enlarge inWin keep j X)
      atTop
      (𝓝 ((∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
            if E (interfacePerturbedCompleteObservation enlarge visible X) then
              interfaceWindowWeight U hn M hM β enlarge inWin keep X else 0) /
          ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
            interfaceWindowWeight U hn M hM β enlarge inWin keep X)) := by
  have hm := interfaceHistoryMajorant_summable U β hbudget
  refine interfaceNormalizedEventSum_tendsto
    (interfaceCutoffWeight U hn M hM β enlarge inWin keep)
    (interfaceWindowWeight U hn M hM β enlarge inWin keep) _ hm
    (interfaceCutoffWeight_nonneg U hn M hM β enlarge inWin keep)
    (interfaceCutoffWeight_le U hn M hM β hβ enlarge inWin keep) ?_
    (interfaceCutoffWeight_tendsto U hn M hM β hβ enlarge inWin keep)
    (fun X => interfacePerturbedCompleteObservation enlarge visible X) E
  obtain ⟨X₀, hX₀⟩ := interfaceHistory_exists_inWindow (φ := φ) (hφ := hφ) enlarge inWin
  have hs : Summable (interfaceWindowWeight U hn M hM β enlarge inWin keep) :=
    Summable.of_nonneg_of_le (interfaceWindowWeight_nonneg U hn M hM β enlarge inWin keep)
      (interfaceWindowWeight_le U hn M hM β hβ enlarge inWin keep) hm
  refine lt_of_lt_of_le ?_ (hs.le_tsum X₀
    (fun X _ => interfaceWindowWeight_nonneg U hn M hM β enlarge inWin keep X))
  unfold interfaceWindowWeight
  rw [if_pos hX₀]
  exact interfaceHistoryRealWeight_pos U hn M hM β keep X₀

/-- **The two infinite laws differ by at most the exceptional mass of the finite cutoffs.**
Let the complete history law (all groups, all labels) and the restricted window law (groups with
`inWin`, labels `keep₂`) be observed through `visible`.  If the pair-switch exceptional mass of
the finite cutoffs (`interfaceMarkedExceptionalMass`) is eventually at most `bound`, then for every
event `E` of the observation the two probabilities differ by at most `bound`.  This is the
total-variation step of the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): finite marked switching (`interfacePerturbedMarkedEventDifference_le`),
the marked-sum bijection (`interfaceMarkedRatio_eq`) and the exhaustion limit
(`interfaceMarkedLaw_ratio_tendsto`).  The hypothesis `hcover` (the enlargement contains the
expanded pattern, part (i) of `InterfaceWitnessEnlargementSpec`) enters through
`interfaceHistory_of_compatibleGroups` in the marked-sum bijection and is discharged by the
enlargement specification of the caller. -/
theorem interfaceMarkedLaws_eventDifference_le (β : ℝ) (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (inWin₁ inWin₂ : Grp → Prop) (keep₁ keep₂ : Lab → Prop)
    (hwin : ∀ g, inWin₂ g → inWin₁ g) (hkeep : ∀ x, keep₂ x → keep₁ x) (bound : ℝ)
    (hmass : ∀ᶠ j in (atTop : Filter (Finset Grp × Finset Lab)),
      interfaceMarkedExceptionalMass U hn M hM β enlarge visible
        ((j.1.filter (interfaceGenuineGroup enlarge)).filter inWin₁)
        ((j.1.filter (interfaceGenuineGroup enlarge)).filter inWin₂)
        (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep₁ j.2)
        (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep₂ j.2) ≤
          bound)
    (E : Finset Grp → Prop) :
    |(∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          if E (interfacePerturbedCompleteObservation enlarge visible X) then
            interfaceWindowWeight U hn M hM β enlarge inWin₁ keep₁ X else 0) /
        (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge inWin₁ keep₁ X) -
      (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          if E (interfacePerturbedCompleteObservation enlarge visible X) then
            interfaceWindowWeight U hn M hM β enlarge inWin₂ keep₂ X else 0) /
        (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge inWin₂ keep₂ X)| ≤ bound := by
  classical
  have hP := interfaceMarkedLaw_ratio_tendsto U hn M hM β hβ hbudget enlarge visible
    inWin₁ keep₁ E
  have hQ := interfaceMarkedLaw_ratio_tendsto U hn M hM β hβ hbudget enlarge visible
    inWin₂ keep₂ E
  refine le_of_tendsto (hP.sub hQ).abs (hmass.mono fun j hj => ?_)
  let G₁ := (j.1.filter (interfaceGenuineGroup enlarge)).filter inWin₁
  let G₂ := (j.1.filter (interfaceGenuineGroup enlarge)).filter inWin₂
  let marks := interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep₁ j.2
  let retained := interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep₂ j.2
  have hg : G₂ ⊆ G₁ := fun g hg =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg).1, hwin g (Finset.mem_filter.1 hg).2⟩
  have hm : retained ⊆ marks := by
    intro x hx
    simp only [marks, retained, interfaceFiniteLabels, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hkeep x hx.2⟩
  have hgen₁ : ∀ g ∈ G₁, interfaceGenuineGroup enlarge g := fun g hg =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hg).1).2
  have hgen₂ : ∀ g ∈ G₂, interfaceGenuineGroup enlarge g := fun g hg =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hg).1).2
  haveI h₁ := interfacePerturbedMarkedState_finite U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    G₁ marks
  haveI h₂ := interfacePerturbedMarkedState_finite U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    G₂ retained
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    G₁ marks) := Fintype.ofFinite _
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    G₂ retained) := Fintype.ofFinite _
  have hSym : Std.Symm (fun g g' : Grp =>
      Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g')) :=
    ⟨fun _ _ h => h.symm⟩
  have hdiff := interfacePerturbedMarkedEventDifference_le U.family
    (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    (interfaceGroupContactChange' U hn M hM)
    (fun g : Grp => visible (mixedFamilyPattern enlarge g)) β
    (interfacePhysicalContactFaces U hn M hM φ)
    (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) hSym G₁ G₂ marks retained hg hm E
  have e₁ := interfaceMarkedRatio_eq U hn M hM β keep₁ j.2 enlarge hcover visible G₁ hgen₁ E
  have e₂ := interfaceMarkedRatio_eq U hn M hM β keep₂ j.2 enlarge hcover visible G₂ hgen₂ E
  dsimp only at hdiff
  rw [e₁, e₂] at hdiff
  exact hdiff.trans hj

end Exhaustion

end
end TiltedIsing.Impl.Interface

/-!
## Statement — marked-sum bijection, observation identification, exhaustion limits

Source: the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]),
finite-list marking (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]), exhaustion of the truncations (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]).
All declarations below are proof steps, not source results; `interfaceMarkedLaws_eventDifference_le`
is conditional on its `hmass` hypothesis (the exceptional-mass estimate of
the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], NOT proved here) and on the budget finiteness `hbudget`
(discharged for large `β` by `interfaceUnweightedShiftedSum_ne_top`).

* `InterfaceMarkedHistoryBijection.lean`: `interfaceMarkedState_sum_eq`, `interfaceHistoryTsum_eq_groupSum`,
  `interfaceHistorySum_finite_eq_markedSum` (PROVEN): for a finite list `𝒢` of genuine groups and a finite
  label list `J`, the weighted sum over complete histories whose groups lie in `𝒢` (labels restricted
  to `J`) of any function of the group list equals the positive prefactor
  `interfaceFiniteListPrefactor` times the same sum over the finite marked states of the cutoff.
  `hcover` (the enlargement contains the expanded pattern, part (i) of
  `InterfaceWitnessEnlargementSpec`) enters through `interfaceHistory_of_compatibleGroups`; it is a
  hypothesis of the caller and is discharged by the enlargement specification
  `InterfaceWitnessEnlargementSpec Wfam enlarge`.
* `interfaceMarkedRatio_eq` (PROVEN): the normalized finite marked law of the observed group list is
  the ratio of two history sums (observation identification: the observation of a history is
  `(groups).filter visible`, `interfacePerturbedCompleteObservation`).
* `interfaceCutoffWeight_tendsto`, `interfaceMarkedLaw_ratio_tendsto` (PROVEN, `hβ`, `hbudget`): along the
  cutoffs (finite group list, finite label list) the normalized cutoff mass of an event converges to
  the infinite window law's mass; dominated by the summable majorant `exp(2ε|P|) exp(-(β-ε)E)`
  (`interfaceHistoryMajorant_summable`, `interfaceHistoryRealWeight_le`).
* `interfaceMarkedLaws_eventDifference_le` (PROVEN under the named hypothesis `hmass`): the two
  infinite laws (windows `inWin₁`, `inWin₂`; labels `keep₁ ⊇ keep₂`) differ on every event of the
  observation by at most `bound`, if the pair-switch exceptional mass of the finite cutoffs is
  eventually at most `bound`.
-/
