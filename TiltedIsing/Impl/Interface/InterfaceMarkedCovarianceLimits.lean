-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedLawLimits
public import TiltedIsing.Impl.Interface.InterfaceMarkedCovarianceConnection
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Exhaustion limits of the means of bounded observables of the marked laws

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]): the covariance of
bounded observables is `cov(F, G) = E[FG] - E[F]E[G]`; its bound is proved on the finite marked laws
(two full copies, `interfacePerturbedMarkedCovariance_le`), and "`lem:interface-perturbed-positive-marks` permits exhaustion of
the finite lists with all incident marks". This file proves the exhaustion for the three means `E[F]`, `E[G]`, `E[FG]`
of bounded observables of the observed group lists (the event version is
`interfaceMarkedLaw_ratio_tendsto`), and from it the covariance of the infinite complete law is at
most `2 u v` times the eventual covariance connection mass of the finite cutoffs.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff ENNReal
noncomputable section

section Abstract

/-- Normalized weighted means of a bounded observable with a common summable majorant converge: if
nonnegative weights `a j` converge pointwise to `alim`, are dominated by a summable `m`, and `alim` has
positive total mass, then the normalized mean of every bounded `ψ` converges. -/
theorem interfaceNormalizedExpectation_tendsto {ι H : Type*} {l : Filter ι}
    (a : ι → H → ℝ) (alim m : H → ℝ) (hm : Summable m)
    (ha0 : ∀ j X, 0 ≤ a j X) (ham : ∀ j X, a j X ≤ m X)
    (hpos : 0 < ∑' X, alim X)
    (hpt : ∀ X, Tendsto (fun j => a j X) l (𝓝 (alim X))) (ψ : H → ℝ) (K : ℝ)
    (hψ : ∀ X, |ψ X| ≤ K) :
    Tendsto (fun j => (∑' X, a j X * ψ X) / ∑' X, a j X) l
      (𝓝 ((∑' X, alim X * ψ X) / ∑' X, alim X)) := by
  have hne : Nonempty H := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hpos
  obtain ⟨X₀⟩ := hne
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ X₀)
  have hnum : Tendsto (fun j => ∑' X, a j X * ψ X) l (𝓝 (∑' X, alim X * ψ X)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun X => K * m X) (hm.mul_left K)
      (fun X => (hpt X).mul_const (ψ X)) (Eventually.of_forall fun j X => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 j X)]
    calc a j X * |ψ X| ≤ m X * K :=
          mul_le_mul (ham j X) (hψ X) (abs_nonneg _) ((ha0 j X).trans (ham j X))
      _ = K * m X := mul_comm _ _
  have hden : Tendsto (fun j => ∑' X, a j X) l (𝓝 (∑' X, alim X)) :=
    tendsto_tsum_of_dominated_convergence hm hpt (Eventually.of_forall fun j X => by
      simpa only [Real.norm_of_nonneg (ha0 j X)] using ham j X)
  exact hnum.div hden hpos.ne'

end Abstract

section Exhaustion

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Grp" => Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))
local notation "Lab" => U.family.Label (interfacePhysicalContactWorld U hn M)

/-- **Marked-sum bijection for means.** For a finite list `L` of genuine groups and a finite label list
`J`, the normalized finite marked mean of a function `f` of the group list is the ratio of two history
sums (the positive prefactor of `interfaceHistorySum_finite_eq_markedSum` cancels). -/
theorem interfaceMarkedExpectation_eq (β : ℝ) (keep : Lab → Prop) (J : Finset Lab)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (L : Finset Grp) (hgen : ∀ g ∈ L, interfaceGenuineGroup enlarge g) (f : Finset Grp → ℝ)
    [Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
      (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
      L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J))] :
    (∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
      interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
          (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
          (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) s.1 /
        (∑ s' : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
            (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g)
              (mixedFamilyPattern enlarge g'))
            L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
          interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
            (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
            (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) s'.1) * f s.1.1) =
    (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        if interfaceHistoryGroups enlarge X ⊆ L then
          interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X *
            f (interfaceHistoryGroups enlarge X) else 0) /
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
  have hnum := interfaceHistorySum_finite_eq_markedSum U hn M hM β keep J enlarge hcover L hgen f
  simp only [hweight, mul_one] at hden
  simp only [hweight] at hnum
  have hnum' : (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        if interfaceHistoryGroups enlarge X ⊆ L then
          interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X *
            f (interfaceHistoryGroups enlarge X) else 0) =
      c * ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
        wt s.1 * f s.1.1 := hnum
  have hZ : (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ L then
          interfaceHistoryRealWeight U hn M hM β (fun x => keep x ∧ x ∈ J) X else 0)) =
      c * ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
        (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
        L (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
        wt s.1 := hden
  rw [hnum', hZ, mul_div_mul_left _ _ hc.ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by rw [div_mul_eq_mul_div]

/-- Pointwise bound of the weights used for the means of bounded observables. -/
theorem interfaceMarkedLaw_expectation_tendsto (β : ℝ) (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (inWin : Grp → Prop) (keep : Lab → Prop)
    (ψ : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ → ℝ) (K : ℝ) (hψ : ∀ X, |ψ X| ≤ K) :
    Tendsto (fun j : Finset Grp × Finset Lab =>
      (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceCutoffWeight U hn M hM β enlarge inWin keep j X * ψ X) /
        ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceCutoffWeight U hn M hM β enlarge inWin keep j X)
      atTop
      (𝓝 ((∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
            interfaceWindowWeight U hn M hM β enlarge inWin keep X * ψ X) /
          ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
            interfaceWindowWeight U hn M hM β enlarge inWin keep X)) := by
  have hm := interfaceHistoryMajorant_summable U β hbudget
  refine interfaceNormalizedExpectation_tendsto
    (interfaceCutoffWeight U hn M hM β enlarge inWin keep)
    (interfaceWindowWeight U hn M hM β enlarge inWin keep) _ hm
    (interfaceCutoffWeight_nonneg U hn M hM β enlarge inWin keep)
    (interfaceCutoffWeight_le U hn M hM β hβ enlarge inWin keep) ?_
    (interfaceCutoffWeight_tendsto U hn M hM β hβ enlarge inWin keep) ψ K hψ
  obtain ⟨X₀, hX₀⟩ := interfaceHistory_exists_inWindow (φ := φ) (hφ := hφ) enlarge inWin
  have hs : Summable (interfaceWindowWeight U hn M hM β enlarge inWin keep) :=
    Summable.of_nonneg_of_le (interfaceWindowWeight_nonneg U hn M hM β enlarge inWin keep)
      (interfaceWindowWeight_le U hn M hM β hβ enlarge inWin keep) hm
  refine lt_of_lt_of_le ?_ (hs.le_tsum X₀
    (fun X _ => interfaceWindowWeight_nonneg U hn M hM β enlarge inWin keep X))
  unfold interfaceWindowWeight
  rw [if_pos hX₀]
  exact interfaceHistoryRealWeight_pos U hn M hM β keep X₀

/-- The covariance connection mass of the finite cutoff `(groups, marks)` of the complete law: the
pair-law mass, in two independent copies of the normalized marked state, of the pairs whose switch
component of an observed group contains a group observed from the second set (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]);
the right-hand side of `interfacePerturbedMarkedCovariance_le`. -/
def interfaceMarkedCovarianceMass (β : ℝ)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (visible visible₂ : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (groups : Finset Grp) (marks : Finset Lab) : ℝ :=
  haveI := interfacePerturbedMarkedState_finite U.family
    (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    groups marks
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    groups marks) := Fintype.ofFinite _
  interfacePerturbedCovarianceMass U (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
    (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) groups marks
    (fun g : Grp => visible (mixedFamilyPattern enlarge g))
    (fun g : Grp => visible₂ (mixedFamilyPattern enlarge g))

/-- **The covariance of the complete law is at most `2uv` times the covariance connection mass of the
finite cutoffs** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). PROVEN UNDER FURTHER ASSUMPTIONS: `hmass`, the eventual bound
of the covariance connection mass of the finite cutoffs (this is the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]'s
enumeration, NOT proved here), `hbudget` (discharged for large `β` by
`interfaceUnweightedShiftedSum_ne_top`) and `hcover` (part (i) of `InterfaceWitnessEnlargementSpec`).
The three means `E[F]`, `E[G]`, `E[FG]` are the means of the observations seen from the two
visibility predicates under the infinite complete history law, and each is the limit of its finite
cutoff mean (`interfaceMarkedLaw_expectation_tendsto`). -/
theorem interfaceMarkedLaws_covariance_le (β : ℝ) (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum (φ := φ) (hφ := hφ)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (visible visible₂ : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (F G : Finset Grp → ℝ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hF : ∀ S, |F S| ≤ u) (hG : ∀ S, |G S| ≤ v) (bound : ℝ)
    (hmass : ∀ᶠ j in (atTop : Filter (Finset Grp × Finset Lab)),
      interfaceMarkedCovarianceMass U hn M hM β enlarge visible visible₂
        ((j.1.filter (interfaceGenuineGroup enlarge)).filter (fun _ => True))
        (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M)
          (fun _ => True) j.2) ≤ bound) :
    |(∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) X *
            (F (interfacePerturbedCompleteObservation enlarge visible X) *
              G (interfacePerturbedCompleteObservation enlarge visible₂ X))) /
        (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) X) -
      ((∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) X *
            F (interfacePerturbedCompleteObservation enlarge visible X)) /
        (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) X)) *
      ((∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) X *
            G (interfacePerturbedCompleteObservation enlarge visible₂ X)) /
        (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfaceWindowWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) X))| ≤
      (2 * u * v) * bound := by
  classical
  have hFX : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      |F (interfacePerturbedCompleteObservation enlarge visible X)| ≤ u := fun X => hF _
  have hGX : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      |G (interfacePerturbedCompleteObservation enlarge visible₂ X)| ≤ v := fun X => hG _
  have hFGX : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      |F (interfacePerturbedCompleteObservation enlarge visible X) *
        G (interfacePerturbedCompleteObservation enlarge visible₂ X)| ≤ u * v := fun X => by
    rw [abs_mul]
    exact mul_le_mul (hF _) (hG _) (abs_nonneg _) hu
  have hP := interfaceMarkedLaw_expectation_tendsto U hn M hM β hβ hbudget enlarge
    (fun _ => True) (fun _ => True)
    (fun X => F (interfacePerturbedCompleteObservation enlarge visible X) *
      G (interfacePerturbedCompleteObservation enlarge visible₂ X)) (u * v) hFGX
  have hQ₁ := interfaceMarkedLaw_expectation_tendsto U hn M hM β hβ hbudget enlarge
    (fun _ => True) (fun _ => True)
    (fun X => F (interfacePerturbedCompleteObservation enlarge visible X)) u hFX
  have hQ₂ := interfaceMarkedLaw_expectation_tendsto U hn M hM β hβ hbudget enlarge
    (fun _ => True) (fun _ => True)
    (fun X => G (interfacePerturbedCompleteObservation enlarge visible₂ X)) v hGX
  refine le_of_tendsto (hP.sub (hQ₁.mul hQ₂)).abs (hmass.mono fun j hj => ?_)
  let G₁ := (j.1.filter (interfaceGenuineGroup enlarge)).filter (fun _ => True)
  let marks := interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M)
    (fun _ => True) j.2
  have hgen₁ : ∀ g ∈ G₁, interfaceGenuineGroup enlarge g := fun g hg =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hg).1).2
  haveI h₁ := interfacePerturbedMarkedState_finite U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    G₁ marks
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    G₁ marks) := Fintype.ofFinite _
  have hSym : Std.Symm (fun g g' : Grp =>
      Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g')) :=
    ⟨fun _ _ h => h.symm⟩
  have hcov := interfacePerturbedMarkedCovariance_le U.family (interfacePhysicalContactWorld U hn M)
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    (interfaceGroupContactChange' U hn M hM)
    (fun g : Grp => visible (mixedFamilyPattern enlarge g)) β
    (interfacePhysicalContactFaces U hn M hM φ)
    (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ))
    (fun g : Grp => visible₂ (mixedFamilyPattern enlarge g)) hSym G₁ marks F G u v hF hG
  dsimp only at hcov
  -- the three finite means are the ratios of history sums
  have e₁ := interfaceMarkedExpectation_eq U hn M hM β (fun _ => True) j.2 enlarge hcover G₁ hgen₁
    (fun L' => F (L'.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g))) *
      G (L'.filter (fun g : Grp => visible₂ (mixedFamilyPattern enlarge g))))
  have e₂ := interfaceMarkedExpectation_eq U hn M hM β (fun _ => True) j.2 enlarge hcover G₁ hgen₁
    (fun L' => F (L'.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g))))
  have e₃ := interfaceMarkedExpectation_eq U hn M hM β (fun _ => True) j.2 enlarge hcover G₁ hgen₁
    (fun L' => G (L'.filter (fun g : Grp => visible₂ (mixedFamilyPattern enlarge g))))
  have hcw : ∀ (ψ : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ → ℝ) (f : Finset Grp → ℝ),
      (∀ X, ψ X = f (interfaceHistoryGroups enlarge X)) →
      (∑' X, interfaceCutoffWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) j X * ψ X) /
        (∑' X, interfaceCutoffWeight U hn M hM β enlarge (fun _ => True) (fun _ => True) j X) =
      (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        if interfaceHistoryGroups enlarge X ⊆ G₁ then
          interfaceHistoryRealWeight U hn M hM β (fun x => True ∧ x ∈ j.2) X *
            f (interfaceHistoryGroups enlarge X) else 0) /
      ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ G₁ then
          interfaceHistoryRealWeight U hn M hM β (fun x => True ∧ x ∈ j.2) X else 0) := by
    intro ψ f hψf
    congr 1
    · refine tsum_congr fun X => ?_
      unfold interfaceCutoffWeight
      rw [hψf X]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (fun g hg => by
          have := h1 hg
          simp only [G₁, Finset.mem_filter, and_true] at this ⊢
          exact this) h2
      · exact absurd (fun g hg => by
          have := h2 hg
          simp only [G₁, Finset.mem_filter, and_true] at this ⊢
          exact this) h1
      · simp
    · refine tsum_congr fun X => ?_
      unfold interfaceCutoffWeight
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (fun g hg => by
          have := h1 hg
          simp only [G₁, Finset.mem_filter, and_true] at this ⊢
          exact this) h2
      · exact absurd (fun g hg => by
          have := h2 hg
          simp only [G₁, Finset.mem_filter, and_true] at this ⊢
          exact this) h1
      · rfl
  have c₁ := hcw (fun X => F (interfacePerturbedCompleteObservation enlarge visible X) *
      G (interfacePerturbedCompleteObservation enlarge visible₂ X))
    (fun L' => F (L'.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g))) *
      G (L'.filter (fun g : Grp => visible₂ (mixedFamilyPattern enlarge g)))) (fun X => rfl)
  have c₂ := hcw (fun X => F (interfacePerturbedCompleteObservation enlarge visible X))
    (fun L' => F (L'.filter (fun g : Grp => visible (mixedFamilyPattern enlarge g))))
    (fun X => rfl)
  have c₃ := hcw (fun X => G (interfacePerturbedCompleteObservation enlarge visible₂ X))
    (fun L' => G (L'.filter (fun g : Grp => visible₂ (mixedFamilyPattern enlarge g))))
    (fun X => rfl)
  beta_reduce at c₁ c₂ c₃
  refine le_trans (le_of_eq ?_) (hcov.trans (mul_le_mul_of_nonneg_left hj (by positivity)))
  rw [c₁, c₂, c₃, ← e₁, ← e₂, ← e₃]

end Exhaustion

end

end TiltedIsing.Impl.Interface

/-!
## Statement — exhaustion limits of the means of bounded observables (proof steps)

Source: the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("`lem:interface-perturbed-positive-marks` permits exhaustion of the finite lists with all incident marks, and `eq:history-witness-tail` gives the averaged bounds").
* `interfaceNormalizedExpectation_tendsto` (PROVEN): normalized weighted means of a bounded `ψ`
  converge under a summable majorant and pointwise convergence of the weights (dominated convergence).
* `interfaceMarkedExpectation_eq` (PROVEN under `hcover`, part (i) of `InterfaceWitnessEnlargementSpec`):
  the normalized finite marked mean of a function `f` of the group list equals the ratio of two history
  sums (cancels the prefactor of `interfaceHistorySum_finite_eq_markedSum`).
* `interfaceMarkedLaw_expectation_tendsto` (PROVEN, `β ≥ threshold`, `hbudget`): along the cutoffs
  (finite group list, finite label list) the finite-cutoff mean of a bounded observable converges to its
  mean under the infinite window law.
* `interfaceMarkedCovarianceMass` (definition): the covariance connection mass of a finite cutoff of the
  concrete groups and labels (instance of `interfacePerturbedCovarianceMass`).
* `interfaceMarkedLaws_covariance_le` (PROVEN UNDER the named `hmass`, `hbudget`, `hcover`): for bounded
  `F`, `G` (by `u`, `v`) the covariance `E[FG] - E[F]E[G]` of the observations seen from two visibility
  predicates under the infinite complete history law is at most `2uv · bound` if the covariance connection
  mass of the finite cutoffs is eventually at most `bound`.
-/
