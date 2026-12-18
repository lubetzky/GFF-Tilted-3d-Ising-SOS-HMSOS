-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
public import TiltedIsing.Impl.Interface.InterfacePerturbedGroupListEquiv

/-! # The marked-sum bijection on compatible group lists

§4 [`sec:model-grassmann`] (the groups of a history are independently insertable and
deletable), the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`] (finite-list marking) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (first step of the switching:
finite label lists and a finite common list of allowed geometric group states).

A finite list `𝒢` of genuine complete geometric groups and a finite list `J` of contact labels cut
the complete histories down to those whose groups lie in `𝒢`.  By
`interfaceHistoryGroups_injective`, `interfaceHistoryGroups_pairwise_compatible` and
`interfaceHistory_of_compatibleGroups`, such histories are in bijection with the pairwise
compatible sublists of `𝒢`; by `interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum`, the
weight of a history with the labels restricted to `J` is a positive constant times the sum of the
positive marked weights of its group list.  Hence every weighted sum over the cut histories is the
same constant times the corresponding sum over the finite marked states of
`InterfacePerturbedFiniteSwitchCarrier`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff ENNReal
noncomputable section

section Generic

/-- A sum over the finite marked states of a compatible cutoff is the sum over compatible group
sublists and mark sublists. -/
theorem interfaceMarkedState_sum_eq {α : Type*} [DecidableEq α] {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (w : Option F.Sector) (compatible : α → α → Prop)
    (groups : Finset α) (marks : Finset (F.Label w))
    [Fintype (InterfacePerturbedMarkedState F w compatible groups marks)]
    (a : Finset α × Finset (F.Label w) → ℝ) :
    ∑ s : InterfacePerturbedMarkedState F w compatible groups marks, a s.1 =
      ∑ L ∈ groups.powerset.filter (fun L : Finset α => (L : Set α).Pairwise compatible),
        ∑ Mk ∈ marks.powerset, a (L, Mk) := by
  classical
  rw [← Finset.sum_subtype
    ((groups.powerset ×ˢ marks.powerset).filter (fun s => (s.1 : Set α).Pairwise compatible))
    (p := fun s : Finset α × Finset (F.Label w) =>
      s.1 ⊆ groups ∧ s.2 ⊆ marks ∧ (s.1 : Set α).Pairwise compatible)
    (by
      intro s
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      tauto) a]
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h : (L : Set α).Pairwise compatible <;> simp [h]

end Generic

section Concrete

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Grp" => Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))

/-- A sum over complete histories whose groups lie in the finite list `𝒢`, of a function of the
group list, is the sum over the pairwise compatible sublists of `𝒢`, provided every group of `𝒢`
is a genuine group of some history. -/
theorem interfaceHistoryTsum_eq_groupSum
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (𝒢 : Finset Grp)
    (hgen : ∀ g ∈ 𝒢, ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      g ∈ interfaceHistoryGroups enlarge X)
    (b : Finset Grp → ℝ) :
    ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ 𝒢 then b (interfaceHistoryGroups enlarge X) else 0) =
      ∑ L ∈ 𝒢.powerset.filter (fun L : Finset Grp => (L : Set Grp).Pairwise
        (fun g g' => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))),
        b L := by
  classical
  let comp : Grp → Grp → Prop :=
    fun g g' => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g')
  let f : Finset Grp → ℝ := fun L => if L ⊆ 𝒢 ∧ (L : Set Grp).Pairwise comp then b L else 0
  have hinj := interfaceHistoryGroups_injective (φ := φ) (hφ := hφ) enlarge
  have hfun : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      (if interfaceHistoryGroups enlarge X ⊆ 𝒢 then b (interfaceHistoryGroups enlarge X) else 0) =
        f (interfaceHistoryGroups enlarge X) := by
    intro X
    have hc := interfaceHistoryGroups_pairwise_compatible enlarge X
    by_cases h : interfaceHistoryGroups enlarge X ⊆ 𝒢
    · simp [f, h, hc, comp]
    · simp [f, h]
  have hsupp : Function.support f ⊆ Set.range (interfaceHistoryGroups enlarge) := by
    intro L hL
    have hL' : L ⊆ 𝒢 ∧ (L : Set Grp).Pairwise comp := by
      by_contra hcon
      exact hL (by simp [f, hcon])
    obtain ⟨X, hX⟩ := interfaceHistory_of_compatibleGroups enlarge hcover L
      (fun g hg => hgen g (hL'.1 hg)) hL'.2
    exact ⟨X, hX⟩
  calc
    ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ 𝒢 then b (interfaceHistoryGroups enlarge X)
          else 0) = ∑' X, f (interfaceHistoryGroups enlarge X) := tsum_congr hfun
    _ = ∑' L, f L := hinj.tsum_eq hsupp
    _ = ∑ L ∈ 𝒢.powerset.filter (fun L : Finset Grp => (L : Set Grp).Pairwise comp), f L := by
      apply tsum_eq_sum
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_powerset, not_and] at hL
      by_cases h : L ⊆ 𝒢
      · simp [f, h, hL h]
      · simp [f, h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_powerset] at hL
      simp [f, hL.1, hL.2]

end Concrete

section Weights

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Grp" => Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))

/-- The positive constant relating the weight of a history with the labels restricted to the finite
list `J` to the sum of its positive marked weights (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). -/
def interfaceFiniteListPrefactor (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M))) : ℝ :=
  (∏ x ∈ interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J,
      Real.exp (min (contactActivity U.family β (interfacePhysicalContactWorld U hn M) x) 0)) /
    Real.exp (∑ x ∈ interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J,
      contactActivity U.family β (interfacePhysicalContactWorld U hn M) x *
        contactIndicator U.family (interfacePhysicalContactWorld U hn M) x
          (interfacePhysicalContactFaces U hn M hM φ))

theorem interfaceFiniteListPrefactor_pos (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M))) :
    0 < interfaceFiniteListPrefactor (φ := φ) U hn M hM β keep J := by
  unfold interfaceFiniteListPrefactor
  positivity

/-- **The marked-sum bijection** (§4 [`sec:model-grassmann`]; the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). For a finite
list `𝒢` of genuine groups and a finite label list `J`, every weighted sum over the complete
histories whose groups lie in `𝒢`, with the labels restricted to `J`, of a function of the group
list is the positive constant `interfaceFiniteListPrefactor` times the same weighted sum over the
finite marked states of the cutoff `(𝒢, J)`. -/
theorem interfaceHistorySum_finite_eq_markedSum (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M)))
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (𝒢 : Finset Grp)
    (hgen : ∀ g ∈ 𝒢, ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      g ∈ interfaceHistoryGroups enlarge X)
    (f : Finset Grp → ℝ)
    [Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
      (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
      𝒢 (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J))] :
    ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ 𝒢 then
          (interfacePerturbedCompleteHistoryWeight U β hn M hM
            (interfaceFiniteKeep U.family (interfacePhysicalContactWorld U hn M) keep J) X).toReal *
            f (interfaceHistoryGroups enlarge X) else 0) =
      interfaceFiniteListPrefactor (φ := φ) U hn M hM β keep J *
        ∑ s : InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M)
            (fun g g' : Grp =>
              Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
            𝒢 (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J),
          interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
            (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
            (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ)) s.1 * f s.1.1 := by
  classical
  let w := interfacePhysicalContactWorld U hn M
  let labels := interfaceFiniteLabels U.family w keep J
  let wt := interfacePerturbedMarkedStateWeight U.family w (interfaceGroupContactChange' U hn M hM)
    β (interfacePhysicalContactFaces U hn M hM φ)
    (interfacePerturbedGroupEnergy (φ := φ) (hφ := hφ))
  let c := interfaceFiniteListPrefactor (φ := φ) U hn M hM β keep J
  have hc : 0 < c := interfaceFiniteListPrefactor_pos U hn M hM β keep J
  have hweight : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      (interfacePerturbedCompleteHistoryWeight U β hn M hM
        (interfaceFiniteKeep U.family w keep J) X).toReal =
        c * ∑ Mk ∈ labels.powerset, wt (interfaceHistoryGroups enlarge X, Mk) := by
    intro X
    rw [interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum U hn M hM β keep J enlarge X,
      ENNReal.toReal_ofReal]
    · rfl
    · exact mul_nonneg hc.le (Finset.sum_nonneg fun Mk _ =>
        interfacePerturbedMarkedStateWeight_nonneg U.family w _ β _ _ _)
  have h1 := interfaceHistoryTsum_eq_groupSum enlarge hcover 𝒢 hgen
    (fun L => c * (∑ Mk ∈ labels.powerset, wt (L, Mk)) * f L)
  have h2 := interfaceMarkedState_sum_eq U.family w
    (fun g g' : Grp => Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
    𝒢 labels (fun s => wt s * f s.1)
  calc
    _ = ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        (if interfaceHistoryGroups enlarge X ⊆ 𝒢 then
          c * (∑ Mk ∈ labels.powerset, wt (interfaceHistoryGroups enlarge X, Mk)) *
            f (interfaceHistoryGroups enlarge X) else 0) := by
      refine tsum_congr fun X => ?_
      rw [hweight X]
    _ = _ := h1
    _ = c * ∑ s : InterfacePerturbedMarkedState U.family w
          (fun g g' : Grp =>
            Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))
          𝒢 labels, wt s.1 * f s.1.1 := by
      have h3 := h2
      simp only [] at h3
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun L _ => ?_
      · ext L
        simp only [Finset.mem_filter]
      · rw [mul_assoc, Finset.sum_mul]

end Weights

end
end TiltedIsing.Impl.Interface

/-!
## Statement

See the statement at the end of `InterfaceMarkedLawLimits.lean` (marked-sum bijection `interfaceHistorySum_finite_eq_markedSum`).
-/
