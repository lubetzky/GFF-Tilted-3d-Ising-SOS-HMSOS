-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionTwoCopyBudget
public import TiltedIsing.Impl.Interface.InterfaceMarkedSpecifiedObjects

/-! # The specified collections of the two copies and the marked family budget

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the objects specified by the connection estimate are the
groups and marks of both copies; the enhanced envelope sum over those with a prescribed footprint
union is at most the marked family budget sum
(`interfacePerturbedMarkedFamilyBudget_of_rootBound`), because forgetting the union and connection
constraints only increases the sum (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped Classical ENNReal
noncomputable section

section Bridge

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (U : InterfacePerturbation C₀)
  (w : Option U.family.Sector) {Tile : Type*}

/-- The groups and marks of the two copies specified by one connection collection `ξ`. -/
abbrev InterfaceMarkedObjects (α : Type*) {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (w : Option U.family.Sector) :=
  (Finset α × Finset (U.family.Label w)) × (Finset α × Finset (U.family.Label w))

/-- A collection is admissible when each copy is a compatible subfamily of its cutoff, and each
specified mark is attached to a changed plaquette of a specified group (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def InterfaceMarkedObjects.Valid (compatible : α → α → Prop)
    (change : α → Finset (U.family.Plaquette w)) (groups restricted : Finset α)
    (marks retained : Finset (U.family.Label w)) (ξ : InterfaceMarkedObjects α U w) : Prop :=
  ξ.1.1 ⊆ groups ∧ ξ.2.1 ⊆ restricted ∧ ξ.1.2 ⊆ marks ∧ ξ.2.2 ⊆ retained ∧
    (ξ.1.1 : Set α).Pairwise compatible ∧ (ξ.2.1 : Set α).Pairwise compatible ∧
    ∀ x ∈ ξ.1.2 ∪ ξ.2.2, ∃ g ∈ ξ.1.1 ∪ ξ.2.1, ∃ p ∈ change g, p ∈ U.family.carrier w x

/-- The finite set of admissible collections. -/
def interfaceMarkedAdmissible (compatible : α → α → Prop)
    (change : α → Finset (U.family.Plaquette w)) (groups restricted : Finset α)
    (marks retained : Finset (U.family.Label w)) : Finset (InterfaceMarkedObjects α U w) :=
  ((groups.powerset ×ˢ marks.powerset) ×ˢ (restricted.powerset ×ˢ retained.powerset)).filter
    (InterfaceMarkedObjects.Valid U w compatible change groups restricted marks retained)

theorem mem_interfaceMarkedAdmissible (compatible : α → α → Prop)
    (change : α → Finset (U.family.Plaquette w)) (groups restricted : Finset α)
    (marks retained : Finset (U.family.Label w)) (ξ : InterfaceMarkedObjects α U w) :
    ξ ∈ interfaceMarkedAdmissible U w compatible change groups restricted marks retained ↔
      InterfaceMarkedObjects.Valid U w compatible change groups restricted marks retained ξ := by
  unfold interfaceMarkedAdmissible
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  simp only [Finset.mem_product, Finset.mem_powerset]
  exact ⟨⟨h1, h3⟩, h2, h4⟩

/-- The tile footprint of a collection: the union of the footprints of its groups and marks. -/
def interfaceMarkedUnion (gfoot : α → Finset Tile) (mfoot : U.family.Label w → Finset Tile)
    (ξ : InterfaceMarkedObjects α U w) : Finset Tile :=
  (ξ.1.1 ∪ ξ.2.1).biUnion gfoot ∪ (ξ.1.2 ∪ ξ.2.2).biUnion mfoot

/-- The cost `Q = q + C₁ M` of a collection: the sizes of the `thin` groups of both copies plus
`C₁` times the masses of the marks (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfaceMarkedCost (gfoot : α → Finset Tile) (thin : α → Prop) (C₁ : ℝ)
    (ξ : InterfaceMarkedObjects α U w) : ℝ :=
  ((∑ g ∈ ξ.1.1, if thin g then ((gfoot g).card : ℝ) else 0) +
      ∑ g ∈ ξ.2.1, if thin g then ((gfoot g).card : ℝ) else 0) +
    C₁ * ((∑ x ∈ ξ.1.2, (U.family.mass w x : ℝ)) + ∑ x ∈ ξ.2.2, (U.family.mass w x : ℝ))

/-- The probability envelope `𝔞_β(𝒳, ℳ)` of a collection (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), with
`ε = normC e^{-normc β}`. -/
def interfaceMarkedEnvelope (β : ℝ) (gfoot : α → Finset Tile) (energy : α → ℝ)
    (ξ : InterfaceMarkedObjects α U w) : ℝ :=
  Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
        ((∑ g ∈ ξ.1.1, ((gfoot g).card : ℝ)) + ∑ g ∈ ξ.2.1, ((gfoot g).card : ℝ)) -
      (β - U.normC * Real.exp (-U.normc * β)) *
        ((∑ g ∈ ξ.1.1, energy g) + ∑ g ∈ ξ.2.1, energy g)) *
    ((∏ x ∈ ξ.1.2, interfacePositiveMarkWeight U.family β w x) *
      ∏ x ∈ ξ.2.2, interfacePositiveMarkWeight U.family β w x)

theorem interfaceMarkedEnvelope_nonneg (β : ℝ) (gfoot : α → Finset Tile) (energy : α → ℝ)
    (ξ : InterfaceMarkedObjects α U w) : 0 ≤ interfaceMarkedEnvelope U w β gfoot energy ξ := by
  unfold interfaceMarkedEnvelope
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _)))
    (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))))

/-- The right-hand side of the marked family budget
(`interfacePerturbedMarkedFamilyBudget_of_rootBound`), the enhanced sum over all admissible
subfamilies contained in `V` with attached marks. -/
def interfaceMarkedFamilySum (compatible : α → α → Prop) (change : α → Finset (U.family.Plaquette w))
    (gfoot : α → Finset Tile) (energy : α → ℝ) (thin : α → Prop) (β a C₁ : ℝ)
    (groups restricted : Finset α) (marks retained : Finset (U.family.Label w))
    (V : Finset Tile) : ℝ :=
  let ε := U.normC * Real.exp (-U.normc * β)
  let orig := interfacePerturbedEnhancedGroupActivity gfoot energy thin (β - ε) (2 * ε) a
  let attached (D : Finset (U.family.Plaquette w)) (J : Finset (U.family.Label w)) :=
    (J.filter fun x => ∃ p ∈ D, p ∈ U.family.carrier w x).powerset
  let factor (x : U.family.Label w) := interfacePositiveMarkWeight U.family β w x *
    Real.exp (a * C₁ * (U.family.mass w x : ℝ))
  ∑ S₁ ∈ interfacePerturbedContainedFamilies gfoot groups V,
    ∑ S₂ ∈ interfacePerturbedContainedFamilies gfoot restricted V,
      let D := S₁.biUnion change ∪ S₂.biUnion change
      ((∏ g ∈ S₁, orig g) * (∏ g ∈ S₂, orig g)) *
        (∑ M₁ ∈ attached D marks, ∑ M₂ ∈ attached D retained,
          (∏ x ∈ M₁, factor x) * (∏ x ∈ M₂, factor x))

/-- The envelope times `e^{aQ}` of a collection is the product of the enhanced activities of its
groups and marks, as in the displays of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
theorem interfaceMarkedEnvelope_cost_eq (gfoot : α → Finset Tile) (energy : α → ℝ)
    (thin : α → Prop) (β a C₁ : ℝ) (ξ : InterfaceMarkedObjects α U w) :
    Real.exp (a * interfaceMarkedCost U w gfoot thin C₁ ξ) *
        interfaceMarkedEnvelope U w β gfoot energy ξ =
      ((∏ g ∈ ξ.1.1, interfacePerturbedEnhancedGroupActivity gfoot energy thin
            (β - U.normC * Real.exp (-U.normc * β)) (2 * (U.normC * Real.exp (-U.normc * β))) a g) *
          ∏ g ∈ ξ.2.1, interfacePerturbedEnhancedGroupActivity gfoot energy thin
            (β - U.normC * Real.exp (-U.normc * β)) (2 * (U.normC * Real.exp (-U.normc * β))) a g) *
        ((∏ x ∈ ξ.1.2, interfacePositiveMarkWeight U.family β w x *
            Real.exp (a * C₁ * (U.family.mass w x : ℝ))) *
          ∏ x ∈ ξ.2.2, interfacePositiveMarkWeight U.family β w x *
            Real.exp (a * C₁ * (U.family.mass w x : ℝ))) := by
  unfold interfaceMarkedEnvelope interfaceMarkedCost
  generalize U.normC * Real.exp (-U.normc * β) = ε
  have hg (S : Finset α) :
      ∏ g ∈ S, interfacePerturbedEnhancedGroupActivity gfoot energy thin (β - ε) (2 * ε) a g =
        Real.exp (2 * ε * (∑ g ∈ S, ((gfoot g).card : ℝ)) - (β - ε) * (∑ g ∈ S, energy g) +
          a * ∑ g ∈ S, if thin g then ((gfoot g).card : ℝ) else 0) := by
    unfold interfacePerturbedEnhancedGroupActivity
    rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  have hm (M : Finset (U.family.Label w)) :
      ∏ x ∈ M, interfacePositiveMarkWeight U.family β w x *
          Real.exp (a * C₁ * (U.family.mass w x : ℝ)) =
        (∏ x ∈ M, interfacePositiveMarkWeight U.family β w x) *
          Real.exp (a * C₁ * ∑ x ∈ M, (U.family.mass w x : ℝ)) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  rw [hg, hg, hm, hm]
  simp only [mul_add, mul_sub, add_mul, sub_mul, Real.exp_add, Real.exp_sub]
  ring

/-- **Dropping the union and connection constraints** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the enhanced envelope
sum over the admissible collections with footprint union exactly `V` is at most the marked family
budget sum of `V`.  The hypotheses are that the compatible groups of a cutoff have disjoint
footprints, and that the restricted list lies in the full one. -/
theorem interfaceMarkedFiber_sum_le (compatible : α → α → Prop)
    (change : α → Finset (U.family.Plaquette w)) (gfoot : α → Finset Tile)
    (mfoot : U.family.Label w → Finset Tile) (energy : α → ℝ) (thin : α → Prop)
    (β a C₁ : ℝ) (groups restricted : Finset α) (marks retained : Finset (U.family.Label w))
    (hg : restricted ⊆ groups)
    (hdis : ∀ g ∈ groups, ∀ h ∈ groups, compatible g h → Disjoint (gfoot g) (gfoot h))
    (V : Finset Tile) :
    (∑ ξ ∈ (interfaceMarkedAdmissible U w compatible change groups restricted marks retained).filter
        (fun ξ => interfaceMarkedUnion U w gfoot mfoot ξ = V),
      Real.exp (a * interfaceMarkedCost U w gfoot thin C₁ ξ) *
        interfaceMarkedEnvelope U w β gfoot energy ξ) ≤
      interfaceMarkedFamilySum U w compatible change gfoot energy thin β a C₁ groups restricted
        marks retained V := by
  set T := (interfaceMarkedAdmissible U w compatible change groups restricted marks retained).filter
    (fun ξ => interfaceMarkedUnion U w gfoot mfoot ξ = V) with hT
  have hid := interfaceMarkedEnvelope_cost_eq U w gfoot energy thin β a C₁
  rw [Finset.sum_congr rfl (fun ξ _ => hid ξ)]
  have hmaps : ∀ ξ ∈ T, (ξ.1.1, ξ.2.1) ∈
      interfacePerturbedContainedFamilies gfoot groups V ×ˢ
        interfacePerturbedContainedFamilies gfoot restricted V := by
    intro ξ hξ
    obtain ⟨hξ1, hξ2⟩ := Finset.mem_filter.mp hξ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      (mem_interfaceMarkedAdmissible U w compatible change groups restricted marks retained ξ).mp hξ1
    have hsub (g : α) (hg' : g ∈ ξ.1.1 ∪ ξ.2.1) : gfoot g ⊆ V := by
      rw [← hξ2]
      intro t ht
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg', ht⟩)
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · simp only [interfacePerturbedContainedFamilies, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨h1, fun g hg' => hsub g (Finset.mem_union_left _ hg'), ?_⟩
      intro g hg' h hh hne
      exact hdis g (h1 hg') h (h1 hh) (h5 hg' hh hne)
    · simp only [interfacePerturbedContainedFamilies, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨h2, fun g hg' => hsub g (Finset.mem_union_right _ hg'), ?_⟩
      intro g hg' h hh hne
      exact hdis g (hg (h2 hg')) h (hg (h2 hh)) (h6 hg' hh hne)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ => (ξ.1.1, ξ.2.1)) hmaps]
  unfold interfaceMarkedFamilySum
  simp only []
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun S₂ hS₂ => ?_
  set D := S₁.biUnion change ∪ S₂.biUnion change with hD
  set orig := interfacePerturbedEnhancedGroupActivity gfoot energy thin
    (β - U.normC * Real.exp (-U.normc * β)) (2 * (U.normC * Real.exp (-U.normc * β))) a with horig
  set factor := fun x : U.family.Label w => interfacePositiveMarkWeight U.family β w x *
    Real.exp (a * C₁ * (U.family.mass w x : ℝ)) with hfactor
  set att₁ := (marks.filter fun x => ∃ p ∈ D, p ∈ U.family.carrier w x).powerset with hatt₁
  set att₂ := (retained.filter fun x => ∃ p ∈ D, p ∈ U.family.carrier w x).powerset with hatt₂
  have hpos : 0 ≤ (∏ g ∈ S₁, orig g) * ∏ g ∈ S₂, orig g :=
    mul_nonneg (Finset.prod_nonneg fun g _ => (Real.exp_pos _).le)
      (Finset.prod_nonneg fun g _ => (Real.exp_pos _).le)
  have hfpos (M : Finset (U.family.Label w)) : 0 ≤ ∏ x ∈ M, factor x :=
    Finset.prod_nonneg fun x _ => mul_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))) (Real.exp_pos _).le
  -- the fibre over `(S₁, S₂)` injects into the attached mark lists
  set fib := T.filter (fun ξ => (ξ.1.1, ξ.2.1) = (S₁, S₂)) with hfib
  have hfibsub : fib.image (fun ξ => (ξ.1.2, ξ.2.2)) ⊆ att₁ ×ˢ att₂ := by
    intro y hy
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hξT, hξe⟩ := Finset.mem_filter.mp hξ
    obtain ⟨hξ1, -⟩ := Finset.mem_filter.mp hξT
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      (mem_interfaceMarkedAdmissible U w compatible change groups restricted marks retained ξ).mp hξ1
    have e1 : ξ.1.1 = S₁ := congrArg Prod.fst hξe
    have e2 : ξ.2.1 = S₂ := congrArg Prod.snd hξe
    have hatt (x : U.family.Label w) (hx : x ∈ ξ.1.2 ∪ ξ.2.2) :
        ∃ p ∈ D, p ∈ U.family.carrier w x := by
      obtain ⟨g, hg', p, hp, hpx⟩ := h7 x hx
      refine ⟨p, ?_, hpx⟩
      rw [hD, Finset.mem_union]
      rcases Finset.mem_union.mp hg' with hg' | hg'
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨g, e1 ▸ hg', hp⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨g, e2 ▸ hg', hp⟩)
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [hatt₁, Finset.mem_powerset]
      intro x hx
      exact Finset.mem_filter.mpr ⟨h3 hx, hatt x (Finset.mem_union_left _ hx)⟩
    · rw [hatt₂, Finset.mem_powerset]
      intro x hx
      exact Finset.mem_filter.mpr ⟨h4 hx, hatt x (Finset.mem_union_right _ hx)⟩
  have hinj : Set.InjOn (fun ξ : InterfaceMarkedObjects α U w => (ξ.1.2, ξ.2.2))
      (fib : Set (InterfaceMarkedObjects α U w)) := by
    intro ξ hξ ξ' hξ' h
    have e : (ξ.1.1, ξ.2.1) = (ξ'.1.1, ξ'.2.1) :=
      (Finset.mem_filter.mp hξ).2.trans (Finset.mem_filter.mp hξ').2.symm
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ := ξ
    obtain ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ := ξ'
    simp only [Prod.mk.injEq] at h e ⊢
    exact ⟨⟨e.1, h.1⟩, e.2, h.2⟩
  calc (∑ ξ ∈ fib, ((∏ g ∈ ξ.1.1, orig g) * ∏ g ∈ ξ.2.1, orig g) *
          ((∏ x ∈ ξ.1.2, factor x) * ∏ x ∈ ξ.2.2, factor x))
      = ∑ y ∈ fib.image (fun ξ => (ξ.1.2, ξ.2.2)), ((∏ g ∈ S₁, orig g) * ∏ g ∈ S₂, orig g) *
          ((∏ x ∈ y.1, factor x) * ∏ x ∈ y.2, factor x) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun ξ hξ => ?_
        have e : (ξ.1.1, ξ.2.1) = (S₁, S₂) := (Finset.mem_filter.mp hξ).2
        have e1 : ξ.1.1 = S₁ := congrArg Prod.fst e
        have e2 : ξ.2.1 = S₂ := congrArg Prod.snd e
        rw [e1, e2]
    _ ≤ ∑ y ∈ att₁ ×ˢ att₂, ((∏ g ∈ S₁, orig g) * ∏ g ∈ S₂, orig g) *
          ((∏ x ∈ y.1, factor x) * ∏ x ∈ y.2, factor x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hfibsub fun y _ _ =>
          mul_nonneg hpos (mul_nonneg (hfpos _) (hfpos _))
    _ = ((∏ g ∈ S₁, orig g) * ∏ g ∈ S₂, orig g) *
          ∑ M₁ ∈ att₁, ∑ M₂ ∈ att₂, (∏ x ∈ M₁, factor x) * ∏ x ∈ M₂, factor x := by
        rw [Finset.sum_product, Finset.mul_sum]
        exact Finset.sum_congr rfl fun M₁ _ => by rw [Finset.mul_sum]

/-- The sum over the collections with footprint union `V` in the form used by the connection
estimate: an `ENNReal` sum over the finite type of admissible collections. -/
theorem interfaceMarkedTsum_le_familySum (compatible : α → α → Prop)
    (change : α → Finset (U.family.Plaquette w)) (gfoot : α → Finset Tile)
    (mfoot : U.family.Label w → Finset Tile) (energy : α → ℝ) (thin : α → Prop)
    (β a C₁ : ℝ) (groups restricted : Finset α) (marks retained : Finset (U.family.Label w))
    (hg : restricted ⊆ groups)
    (hdis : ∀ g ∈ groups, ∀ h ∈ groups, compatible g h → Disjoint (gfoot g) (gfoot h))
    (V : Finset Tile) :
    (∑' ξ : {ξ : {ξ : InterfaceMarkedObjects α U w //
          ξ ∈ interfaceMarkedAdmissible U w compatible change groups restricted marks retained} //
        interfaceMarkedUnion U w gfoot mfoot ξ.1 = V},
      ENNReal.ofReal (Real.exp (a * interfaceMarkedCost U w gfoot thin C₁ ξ.1.1)) *
        ENNReal.ofReal (interfaceMarkedEnvelope U w β gfoot energy ξ.1.1)) ≤
      ENNReal.ofReal (interfaceMarkedFamilySum U w compatible change gfoot energy thin β a C₁
        groups restricted marks retained V) := by
  set T := interfaceMarkedAdmissible U w compatible change groups restricted marks retained
  set P := fun ξ : InterfaceMarkedObjects α U w => interfaceMarkedUnion U w gfoot mfoot ξ = V
  set g := fun ξ : InterfaceMarkedObjects α U w =>
    ENNReal.ofReal (Real.exp (a * interfaceMarkedCost U w gfoot thin C₁ ξ)) *
      ENNReal.ofReal (interfaceMarkedEnvelope U w β gfoot energy ξ) with hgdef
  have hnn (ξ : InterfaceMarkedObjects α U w) :
      0 ≤ interfaceMarkedEnvelope U w β gfoot energy ξ := by
    unfold interfaceMarkedEnvelope
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _)))
      (Finset.prod_nonneg fun x _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))))
  have h1 : (∑' ξ : {ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} // P ξ.1}, g ξ.1.1) =
      ∑' ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T},
        if P ξ.1 then g ξ.1 else 0 := by
    have h := tsum_subtype {ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} | P ξ.1}
      (fun ξ => g ξ.1)
    refine Eq.trans ?_ (h.trans (tsum_congr fun ξ => ?_))
    · rfl
    · simp only [Set.indicator, Set.mem_setOf_eq]
  have h2 : (∑' ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T}, if P ξ.1 then g ξ.1 else 0) =
      ∑ ξ ∈ T, if P ξ then g ξ else 0 := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort T (fun ξ => if P ξ then g ξ else 0)
  change (∑' ξ : {ξ : {ξ : InterfaceMarkedObjects α U w // ξ ∈ T} // P ξ.1}, g ξ.1.1) ≤ _
  rw [h1, h2, ← Finset.sum_filter]
  have h3 : (∑ ξ ∈ T.filter P, g ξ) = ENNReal.ofReal
      (∑ ξ ∈ T.filter P, Real.exp (a * interfaceMarkedCost U w gfoot thin C₁ ξ) *
        interfaceMarkedEnvelope U w β gfoot energy ξ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ξ _ => mul_nonneg (Real.exp_pos _).le (hnn ξ)]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [h3]
  exact ENNReal.ofReal_le_ofReal
    (interfaceMarkedFiber_sum_le U w compatible change gfoot mfoot energy thin β a C₁ groups
      restricted marks retained hg hdis V)

end Bridge

end
end TiltedIsing.Impl.Interface
