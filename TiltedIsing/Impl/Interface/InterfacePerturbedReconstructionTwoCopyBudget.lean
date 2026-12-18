-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionMarkBudget

/-! # Group and mark contributions to the perturbed two-copy budget -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical
noncomputable section

variable {Group Tile : Type*}

/-- All compatible subfamilies of an allowed list whose patterns lie inside the
specified union. Disjointness is imposed separately in each copy. -/
def interfacePerturbedContainedFamilies (pattern : Group → Finset Tile)
    (allowed : Finset Group) (union : Finset Tile) : Finset (Finset Group) :=
  allowed.powerset.filter fun S =>
    (∀ g ∈ S, pattern g ⊆ union) ∧
      (S : Set Group).Pairwise fun g h => Disjoint (pattern g) (pattern h)

/-- The product-of-`1 + activity` estimate for one copy. Damping by each group's
size is compensated only once per tile, regardless of the number of groups.
Activities can range over complete group states with repeated patterns.
See §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
theorem interfacePerturbedContainedGroupSum_le_of_rootBound
    (pattern : Group → Finset Tile) (allowed : Finset Group) (union : Finset Tile)
    (activity : Group → ℝ) (ζ a : ℝ) (hζ : 0 ≤ ζ) (hw : ∀ g, 0 ≤ activity g)
    (hpattern : ∀ g ∈ allowed, (pattern g).Nonempty)
    (hroot : ∀ x, (∑ g ∈ allowed.filter (fun g => x ∈ pattern g),
      activity g * Real.exp (-ζ * (pattern g).card)) ≤ a) :
    (∑ S ∈ interfacePerturbedContainedFamilies pattern allowed union,
      ∏ g ∈ S, activity g) ≤ Real.exp ((ζ + a) * union.card) := by
  classical
  let inside := allowed.filter fun g => pattern g ⊆ union
  let damped := fun g => activity g * Real.exp (-ζ * (pattern g).card)
  have hd g : 0 ≤ damped g := mul_nonneg (hw g) (Real.exp_nonneg _)
  have hsub : interfacePerturbedContainedFamilies pattern allowed union ⊆ inside.powerset := by
    intro S hS
    simp only [interfacePerturbedContainedFamilies, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact fun g hg => Finset.mem_filter.mpr ⟨hS.1 hg, hS.2.1 g hg⟩
  have hmass : ∑ g ∈ inside, damped g ≤ a * union.card := by
    calc
      _ ≤ ∑ g ∈ inside, ∑ x ∈ union, if x ∈ pattern g then damped g else 0 := by
        apply Finset.sum_le_sum
        intro g hg
        obtain ⟨hgAllowed, hgInside⟩ := Finset.mem_filter.mp hg
        obtain ⟨x, hx⟩ := hpattern g hgAllowed
        simpa only [ite_eq_left hx] using
          (Finset.single_le_sum
            (f := fun x => if x ∈ pattern g then damped g else 0)
            (fun x _ => by split_ifs <;> simp [hd]) (hgInside hx))
      _ = ∑ x ∈ union, ∑ g ∈ inside.filter (fun g => x ∈ pattern g), damped g := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_filter]
      _ ≤ ∑ _x ∈ union, a := by
        apply Finset.sum_le_sum
        intro x _
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hd g)).trans (hroot x)
        exact fun g hg => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1, (Finset.mem_filter.mp hg).2⟩
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ S ∈ interfacePerturbedContainedFamilies pattern allowed union,
        Real.exp (ζ * union.card) * ∏ g ∈ S, damped g := by
      apply Finset.sum_le_sum
      intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hcard : ∑ g ∈ S, (pattern g).card ≤ union.card := by
        rw [← Finset.card_biUnion (fun g hg h hh hne => hS'.2.2 hg hh hne)]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr hS'.2.1)
      have hweight : ∏ g ∈ S, activity g =
          Real.exp (ζ * ∑ g ∈ S, ((pattern g).card : ℝ)) * ∏ g ∈ S, damped g := by
        dsimp only [damped]
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        have he : (∑ g ∈ S, -ζ * ((pattern g).card : ℝ)) =
            -(ζ * ∑ g ∈ S, ((pattern g).card : ℝ)) := by
          rw [Finset.mul_sum]
          simp only [neg_mul, Finset.sum_neg_distrib]
        rw [he, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [hweight]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hζ))
        (Finset.prod_nonneg fun g _ => hd g)
    _ ≤ ∑ S ∈ inside.powerset, Real.exp (ζ * union.card) * ∏ g ∈ S, damped g :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun S _ _ => mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun g _ => hd g))
    _ = Real.exp (ζ * union.card) * ∏ g ∈ inside, (1 + damped g) := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ Real.exp (ζ * union.card) * Real.exp (a * union.card) :=
      mul_le_mul_of_nonneg_left ((Real.prod_one_add_le_exp_sum inside hd).trans
        (Real.exp_le_exp.mpr hmass)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_mul]

/-- A low-cost marked union has a fat group and all tiles outside the fat groups
are paid for by thin group mass and mark mass. Each item in the list contributes
its size, even when its tiles also occur in another item. -/
theorem interfacePerturbedLowCost_has_fat
    {Item : Type*} (U : Finset Tile) (items : Finset Item)
    (pattern : Item → Finset Tile) (fat : Item → Prop) (cost : ℝ)
    (hcover : U ⊆ items.biUnion pattern)
    (hcost : ((∑ i ∈ items.filter (fun i => ¬ fat i), (pattern i).card : ℕ) : ℝ) ≤ cost)
    (hlow : cost < U.card) :
    ∃ i ∈ items, fat i ∧
      ((U \ (items.filter fat).biUnion pattern).card : ℝ) ≤ cost := by
  classical
  have hsub : U \ (items.filter fat).biUnion pattern ⊆
      (items.filter (fun i => ¬ fat i)).biUnion pattern := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hcover (Finset.mem_sdiff.mp hx).1)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, fun hf =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨hi, hf⟩, hxi⟩)⟩, hxi⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hbound : ((U \ (items.filter fat).biUnion pattern).card : ℝ) ≤ cost :=
    (show _ ≤ _ by exact_mod_cast hcard).trans hcost
  by_cases h : ∃ i ∈ items, fat i
  · obtain ⟨i, hi, hf⟩ := h
    exact ⟨i, hi, hf, hbound⟩
  · have hempty : items.filter fat = ∅ := Finset.filter_eq_empty_iff.mpr
      fun i hi hf => h ⟨i, hi, hf⟩
    rw [hempty] at hbound
    simp at hbound
    exact (not_lt_of_ge hbound hlow).elim

/-- Group weight after the attached-mark sum. The geometric thin predicate remains fixed
at the original inverse temperature when the energy coefficient is shifted. -/
def interfacePerturbedEnhancedGroupActivity (pattern : Group → Finset Tile)
    (energy : Group → ℝ) (thin : Group → Prop) (t κ a : ℝ) (g : Group) : ℝ :=
  Real.exp (κ * (pattern g).card - t * energy g +
    a * (if thin g then ((pattern g).card : ℝ) else 0))

/-- The enhancement allowed by the group budget is also within the absolute mark budget.
The only enlargement made here is dropping union and connectivity constraints on marks. -/
theorem interfacePerturbedTwoCopyMarkSum_le_of_enhancement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ (a : ℝ), a ≤ β / 8 →
      ∀ (w : Option U.family.Sector) (D : Finset (U.family.Plaquette w))
        (J₁ J₂ : Finset (U.family.Label w)),
        let attached (J : Finset (U.family.Label w)) :=
          (J.filter fun x => ∃ p ∈ D, p ∈ U.family.carrier w x).powerset
        let factor (x : U.family.Label w) := interfacePositiveMarkWeight U.family β w x *
          Real.exp (a * (U.family.mass w x : ℝ))
        (∑ M₁ ∈ attached J₁, ∑ M₂ ∈ attached J₂,
          (∏ x ∈ M₁, factor x) * (∏ x ∈ M₂, factor x)) ≤
          Real.exp (2 * C * Real.exp (-c * β) * D.card) := by
  obtain ⟨C, c, β₀, hC, hc, hb⟩ :=
    interfacePerturbedTwoCopyAttachedMarkSum_le U (1 / 8) (by norm_num)
  refine ⟨C, c, β₀, hC, hc, fun β hβ a ha w D J₁ J₂ => ?_⟩
  intro attached factor
  apply le_trans _ (hb β hβ w D J₁ J₂)
  apply Finset.sum_le_sum
  intro M₁ _
  apply Finset.sum_le_sum
  intro M₂ _
  have hn x : 0 ≤ interfacePositiveMarkWeight U.family β w x :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))
  have hprod (M : Finset (U.family.Label w)) :
      (∏ x ∈ M, factor x) ≤ ∏ x ∈ M, interfacePositiveMarkWeight U.family β w x *
        Real.exp (1 / 8 * β * (U.family.mass w x : ℝ)) := by
    apply Finset.prod_le_prod₀ (fun x _ => mul_nonneg (hn x) (Real.exp_nonneg _))
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hn x)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  exact mul_le_mul (hprod M₁) (hprod M₂)
    (Finset.prod_nonneg fun x _ => mul_nonneg (hn x) (Real.exp_nonneg _))
    (Finset.prod_nonneg fun x _ => mul_nonneg (hn x) (Real.exp_nonneg _))

/-- The energy and footprint cost of the attached marks can both be incorporated
in the single-group rates. This inequality keeps the original selection of thin groups. -/
theorem interfacePerturbedAbsorbAttachedMarks
    (pattern : Group → Finset Tile) (energy : Group → ℝ) (thin : Group → Prop)
    (S₁ S₂ : Finset Group) (β ε a γ : ℝ) (hγ : 0 ≤ γ) (anchors : ℕ)
    (hanchors : (anchors : ℝ) ≤
      (∑ g ∈ S₁, (2 * ((pattern g).card : ℝ) + energy g)) +
      (∑ g ∈ S₂, (2 * ((pattern g).card : ℝ) + energy g))) :
    ((∏ g ∈ S₁, interfacePerturbedEnhancedGroupActivity pattern energy thin (β - ε) (2 * ε) a g) *
      (∏ g ∈ S₂, interfacePerturbedEnhancedGroupActivity pattern energy thin (β - ε) (2 * ε) a g)) *
      Real.exp (γ * anchors) ≤
    (∏ g ∈ S₁, interfacePerturbedEnhancedGroupActivity pattern energy thin
      (β - ε - γ) (2 * ε + 2 * γ) a g) *
    (∏ g ∈ S₂, interfacePerturbedEnhancedGroupActivity pattern energy thin
      (β - ε - γ) (2 * ε + 2 * γ) a g) := by
  unfold interfacePerturbedEnhancedGroupActivity
  simp_rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he (S : Finset Group) :
      (∑ g ∈ S,
        ((2 * ε + 2 * γ) * ((pattern g).card : ℝ) - (β - ε - γ) * energy g +
          a * (if thin g then ((pattern g).card : ℝ) else 0))) =
      (∑ g ∈ S, (2 * ε * ((pattern g).card : ℝ) - (β - ε) * energy g +
          a * (if thin g then ((pattern g).card : ℝ) else 0))) +
      γ * ∑ g ∈ S, (2 * ((pattern g).card : ℝ) + energy g) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he S₁, he S₂]
  have h := mul_le_mul_of_nonneg_left hanchors hγ
  linarith only [h]

/-- Once the remaining enhanced group activity has a rooted bound, summing both copies gives
the required area exponent. Both copies can have different allowed group lists. -/
theorem interfacePerturbedTwoCopyGroupSum_le_of_rootBound
    (pattern : Group → Finset Tile) (allowed₁ allowed₂ : Finset Group) (union : Finset Tile)
    (activity : Group → ℝ) (ζ a : ℝ) (hζ : 0 ≤ ζ) (hw : ∀ g, 0 ≤ activity g)
    (hpattern : ∀ g ∈ allowed₁ ∪ allowed₂, (pattern g).Nonempty)
    (hroot : ∀ x, (∑ g ∈ (allowed₁ ∪ allowed₂).filter (fun g => x ∈ pattern g),
      activity g * Real.exp (-ζ * (pattern g).card)) ≤ a) :
    (∑ S₁ ∈ interfacePerturbedContainedFamilies pattern allowed₁ union,
      ∑ S₂ ∈ interfacePerturbedContainedFamilies pattern allowed₂ union,
        (∏ g ∈ S₁, activity g) * (∏ g ∈ S₂, activity g)) ≤
      Real.exp ((2 * ζ + 2 * a) * union.card) := by
  have hcopy (allowed : Finset Group) (hsub : allowed ⊆ allowed₁ ∪ allowed₂) :
      (∑ S ∈ interfacePerturbedContainedFamilies pattern allowed union,
        ∏ g ∈ S, activity g) ≤ Real.exp ((ζ + a) * union.card) :=
    interfacePerturbedContainedGroupSum_le_of_rootBound pattern allowed union activity ζ a hζ hw
      (fun g hg => hpattern g (hsub hg)) (fun x =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
          (fun g _ _ => mul_nonneg (hw g) (Real.exp_nonneg _))).trans (hroot x))
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  refine (mul_le_mul
    (hcopy allowed₁ fun g hg => Finset.mem_union_left _ hg)
    (hcopy allowed₂ fun g hg => Finset.mem_union_right _ hg)
    (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun g _ => hw g)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end

end TiltedIsing.Impl.Interface
