-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesGasDecoration

@[expose] public section
namespace TiltedIsing.Impl.Sos.EnlargedGas
open Set
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α δ : Type*} [DecidableEq α] [DecidableEq δ]

/-- Index actual independent blocks by their distinct selected-pattern unions. -/
def patternDecorationEquiv (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty) :
    PatternDecoration base Q ≃ {C : Finset (Finset α) // IsDecoration base Q C} :=
  Equiv.ofBijective (fun d => ⟨patternDecorationBlocks base Q d, patternDecorationBlocks_spec base Q d⟩)
    ⟨fun _ _ he => patternDecorationBlocks_injective base Q (congrArg Subtype.val he), by
      intro C
      obtain ⟨d, hd⟩ := patternDecorationBlocks_surjective base Q hne C.1 C.2
      exact ⟨d, Subtype.ext hd⟩⟩

/-- The finite compatible atom family and its independently decorated enlarged groups. -/
def gasEquiv (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty)
    (hsub : ∀ a, base a ⊆ Q a) :
    {F : Finset α // Compatible base F} ≃ PatternDecoration base Q :=
  (componentEquiv base Q hne hsub).trans (patternDecorationEquiv base Q hne).symm

theorem gasEquiv_blocks (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty)
    (hsub : ∀ a, base a ⊆ Q a) (F : {F : Finset α // Compatible base F}) :
    patternDecorationBlocks base Q (gasEquiv base Q hne hsub F) = mixedComponents Q F.1 :=
  congrArg Subtype.val ((patternDecorationEquiv base Q hne).apply_symm_apply
    (componentEquiv base Q hne hsub F))

theorem patternDecoration_weight (base Q : α → Finset δ) (w : α → ENNReal)
    (d : PatternDecoration base Q) :
    (∏ B ∈ patternDecorationBlocks base Q d, ∏ a ∈ B, w a) =
      ∏ P : d.1.1, ∏ a ∈ (d.2 P).1, w a := by
  unfold patternDecorationBlocks
  rw [Finset.prod_image (f := fun B : Finset α => ∏ a ∈ B, w a)]
  · rfl
  · intro P _ R _ he
    apply Subtype.ext
    have hp := congrArg (mixedFamilyPattern Q) he
    simpa only [patternDecoration_familyPattern] using hp

/-- Product weights are preserved by the explicit regrouping equivalence. -/
theorem gasEquiv_weight (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty)
    (hsub : ∀ a, base a ⊆ Q a) (w : α → ENNReal)
    (F : {F : Finset α // Compatible base F}) :
    (∏ a ∈ F.1, w a) =
      ∏ P : (gasEquiv base Q hne hsub F).1.1,
        ∏ a ∈ ((gasEquiv base Q hne hsub F).2 P).1, w a := by
  rw [← patternDecoration_weight, gasEquiv_blocks]
  exact overlapPartition_weight Q w F.1 (mixedComponents Q F.1) (mixedComponents_isOverlapPartition Q F.1)

/-- Coefficient with every actual connected atom family already summed (§3.2.5 [`sec:sos-mixed-coefficients`]). -/
def coefficient (base Q : α → Finset δ) (w : α → ENNReal) (P : Finset δ) : ENNReal :=
  ∑' B : SummandFiber base Q P, ∏ a ∈ B.1, w a

/-- The coefficient can be summed on the compatible-family carrier before its connected
and union tests are imposed. -/
theorem coefficient_eq_compatible_tsum (base Q : α → Finset δ) (w : α → ENNReal)
    (P : Finset δ) :
    coefficient base Q w P =
      ∑' F : {F : Finset α // Compatible base F},
        if F.1.Nonempty ∧ ((overlapGraph Q).induce (F.1 : Set α)).Connected ∧
          mixedFamilyPattern Q F.1 = P then ∏ a ∈ F.1, w a else 0 := by
  let A : Set {F : Finset α // Compatible base F} :=
    {F | F.1.Nonempty ∧ ((overlapGraph Q).induce (F.1 : Set α)).Connected ∧
      mixedFamilyPattern Q F.1 = P}
  let e : SummandFiber base Q P ≃ A :=
    { toFun B := ⟨⟨B.1, B.2.1.2.1⟩, B.2.1.1, B.2.1.2.2, B.2.2⟩
      invFun F := ⟨F.1.1, ⟨F.2.1, F.1.2, F.2.2.1⟩, F.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold coefficient
  calc
    _ = ∑' F : A, ∏ a ∈ F.1.1, w a := e.tsum_eq _
    _ = _ := by
      simpa only [A, Set.indicator, Set.mem_setOf_eq] using
        tsum_subtype A (fun F => ∏ a ∈ F.1, w a)

/-- Exact gas identity after enlargement. Reindexing is by actual finite atom families;
no host history, ordering, or arbitrary decomposition is counted twice (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem gasSum_eq_patternSum (base Q : α → Finset δ) (hne : ∀ a, (Q a).Nonempty)
    (hsub : ∀ a, base a ⊆ Q a) (w : α → ENNReal) :
    (∑' F : {F : Finset α // Compatible base F}, ∏ a ∈ F.1, w a) =
      ∑' G : PatternCollection δ, ∏ P ∈ G.1, coefficient base Q w P := by
  let e := gasEquiv base Q hne hsub
  calc
    _ = ∑' d : PatternDecoration base Q, ∏ P : d.1.1, ∏ a ∈ (d.2 P).1, w a := by
      rw [← e.tsum_eq]
      exact tsum_congr (gasEquiv_weight base Q hne hsub w)
    _ = ∑' G : PatternCollection δ,
        ∑' f : ∀ P : G.1, SummandFiber base Q P.1,
          ∏ P : G.1, ∏ a ∈ (f P).1, w a := ENNReal.tsum_sigma' _
    _ = _ := by
      apply tsum_congr
      intro G
      exact (sosBudget_tsum_pi_prod (fun P : G.1 => SummandFiber base Q P.1)
        (fun (P : G.1) (B : SummandFiber base Q P.1) => ∏ a ∈ B.1, w a)).trans
        (Finset.prod_coe_sort G.1 (coefficient base Q w))

end
end TiltedIsing.Impl.Sos.EnlargedGas
end
