-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Occupation moments determine a finite-window functional

The finite-window passage in the proof of Lemma 4.2 [`lem:pattern-algebra`] works also for complex signed
functionals, as needed for an auxiliary Berezin completion. Positivity is not used.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

/-- The product of occupation indicators for the selected edges `S`. -/
def occupationMonomial {ι : Type*} [DecidableEq ι] (S T : Finset ι) : ℂ :=
  if S ⊆ T then 1 else 0

/-- A finite incidence (zeta) transform is injective, proved by descending cardinality. -/
theorem occupationMoment_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℂ)
    (ha : ∀ S, (∑ T : Finset ι, if S ⊆ T then a T else 0) = 0) : ∀ S, a S = 0 := by
  have h : ∀ k : ℕ, ∀ S : Finset ι, Fintype.card ι - S.card = k → a S = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hk
      have hs := ha S
      rw [Finset.sum_eq_single S] at hs
      · simpa using hs
      · intro T _ hTS
        by_cases hST : S ⊆ T
        · have hc : S.card < T.card := Finset.card_lt_card ⟨hST, fun he => hTS (Finset.Subset.antisymm he hST)⟩
          have hle := Finset.card_le_univ T
          have hlt : Fintype.card ι - T.card < k := by omega
          simp [hST, ih _ hlt T rfl]
        · simp [hST]
      · simp
  exact fun S => h _ S rfl

/-- Equality on products of occupation indicators implies equality of all finite-window
expectations, including the pattern/source observable. -/
theorem occupationMoments_determine_linearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L₁ L₂ : (Finset ι → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ S, L₁ (occupationMonomial S) = L₂ (occupationMonomial S)) : L₁ = L₂ := by
  let L := L₁ - L₂
  have hz : ∀ S, L (occupationMonomial S) = 0 := by
    intro S
    simp [L, h S]
  have hdecomp (S : Finset ι) : occupationMonomial S =
      ∑ T : Finset ι, if S ⊆ T then Pi.single T (1 : ℂ) else 0 := by
    ext U
    simp only [occupationMonomial, Pi.single_apply, Finset.sum_apply, ite_apply,
      Pi.zero_apply]
    rw [Finset.sum_eq_single U]
    · simp
    · intro T _ hTU
      simp [Ne.symm hTU]
    · simp
  have ha : ∀ S, (∑ T : Finset ι,
      if S ⊆ T then L (Pi.single T (1 : ℂ)) else 0) = 0 := by
    intro S
    have hh := hz S
    rw [hdecomp, map_sum] at hh
    simpa only [apply_ite L, map_zero] using hh
  have hall := occupationMoment_injective (fun T => L (Pi.single T (1 : ℂ))) ha
  apply (Pi.basisFun ℂ (Finset ι)).ext
  intro T
  have ht := hall T
  simpa [L, sub_eq_zero] using ht

end TiltedIsing.Impl.Dimers
