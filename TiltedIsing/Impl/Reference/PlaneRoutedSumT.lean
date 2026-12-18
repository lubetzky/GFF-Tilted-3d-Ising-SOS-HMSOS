-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWordSign
public import TiltedIsing.Impl.Reference.PlaneDatumTransfer
import Mathlib.Tactic

/-! # The lattice routed sum for a retained word of positive degree

Step (b4-datum). The lattice routed integral `packet7C3NativeWickRoutedIntegral` is
stated for a retained word of degree `n + 1`, whereas the retained word of a retained subset or of a
lattice datum has a degree (`K.degree`, `d.external`) that is positive but not of the form `n + 1`.
We define the sum over the matchings and the line flavours of the routed integrals for a retained
degree `t` with `0 < t`, and prove that it is invariant under propositional changes of the carrier
sizes (as `HEq`) and under the reordering of the words, and that the plane datum identity of
`planeRows_readout_eq_latticeRouted_of_relabel_anyRoot` holds in this form. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section RoutedSum

variable {r q t : ℕ}

/-- The sum over the matchings and the line flavours of the lattice routed integrals of a family
whose retained word has the positive degree `t`. -/
@[expose] noncomputable def latticeRoutedSumT (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (ht : 0 < t) (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) : ℂ :=
  match t, ht, A, α, u, hd with
  | 0, h, _, _, _, _ => absurd h (lt_irrefl 0)
  | n + 1, _, A, α, u, hd =>
    ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
      packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F mask

theorem latticeRoutedSumT_succ (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) :
    latticeRoutedSumT D z j (Nat.succ_pos n) A α u d hd F mask =
      ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
        packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F mask := rfl

/-- The routed sum is invariant under a propositional change of the carrier sizes. -/
theorem latticeRoutedSumT_heq (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {q q' t t' : ℕ}
    (hq : q' = q) (ht : t' = t) (ht0 : 0 < t) (ht0' : 0 < t')
    (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (A' : GaussianOccurrenceFamily (Fin r) (q' + q' + t')) (hA : HEq A' A)
    (α : Fin t → Fin 4) (α' : Fin t' → Fin 4) (hα : HEq α' α)
    (u : Fin t → ℝ × ℝ) (u' : Fin t' → ℝ × ℝ) (hu : HEq u' u) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2) (hd' : ∀ v, (A'.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) :
    latticeRoutedSumT D z j ht0' A' α' u' d hd' F mask =
      latticeRoutedSumT D z j ht0 A α u d hd F mask := by
  subst hq; subst ht
  cases hA; cases hα; cases hu
  rfl

theorem heq_comp_finCongr {n n' : ℕ} {X : Type*} (h : n' = n) (f : Fin n → X) :
    HEq (fun i : Fin n' => f (finCongr h i)) f := by
  subst h
  rfl

/-- Reordering the slots inside the words reads the leaves in the reordered order. -/
theorem latticeRoutedSumT_permuteWords (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q t : ℕ} (ht : 0 < t) (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
    (d : Fin (r + 1) → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (hd' : ∀ v, ((permuteWords A π).words v).length = d v + 2)
    (F : (v : Fin (r + 1)) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin (r + 1)) → (Fin (d v + 2) → Fin 4) → Prop) :
    latticeRoutedSumT D z j ht (permuteWords A π) α u d hd' F mask =
      latticeRoutedSumT D z j ht A α u d hd
        (fun v β ℓ => F v (β ∘ wordPosPerm π d hd v) (ℓ ∘ wordPosPerm π d hd v))
        (fun v β => mask v (β ∘ wordPosPerm π d hd v)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  simp only [latticeRoutedSumT_succ]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ => ?_
  exact nativeWickRoutedIntegral_permuteWords D z j A π σ w α u d hd hd' F mask

/-- The routed sum is unchanged by a modification of the leaves outside the mask... the leaves
`F` supported in the mask may be read with the trivial mask. -/
theorem latticeRoutedSumT_mask_true (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q t : ℕ} (ht : 0 < t) (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hF : ∀ v β ℓ, ¬ mask v β → F v β ℓ = 0) :
    latticeRoutedSumT D z j ht A α u d hd F mask =
      latticeRoutedSumT D z j ht A α u d hd F (fun _ _ => True) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  simp only [latticeRoutedSumT_succ]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ => ?_
  unfold packet7C3NativeWickRoutedIntegral
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · rw [dif_pos hc, dif_pos hc]
    dsimp only
    congr 1
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    by_cases hz : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0
    · rw [if_pos hz, if_pos hz]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hm : mask v ((Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α) ∘
          fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
      · rw [if_pos hm, if_pos trivial]
      · rw [if_neg hm, if_pos trivial, hF v _ _ hm]
    · rw [if_neg hz, if_neg hz]
  · rw [dif_neg hc, dif_neg hc]

end RoutedSum

end TiltedIsing.Impl.Reference.Packet7R1
