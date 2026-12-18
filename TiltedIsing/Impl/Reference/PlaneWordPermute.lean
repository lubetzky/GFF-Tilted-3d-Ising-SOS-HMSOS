-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRelabel
public import TiltedIsing.Impl.Reference.C3NativeRoutedShell
import Mathlib.Tactic

/-! # Permuting the slots inside the words of an occurrence family

Step (b4-datum). A lattice datum lists the slots of each incoming word in the original
order of the word, whereas a plane word is read in the order of its own slots. The two orders
differ by a permutation of the positions inside every word. We define the family with the words
reordered, prove that it keeps the owners and changes the Wick sign by the product of the signs of
the reorderings, and show that the lattice routed integral of the reordered family is the routed
integral of the original family with the leaves read in the reordered order. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference GMT20Parameters

section

variable {r N : ℕ}

/-- The occurrence family with the slots of each word reordered by `π`. -/
@[expose] noncomputable def permuteWords (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) : GaussianOccurrenceFamily (Fin (r + 1)) N where
  words v := List.ofFn (fun k : Fin (a.words v).length => (a.words v).get (π v k))
  owner := a.owner
  support v s hs := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    exact a.support v _ (List.get_mem _ _)
  partition := by
    refine List.Perm.trans ?_ a.partition
    refine List.Perm.flatten_congr ?_
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro v _
    have h := Equiv.Perm.ofFn_comp_perm (π v) (fun k => (a.words v).get k)
    simpa [Function.comp_def, List.ofFn_get] using h

theorem permuteWords_length (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) (v : Fin (r + 1)) :
    ((permuteWords a π).words v).length = (a.words v).length := by
  simp [permuteWords]

theorem permuteWords_get (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) (v : Fin (r + 1))
    (k : Fin ((permuteWords a π).words v).length) :
    ((permuteWords a π).words v).get k =
      (a.words v).get (π v (Fin.cast (permuteWords_length a π v) k)) := by
  exact List.get_ofFn (fun k : Fin (a.words v).length => (a.words v).get (π v k)) k

/-- The permutation of the slots that moves each slot inside its word as `π` does. -/
@[expose] noncomputable def wordPerm (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) : Equiv.Perm (Fin N) :=
  (a.wordSlotsEquiv.symm.trans ((Equiv.sigmaCongrRight π).trans a.wordSlotsEquiv)).symm

theorem wordPerm_symm_get (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) (v : Fin (r + 1)) (k : Fin (a.words v).length) :
    (wordPerm a π).symm ((a.words v).get k) = (a.words v).get (π v k) := by
  unfold wordPerm
  rw [Equiv.symm_symm]
  have : a.wordSlotsEquiv.symm ((a.words v).get k) = ⟨v, k⟩ :=
    a.wordSlotsEquiv.symm_apply_eq.mpr rfl
  simp only [Equiv.trans_apply, this, Equiv.sigmaCongrRight_apply]
  rfl

theorem permuteWords_eq_relabel (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) :
    permuteWords a π = firstTreeOccurrenceRelabel a (wordPerm a π) := by
  have hw : ∀ v, (permuteWords a π).words v = (firstTreeOccurrenceRelabel a (wordPerm a π)).words v := by
    intro v
    change List.ofFn (fun k : Fin (a.words v).length => (a.words v).get (π v k)) =
      (a.words v).map (wordPerm a π).symm
    apply List.ext_get
    · simp
    · intro n h1 h2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      have := wordPerm_symm_get a π v ⟨n, by simpa using h1⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
  have ho : (permuteWords a π).owner = (firstTreeOccurrenceRelabel a (wordPerm a π)).owner := by
    funext s
    obtain ⟨⟨v, k⟩, hk⟩ := a.wordSlotsEquiv.surjective s
    have hk' : (a.words v).get k = s := hk
    subst hk'
    change a.owner ((a.words v).get k) = a.owner (wordPerm a π ((a.words v).get k))
    have h2 : wordPerm a π ((a.words v).get k) = (a.words v).get ((π v).symm k) := by
      rw [Equiv.apply_eq_iff_eq_symm_apply, wordPerm_symm_get]
      simp
    rw [h2, a.support v _ (List.get_mem _ _), a.support v _ (List.get_mem _ _)]
  cases hp : permuteWords a π with
  | mk w₂ o₂ s₂ p₂ =>
    cases hq : firstTreeOccurrenceRelabel a (wordPerm a π) with
    | mk w₃ o₃ s₃ p₃ =>
      have e1 : w₂ = w₃ := by
        funext v
        have := hw v
        rw [hp, hq] at this
        exact this
      have e2 : o₂ = o₃ := by
        have := ho
        rw [hp, hq] at this
        exact this
      subst e1; subst e2
      rfl

/-- Reordering the slots inside the words changes the Wick sign by the sign of the reordering. -/
theorem permuteWords_wickSign {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (π : ∀ v, Equiv.Perm (Fin (a.words v).length)) :
    (permuteWords a π).wickSign = (Equiv.Perm.sign (wordPerm a π) : ℂ) * a.wickSign := by
  rw [permuteWords_eq_relabel, jetKernelTree_wickSign_relabel]

/-- The lattice center charges do not depend on the order inside the words. -/
theorem wickCenterCharges_permuteWords {q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (σ : Equiv.Perm (Fin q))
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (v : Fin (r + 1)) :
    (permuteWords A π).wickCenterCharges σ p w α u v = A.wickCenterCharges σ p w α u v := by
  unfold GaussianOccurrenceFamily.wickCenterCharges
  have hsum : ∀ b : Fin (q + q + n) → Fin 4,
      jetWordMomentum p (fun j : Fin ((permuteWords A π).words v).length =>
        (b (((permuteWords A π).words v).get j), JetMultiIndex.zero)) =
      jetWordMomentum p (fun j : Fin (A.words v).length =>
        (b ((A.words v).get j), JetMultiIndex.zero)) := by
    intro b
    unfold jetWordMomentum
    refine Fintype.sum_equiv ((finCongr (permuteWords_length A π v)).trans (π v)) _ _ (fun j => ?_)
    beta_reduce
    rw [permuteWords_get]
    rfl
  dsimp only
  rw [hsum]
  rfl

/-- The reordering of the positions `0, …, d v + 1` of the words induced by `π`. -/
@[expose] def wordPosPerm {A : GaussianOccurrenceFamily (Fin (r + 1)) N}
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (d : Fin (r + 1) → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2) (v : Fin (r + 1)) : Equiv.Perm (Fin (d v + 2)) :=
  (finCongr (hd v)).symm.trans ((π v).trans (finCongr (hd v)))

theorem routedSlotsEquiv_permuteWords (A : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (d : Fin (r + 1) → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2)
    (hd' : ∀ v, ((permuteWords A π).words v).length = d v + 2) (v : Fin (r + 1))
    (i : Fin (d v + 2)) :
    (permuteWords A π).routedSlotsEquiv d hd' ⟨v, i⟩ =
      A.routedSlotsEquiv d hd ⟨v, wordPosPerm π d hd v i⟩ := by
  unfold GaussianOccurrenceFamily.routedSlotsEquiv GaussianOccurrenceFamily.wordSlotsEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.ofBijective_apply]
  rw [permuteWords_get]
  rfl

/-- The lattice routed integral of the family with reordered words is the routed integral of the
original family with the leaves read in the reordered order. -/
theorem nativeWickRoutedIntegral_permuteWords
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (σ : Equiv.Perm (Fin q))
    (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (d : Fin (r + 1) → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (hd' : ∀ v, ((permuteWords A π).words v).length = d v + 2)
    (F : (v : Fin (r + 1)) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin (r + 1)) → (Fin (d v + 2) → Fin 4) → Prop) :
    packet7C3NativeWickRoutedIntegral D z j (permuteWords A π) σ w α u d hd' F mask =
      packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β ℓ => F v (β ∘ wordPosPerm π d hd v) (ℓ ∘ wordPosPerm π d hd v))
        (fun v β => mask v (β ∘ wordPosPerm π d hd v)) := by
  have hdn : jetKernelOneStepDatumNormalization (permuteWords A π) =
      jetKernelOneStepDatumNormalization A := by
    simp [jetKernelOneStepDatumNormalization, permuteWords_length]
  have hc : (permuteWords A π).wickCenterCharges σ D.shell.p w α u =
      A.wickCenterCharges σ D.shell.p w α u :=
    funext (wickCenterCharges_permuteWords A π σ D.shell.p w α u)
  have hs : ∀ (x : Fin (r + 1)) (i : Fin (d x + 2)),
      (permuteWords A π).routedSlotsEquiv d hd' ⟨x, i⟩ =
        A.routedSlotsEquiv d hd ⟨x, wordPosPerm π d hd x i⟩ :=
    fun x i => routedSlotsEquiv_permuteWords A π d hd hd' x i
  unfold packet7C3NativeWickRoutedIntegral
  simp only [hs, hdn]
  rw [hc]
  rfl

end

end TiltedIsing.Impl.Reference.Packet7R1
