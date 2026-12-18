-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedOutput
import Mathlib.Tactic

/-! # Absolute mass of the pinned lift fibers -/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Quotient coordinates of a complete pinned word, in retained-label,
retained-relative-position and internal-occurrence order. -/
abbrev FiniteVolumeBBFQuotientCoordinates
    (Γ : AddSubgroup (ℤ × ℤ)) (L : Type*) (m n : ℕ) :=
  (Fin (n + 2) → L) × (Fin (n + 1) → Q[Γ]) × (Fin m → L × Q[Γ])

/-- Complete pinned words on the lattice. -/
abbrev FiniteVolumeBBFAnchoredLifts (L : Type*) (m n : ℕ) :=
  {v : Fin (m + (n + 2)) → L × (ℤ × ℤ) // (v (Fin.natAdd m 0)).2 = 0}

/-- Read the finite quotient coordinates of a lattice lift with one
retained occurrence anchored at zero. -/
@[expose] def finiteVolumeBBFQuotientCoordinates
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {m n : ℕ}
    (v : FiniteVolumeBBFAnchoredLifts L m n) : FiniteVolumeBBFQuotientCoordinates Γ L m n :=
  (fun j => (v.val (Fin.natAdd m j)).1,
    fun j => (v.val (Fin.natAdd m j.succ)).2,
    fun j => ((v.val (Fin.castAdd (n + 2) j)).1, (v.val (Fin.castAdd (n + 2) j)).2))

/-- Projection to a quotient word is equivalent to the three coordinate equalities. -/
theorem finiteVolumeBBFQuotientCoordinates_eq_iff
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {m n : ℕ}
    (i : FiniteVolumeBBFQuotientCoordinates Γ L m n)
    (v : FiniteVolumeBBFAnchoredLifts L m n) :
    finiteVolumeBBFQuotientCoordinates Γ v = i ↔
      (fun l : L × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))) ∘ v.val =
        Fin.append i.2.2 (fun j => (i.1 j, Fin.cons (α := fun _ => Q[Γ]) 0 (i.2.1) j)) := by
  constructor
  · intro hi
    have hα := congrArg Prod.fst hi
    have hx := congrArg (fun t : FiniteVolumeBBFQuotientCoordinates Γ L m n => t.2.1) hi
    have hz := congrArg (fun t : FiniteVolumeBBFQuotientCoordinates Γ L m n => t.2.2) hi
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact congrFun hz k
    · rw [Fin.append_right]
      apply Prod.ext (congrFun hα k)
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa only [Function.comp_apply, Fin.cons_zero, v.property, QuotientAddGroup.mk_zero]
      · exact congrFun hx j
  · intro h
    apply Prod.ext
    · funext j
      have hj := congrFun h (Fin.natAdd m j)
      simpa only [finiteVolumeBBFQuotientCoordinates, Fin.append_right, Function.comp_apply]
        using congrArg Prod.fst hj
    · apply Prod.ext
      · funext j
        have hj := congrFun h (Fin.natAdd m j.succ)
        simpa only [finiteVolumeBBFQuotientCoordinates, Fin.append_right, Fin.cons_succ,
          Function.comp_apply] using congrArg Prod.snd hj
      · funext j
        simpa only [finiteVolumeBBFQuotientCoordinates, Fin.append_left, Function.comp_apply]
          using congrFun h (Fin.castAdd (n + 2) j)

/-- The complete lift is determined by a quotient word and a point in
its fiber. Both directions preserve the underlying lattice word. -/
@[expose] def finiteVolumeBBFPinnedFiberEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {m n : ℕ} :
    (Σ i : FiniteVolumeBBFQuotientCoordinates Γ L m n,
      FiniteVolumeBBFWordFiber Γ i.2.2 i.1 (Fin.cons 0 i.2.1) 0) ≃
      FiniteVolumeBBFAnchoredLifts L m n :=
  (Equiv.sigmaCongrRight (fun i =>
      (Equiv.subtypeEquivRight (finiteVolumeBBFQuotientCoordinates_eq_iff Γ i)).symm)).trans
    (Equiv.sigmaFiberEquiv (finiteVolumeBBFQuotientCoordinates Γ))

/-- Summable lift mass decomposes over the finite external and
internal quotient coordinates. -/
theorem finiteVolumeBBF_tsum_pinned_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {m n : ℕ}
    (S : FiniteVolumeBBFAnchoredLifts L m n → ℝ) (hS : Summable S) :
    let I := FiniteVolumeBBFQuotientCoordinates Γ L m n
    let X (i : I) := FiniteVolumeBBFWordFiber Γ i.2.2 i.1 (Fin.cons 0 i.2.1) 0
    (∀ i, Summable (fun v : X i => S v.val)) ∧
      (∑ i : I, ∑' v : X i, S v.val) = ∑' v, S v := by
  intro I X
  let e := finiteVolumeBBFPinnedFiberEquiv Γ (L := L) (m := m) (n := n)
  let f (q : Σ i, X i) := S q.2.val
  have hf : Summable f := e.summable_iff.mpr hS
  have hrow (i : I) : Summable (fun v : X i => S v.val) := by
    have hj : Function.Injective (Sigma.mk i : X i → Σ j, X j) := by
      intro u v huv
      cases huv
      rfl
    exact hf.comp_injective hj
  refine ⟨hrow, ?_⟩
  calc
    _ = ∑' i : I, ∑' v : X i, S v.val := (tsum_fintype _).symm
    _ = ∑' q, f q := (hf.tsum_sigma' hrow).symm
    _ = _ := e.tsum_eq S

end TiltedIsing.Impl.RG
