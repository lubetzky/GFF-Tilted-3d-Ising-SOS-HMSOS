-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCycleTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import TiltedIsing.Impl.RG.ReferenceDensityCycleTraceReindex
import Mathlib.Tactic

/-! # General-lattice single-loop trace -/

public section

open Classical
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem lattice_cycle_offsets_difference_constant
    {A K : Type*} [Finite A] [AddCommGroup K] (σ : Equiv.Perm A)
    (hσ : ∀ i j, σ.SameCycle i j) (b o : A → K)
    (h : ∀ i, b i - b (σ i) = o i - o (σ i)) (a i : A) :
    b i - o i = b a - o a := by
  have step j : b (σ j) - o (σ j) = b j - o j := by
    calc
      b (σ j) - o (σ j) = (b j - o j) - (b j - b (σ j)) +
        (o j - o (σ j)) := by abel
      _ = b j - o j := by rw [h, sub_add_cancel]
  obtain ⟨n, hn, rfl⟩ := (hσ a i).exists_pow_eq'
  clear hn
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih]

/-- For one cyclic order and any solution of the offset equations, all
admissible configurations are common translates of that solution. -/
private noncomputable def latticeCycleTraceLabelEquiv
    {A K : Type*} [Finite A] [AddCommGroup K] (S : Set K)
    (σ : Equiv.Perm A) (hσ : ∀ i j, σ.SameCycle i j)
    (p o : A → K) (ho : ∀ i, o i - o (σ i) = p i) (a : A) :
    {b : A → S // ∀ i, (b i).val - (b (σ i)).val = p i} ≃
      {k : K // ∀ i, k + o i ∈ S} := by
  have htranslate (b : {b : A → S // ∀ i, (b i).val - (b (σ i)).val = p i}) (i : A) :
      (b.val a).val - o a + o i = (b.val i).val := by
    rw [← lattice_cycle_offsets_difference_constant σ hσ (fun j => (b.val j).val) o
      (fun j => (b.property j).trans (ho j).symm) a i, sub_add_cancel]
  exact {
    toFun := fun b => ⟨(b.val a).val - o a, fun i => (htranslate b i).symm ▸ (b.val i).property⟩
    invFun := fun k => ⟨fun i => ⟨k.val + o i, k.property i⟩, fun i => by
      rw [add_sub_add_left_eq_sub, ho]⟩
    left_inv := fun b => Subtype.ext (funext fun i => Subtype.ext (htranslate b i))
    right_inv := fun k => Subtype.ext (add_sub_cancel_right k.val (o a)) }

/-- Summing the retained labels of a chiral cycle leaves a single shifted
loop trace. A shifted label outside the retained carrier gives a zero raw
multiplier, so the trace can be taken over the full antiperiodic lattice. -/
theorem referenceLatticeCycleTrace_eq_singleLoop_of_offsets
    {A : Type*} [Fintype A] [DecidableEq A]
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (σ : Equiv.Perm A) (hσ : ∀ i j, σ.SameCycle i j)
    (p o : A → ℤ × ℤ) (ho : ∀ i, o i - o (σ i) = p i) (a : A) :
    (∑ b : A → ReferenceLatticeRetainedMode χ B hB N,
      if ∀ i, (b i).val - (b (σ i)).val = p i then
        ∏ i, referenceLatticePropagatorMultiplier χ B hB N ω (b i)
      else 0) =
      ∑' k : ℤ × ℤ, ∏ i, referenceLatticeRawPropagatorMultiplier χ B N ω (k + o i) := by
  let S := referenceLatticeRetainedModeSet χ B N
  let t : Set (ℤ × ℤ) := {k | ∀ i, k + o i ∈ S}
  let e := latticeCycleTraceLabelEquiv S σ hσ p o ho a
  have ht : t.Finite := (referenceLatticeRetainedModeSet_finite χ B hB N).preimage
    (Equiv.addRight (o a)).injective.injOn |>.subset (fun _ hk => hk a)
  let I := fun k : ℤ × ℤ => ∏ i, referenceLatticeRawPropagatorMultiplier χ B N ω (k + o i)
  have hzero (k : ℤ × ℤ) (hk : k ∉ t) : I k = 0 := by
    have hbad : ∃ i, k + o i ∉ S := not_forall.mp hk
    obtain ⟨i, hi⟩ := hbad
    have hz : referenceLatticeCutoffMultiplier χ B N (k + o i) = 0 := not_not.mp hi
    exact Finset.prod_eq_zero (f := fun j =>
      referenceLatticeRawPropagatorMultiplier χ B N ω (k + o j)) (Finset.mem_univ i)
      (by simp [referenceLatticeRawPropagatorMultiplier, hz])
  rw [tsum_eq_sum (s := ht.toFinset) (by simpa only [Set.Finite.mem_toFinset] using hzero)]
  rw [← Finset.sum_filter]
  let C : (A → ReferenceLatticeRetainedMode χ B hB N) → Prop :=
    fun b => ∀ i, (b i).val - (b (σ i)).val = p i
  letI : Fintype (Subtype C) := Fintype.ofFinite _
  rw [Finset.sum_subtype (p := C) _ (by intro b; simp [C])]
  letI : Fintype t := ht.fintype
  refine Eq.trans ?_ (Finset.sum_subtype (p := (· ∈ t)) (F := ht.fintype) _ (fun _ => ht.mem_toFinset) I).symm
  let e' : Subtype C ≃ t := e
  apply Fintype.sum_equiv e'
  intro b
  apply Finset.prod_congr rfl
  intro i _
  have hi := congrArg (fun v => (v.val i).val) (e.left_inv b)
  change (e' b).val + o i = (b.val i).val at hi
  rw [hi]
  rfl

end TiltedIsing.Impl.RG
