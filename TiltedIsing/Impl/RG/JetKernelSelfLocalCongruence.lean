-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-!
# Local perturbations of a contracted one-input kernel

Used in the flow bounds. The coefficient comparison
below precedes infinite summation and absolute values. It only compares
coefficients outside the local output sector, so no interchange of
conditionally convergent sums is used.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The only possible nonconstant output of a contracted local endpoint. -/
@[expose] def jetSelfLocalWord {n : ℕ} (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) : Prop :=
  n = 2 ∧ jetWordOrder a = 0 ∧ ∀ i j, x i = x j

/-- The local output condition is independent of the occurrence ordering. -/
theorem jetSelfLocalWord_comp {n : ℕ} (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    jetSelfLocalWord (a ∘ π) (x ∘ π) ↔ jetSelfLocalWord a x := by
  simp only [jetSelfLocalWord, jetWordOrder_comp]
  constructor
  · rintro ⟨hn, hm, hx⟩
    exact ⟨hn, hm, fun i j => by simpa using hx (π.symm i) (π.symm j)⟩
  · rintro ⟨hn, hm, hx⟩
    exact ⟨hn, hm, fun i j => hx (π i) (π j)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero local input at selected occurrences already forces the
local quadratic output condition, before evaluating the covariance. -/
theorem jetCanonicalSelf_local_input_support
    {p : Fin 2 → ℝ × ℝ} (z : JetKernelOneStepCanonicalSelfIndex)
    (s : ℝ) (l : JetLocalCoefficients)
    (a : Fin z.datum.external → JetLeg) (x : Fin z.datum.external → ℤ × ℤ)
    (y : Fin (z.datum.pairs + z.datum.pairs) → JetLeg × (ℤ × ℤ))
    (hh : (JetKernel.localize p s l).value (z.datum.family.words 0).length
      (fun j => (jetKernelOneStepOccurrences y a x ((z.datum.family.words 0).get j)).1)
      (fun j => (jetKernelOneStepOccurrences y a x ((z.datum.family.words 0).get j)).2) ≠ 0) :
    jetSelfLocalWord a x := by
  have hlen : (z.datum.family.words 0).length =
      z.datum.pairs + z.datum.pairs + z.datum.external :=
    jetKernelOneStep_single_word_length z.datum.family
  have hd := JetKernel.localize_degree_jets p s l _ _ _ hh
  have hp := z.pairs_pos
  have hn : 2 ≤ z.datum.external := z.datum.nonconstant
  have hfour : (z.datum.family.words 0).length = 4 := by omega
  have hout : z.datum.external = 2 := by omega
  have hslot (i : Fin z.datum.external) : ∃ j : Fin (z.datum.family.words 0).length,
      (z.datum.family.words 0).get j = Fin.natAdd (z.datum.pairs + z.datum.pairs) i := by
    have hmem (t : Fin (z.datum.pairs + z.datum.pairs + z.datum.external)) : t ∈ z.datum.family.words 0 := by
      obtain ⟨j, hj⟩ := z.datum.family.exists_word_slot t
      have ht := List.get_mem (z.datum.family.words (z.datum.family.owner t)) j
      rw [hj] at ht
      simpa only [show z.datum.family.owner t = 0 from Subsingleton.elim _ _] using ht
    exact List.mem_iff_get.mp (hmem (Fin.natAdd (z.datum.pairs + z.datum.pairs) i))
  have hj (i : Fin z.datum.external) : (a i).2 = JetMultiIndex.zero := by
    obtain ⟨j, hj⟩ := hslot i
    have ht := hd.2 hfour j
    rw [hj] at ht
    simpa only [jetKernelOneStepOccurrences, Fin.append_right] using ht
  refine ⟨hout, ?_, ?_⟩
  · simp [jetWordOrder, hj, JetMultiIndex.order, JetMultiIndex.zero]
  · intro i j
    obtain ⟨ki, hi⟩ := hslot i
    obtain ⟨kj, hj⟩ := hslot j
    by_contra hx
    apply hh
    apply JetKernel.localize_isOnsite p s l
    intro he
    apply hx
    have ht := he ki kj
    simpa only [hi, hj, jetKernelOneStepOccurrences, Fin.append_right] using ht

set_option backward.isDefEq.respectTransparency false in
/-- Adding a local endpoint does not change the ordered selected self
coefficient outside the local quadratic output sector. -/
theorem jetCanonicalSelf_ordered_add_local
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients)
    (I : JetKernel p) (a : Fin z.datum.external → JetLeg)
    (x : Fin z.datum.external → ℤ × ℤ) (hx : ¬ jetSelfLocalWord a x) :
    jetKernelOneStepContraction z.datum.family g.value
      (jetKernelOneStepMaskedInput z.datum.family z.datum.mask
        (fun _ => (JetKernel.localize p s l).add I)) a x =
    jetKernelOneStepContraction z.datum.family g.value
      (jetKernelOneStepMaskedInput z.datum.family z.datum.mask (fun _ => I)) a x := by
  unfold jetKernelOneStepContraction
  apply tsum_congr
  intro y
  have hz : (JetKernel.localize p s l).value (z.datum.family.words 0).length
      (fun j => (jetKernelOneStepOccurrences y a x ((z.datum.family.words 0).get j)).1)
      (fun j => (jetKernelOneStepOccurrences y a x ((z.datum.family.words 0).get j)).2) = 0 := by
    by_contra hh
    exact hx (jetCanonicalSelf_local_input_support z s l a x y hh)
  simp only [jetKernelOneStepInputProduct, Fin.prod_univ_one,
    jetKernelOneStepMaskedInput, JetKernel.add, hz, zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical exterior projection preserves the coefficient comparison.
All binders are universal; the sole condition `hx` selects the complement
of the local sector, rather than assuming a norm or cancellation law. -/
theorem jetCanonicalSelf_add_local_value
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients)
    (I : JetKernel p) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hx : ¬ jetSelfLocalWord a x) :
    (JetKernel.oneStepCanonicalSelf g z ((JetKernel.localize p s l).add I)).value n a x =
      (JetKernel.oneStepCanonicalSelf g z I).value n a x := by
  by_cases hn : n = z.datum.external
  · subst n
    change (JetKernel.oneStepColorContraction g 1 z.datum _).value _ a x =
      (JetKernel.oneStepColorContraction g 1 z.datum _).value _ a x
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value]
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    unfold jetKernelOneStepNormalizedContraction
    rw [jetCanonicalSelf_ordered_add_local g z s l I (a ∘ π) (x ∘ π)
      (fun hh => hx ((jetSelfLocalWord_comp a x π).mp hh))]
  · rw [jetCanonicalSelf_value_eq_zero_of_ne g z _ n a x hn,
      jetCanonicalSelf_value_eq_zero_of_ne g z _ n a x hn]

/-- The complete self sum has the same comparison, with no exchange
of infinite sums. -/
theorem jetCanonicalSelfPart_add_local_value
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (h : ℕ) (s : ℝ) (l : JetLocalCoefficients) (I : JetKernel p)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hx : ¬ jetSelfLocalWord a x) :
    ((jetKernelCanonicalIntegration g).selfPart h ((JetKernel.localize p s l).add I)).value n a x =
      ((jetKernelCanonicalIntegration g).selfPart h I).value n a x := by
  apply tsum_congr
  intro z
  exact jetCanonicalSelf_add_local_value (g h) z s l I n a x hx

end TiltedIsing.Impl.RG
