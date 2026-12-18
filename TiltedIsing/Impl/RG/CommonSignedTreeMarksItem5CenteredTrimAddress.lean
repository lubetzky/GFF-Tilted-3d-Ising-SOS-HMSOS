-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredDescent
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredSourceStencil

import Mathlib.Tactic

/-! # Occurrence addresses for source-trim probes

The fixed source trim acts on canonical recursive coefficient queries.
Each Taylor row and each exterior permutation retains its own address,
even when several of them read the same earlier coefficient.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- An ordered coefficient query together with the linear weight of its probe. -/
structure Item5WeightedProbe where
  slot : Item5RemainderSlot
  weight : ℂ

/-- A coefficient written in the units of the selected projection probe. -/
def Item5WeightedProbe.eval (p : Item5WeightedProbe) (K : SourceWord → Raw) : ℂ :=
  p.weight * K p.slot.word p.slot.degree p.slot.legs p.slot.positions

/-- Same-word carry, or the selected permutation and Taylor probe of the
singleton trim. The left summand within a permutation is its derivative carry. -/
abbrev Item5SourceTrimAddress :=
  Unit ⊕ (Equiv.Perm (Fin 2) × (Unit ⊕ ((Fin 2 → Pt) × Fin 2 × Fin 2 × Pt)))

namespace Item5SourceTrimAddress

/-- The finite trim window only branches at a singleton in degree two. -/
noncomputable def window (Z : Item5SamplingWindow) (e : PosWord) (n : ℕ) :
    Finset Item5SourceTrimAddress :=
  if e.2 = [] ∧ n = 2 then
    (∅ : Finset Unit).disjSum
      (Finset.univ ×ˢ ((Finset.univ : Finset Unit).disjSum Z))
  else {Sum.inl ()}

/-- A Taylor probe uses the original centered input position and its
zero-jet word. Its output gate and permutation sign are in its weight. -/
noncomputable def bilinearProbe (D : KernelChart) (k : ℕ) (e : CoefficientRgEdge)
    (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
    Unit ⊕ ((Fin 2 → Pt) × Fin 2 × Fin 2 × Pt) → Item5WeightedProbe
  | .inl _ =>
    ⟨⟨[e], 2, a ∘ π, x ∘ π⟩,
      ((2 : ℕ).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) *
        (if (fun i => (a (π i)).2) = (fun _ => JetMultiIndex.zero) then 0 else 1)⟩
  | .inr i =>
    ⟨⟨[e], 2, (fun l => ((a (π l)).1, JetMultiIndex.zero)), (fun l => i.1 l + anchor e)⟩,
      ((2 : ℕ).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) *
        (if (sourceBilinearUnit i.2.1 i.2.2.1, sourceBilinearSample i.1 i.2.1 i.2.2.2) =
          ((fun l => (a (π l)).2), (fun l => x (π l) - anchor e)) then
          @sourceBilinearRow D.sampler D.shell k i.1 i.2.1 i.2.2.1 i.2.2.2 else 0)⟩

/-- The signed probe attached to a trim address, with its exact degree
transport when descending from the singleton bilinear. -/
noncomputable def probe (D : KernelChart) (k : ℕ) (e : PosWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) : Item5SourceTrimAddress → Item5WeightedProbe
  | .inl _ => ⟨⟨e.1 :: e.2, n, a, x⟩, 1⟩
  | .inr (π, b) => if h : n = 2 then
      bilinearProbe D k e.1 (a ∘ Fin.cast h.symm) (x ∘ Fin.cast h.symm) π b
    else ⟨⟨e.1 :: e.2, n, a, x⟩, 0⟩

/-- The signed sum of actual trim probes evaluates the production finite
projection at the specified coefficient. No group of equal queries is merged. -/
theorem sum_probe (D : KernelChart) (k : ℕ) (Z : Item5SamplingWindow)
    (e : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (K : SourceWord → Raw) :
    (∑ v ∈ window Z e n, (probe D k e n a x v).eval K) =
      (if e.2 = [] then D.item5FiniteSourceTrim k Z e.1 (K (e.1 :: e.2))
        else K (e.1 :: e.2)) n a x := by
  rcases e with ⟨e, _ | ⟨f, fs⟩⟩
  · by_cases hn : n = 2
    · subst n
      rw [ite_eq_left rfl, D.item5FiniteSourceTrim_two_eq_samplingProbes]
      simp only [window, true_and, ite_true, Finset.sum_disjSum,
        Finset.sum_empty, zero_add, Finset.sum_product, probe,
        dite_eq_left (Eq.refl (2 : ℕ)), Fin.cast_refl, Function.comp_id, Fintype.sum_unique,
        bilinearProbe, Item5WeightedProbe.eval, Finset.mul_sum, mul_add]
      apply Finset.sum_congr rfl
      intro π _
      congr 1
      · split_ifs <;> simp_all [Function.comp_def, mul_assoc]
      · apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp_all [mul_assoc, mul_left_comm, mul_comm]
    · rw [ite_eq_left rfl, D.item5FiniteSourceTrim_eq_of_degree_ne_two _ _ _ _ _ _ _ hn]
      simp [window, probe, Item5WeightedProbe.eval, hn]
  · simp [window, probe, Item5WeightedProbe.eval]

end Item5SourceTrimAddress

end TiltedIsing.Impl.RG.Packet3
