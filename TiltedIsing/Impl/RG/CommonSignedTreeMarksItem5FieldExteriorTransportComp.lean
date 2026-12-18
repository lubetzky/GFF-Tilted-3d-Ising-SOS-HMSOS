-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldFibreTransportComp

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TrimTransportComp

/-! # Composing the exterior-permutation occurrence transport -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem cast_cast_heq_comp {A B C E : Type}
    (h₁ : A = B) (h₂ : B = C) (h₃ : A = E) (v : A) :
    HEq (Equiv.cast h₂ (Equiv.cast h₁ v)) (Equiv.cast h₃ v) :=
  (cast_heq h₂ (Equiv.cast h₁ v)).trans ((cast_heq h₁ v).trans (cast_heq h₃ v).symm)

private theorem exteriorFibreTypes_comp (D : KernelChart) (I : Item5RemainderSlot → Type)
    (p : Item5RemainderSlot) (s t : Pt) :
    (fun π : Equiv.Perm (Fin p.degree) =>
      I ((((p.translateSources s).translateSources t).exteriorProbe D π).slot)) =
    (fun π : Equiv.Perm (Fin p.degree) =>
      I (((p.translateSources (s + t)).exteriorProbe D π).slot)) := by
  rcases p with ⟨e, n, a, x⟩
  let J (w : SourceWord) (y : Fin n → Pt) (π : Equiv.Perm (Fin n)) :=
    I (((⟨w, n, a, y⟩ : Item5RemainderSlot).exteriorProbe D π).slot)
  exact congrArg₂ J (item5TranslateSourceWord_add s t e) (funext fun k => add_assoc (x k) s t)

private theorem dite_comp_heq {A B C E : Type} {P Q : Prop} [Decidable P] [Decidable Q]
    (S₀ : P → A ≃ B) (S₁ : ¬ P → A ≃ B)
    (T₀ : Q → B ≃ C) (T₁ : ¬ Q → B ≃ C)
    (U₀ : P → A ≃ E) (U₁ : ¬ P → A ≃ E)
    (h : Q ↔ P) (v : A)
    (h₀ : ∀ (p : P) (q : Q), HEq (T₀ q (S₀ p v)) (U₀ p v))
    (h₁ : ∀ (p : ¬ P) (q : ¬ Q), HEq (T₁ q (S₁ p v)) (U₁ p v)) :
    HEq ((if q : Q then T₀ q else T₁ q) ((if p : P then S₀ p else S₁ p) v))
      ((if p : P then U₀ p else U₁ p) v) := by
  by_cases p : P
  · have q := h.mpr p
    simpa only [dite_eq_left p, dite_eq_left q] using h₀ p q
  · have q : ¬ Q := fun hq => p (h.mp hq)
    simpa only [dite_eq_right p, dite_eq_right q] using h₁ p q

private noncomputable def exteriorStep (D : KernelChart) (I : Item5RemainderSlot → Type)
    (p : Item5RemainderSlot) (t : Pt) (S : ∀ q, I q ≃ I (q.translateSources t))
    (π : Equiv.Perm (Fin p.degree)) :
    I (p.exteriorProbe D π).slot ≃ I ((p.translateSources t).exteriorProbe D π).slot := by
  classical
  by_cases h : p.word = []
  · exact Equiv.cast (congrArg I (p.exteriorProbe_slot_translate_empty D h t π).symm)
  · exact (S (p.exteriorProbe D π).slot).trans
      (Equiv.cast (congrArg I (p.exteriorProbe_slot_translate_pos D h t π).symm))

private theorem exteriorStep_comp (D : KernelChart) (I : Item5RemainderSlot → Type)
    (s t : Pt)
    (S : ∀ q, I q ≃ I (q.translateSources s))
    (T : ∀ q, I q ≃ I (q.translateSources t))
    (U : ∀ q, I q ≃ I (q.translateSources (s + t)))
    (h : ∀ p (v : I p), HEq (T (p.translateSources s) (S p v)) (U p v))
    (p : Item5RemainderSlot) (π : Equiv.Perm (Fin p.degree))
    (v : I (p.exteriorProbe D π).slot) :
    HEq (exteriorStep D I (p.translateSources s) t T π (exteriorStep D I p s S π v))
      (exteriorStep D I p (s + t) U π v) := by
  classical
  let p₀ := (p.exteriorProbe D π).slot
  let p₁ := ((p.translateSources s).exteriorProbe D π).slot
  let p₂ := (((p.translateSources s).translateSources t).exteriorProbe D π).slot
  let p₃ := ((p.translateSources (s + t)).exteriorProbe D π).slot
  let P := p.word = []
  let Q := (p.translateSources s).word = []
  let S₀ (hp : P) : I p₀ ≃ I p₁ :=
    Equiv.cast (congrArg I (p.exteriorProbe_slot_translate_empty D hp s π).symm)
  let T₀ (hq : Q) : I p₁ ≃ I p₂ :=
    Equiv.cast (congrArg I ((p.translateSources s).exteriorProbe_slot_translate_empty D hq t π).symm)
  let U₀ (hp : P) : I p₀ ≃ I p₃ :=
    Equiv.cast (congrArg I (p.exteriorProbe_slot_translate_empty D hp (s + t) π).symm)
  let hs (hp : ¬ P) : p₀.translateSources s = p₁ :=
    (p.exteriorProbe_slot_translate_pos D hp s π).symm
  let ht (hq : ¬ Q) : p₁.translateSources t = p₂ :=
    ((p.translateSources s).exteriorProbe_slot_translate_pos D hq t π).symm
  let hu (hp : ¬ P) : p₀.translateSources (s + t) = p₃ :=
    (p.exteriorProbe_slot_translate_pos D hp (s + t) π).symm
  let S₁ (hp : ¬ P) := (S p₀).trans (Equiv.cast (congrArg I (hs hp)))
  let T₁ (hq : ¬ Q) := (T p₁).trans (Equiv.cast (congrArg I (ht hq)))
  let U₁ (hp : ¬ P) := (U p₀).trans (Equiv.cast (congrArg I (hu hp)))
  have hnil : Q ↔ P := List.map_eq_nil_iff
  have h₀ (hp : P) (hq : Q) : HEq (T₀ hq (S₀ hp v)) (U₀ hp v) :=
    cast_cast_heq_comp _ _ _ v
  have h₁ (hp : ¬ P) (hq : ¬ Q) : HEq (T₁ hq (S₁ hp v)) (U₁ hp v) :=
    viaQuery_comp_of_composes S T U h p₀ p₁ p₂ p₃ (hs hp) (ht hq) (hu hp) v
  exact dite_comp_heq S₀ S₁ T₀ T₁ U₀ U₁ hnil v h₀ h₁

/-- Composing the original marked field transports retains the exterior
permutation and applies the corresponding composition to its fibre. -/
theorem translateFieldMarks_comp_of_composes (X Y : Item5PrimitivePrefix D) (j : ℕ) (s t : Pt)
    {A B C : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst) :
    (translateFieldMarks X Y j s As Bs Cs).Composes (translateFieldMarks X Y j t At Bt Ct)
      (translateFieldMarks X Y j (s + t) Ast Bst Cst) := by
  intro p v
  let I := fieldMarksIx X Y j A B C
  let S : ∀ q, I q ≃ I (q.translateSources s) := fun q => translateFieldMarksFiber X Y j s q As Bs Cs
  let T : ∀ q, I q ≃ I (q.translateSources t) := fun q => translateFieldMarksFiber X Y j t q At Bt Ct
  let U : ∀ q, I q ≃ I (q.translateSources (s + t)) :=
    fun q => translateFieldMarksFiber X Y j (s + t) q Ast Bst Cst
  have hh (q : Item5RemainderSlot) (w : I q) : HEq (T (q.translateSources s) (S q w)) (U q w) :=
    translateFieldMarksFiber_comp_of_composes X Y j s t q As At Ast Bs Bt Bst Cs Ct Cst hA hB hC w
  exact sigmaCongrRight_comp_heq (exteriorStep D I p s S)
    (exteriorStep D I (p.translateSources s) t T) (exteriorStep D I p (s + t) U)
    (exteriorFibreTypes_comp D I p s t) (exteriorStep_comp D I s t S T U hh p) v

/-- The untouched exterior transport composes on the same permutation. -/
theorem translateFieldRows_comp_of_composes (X : Item5PrimitivePrefix D) (j : ℕ) (s t : Pt)
    {A : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t)) (hA : As.Composes At Ast) :
    (translateFieldRows X j s As).Composes (translateFieldRows X j t At)
      (translateFieldRows X j (s + t) Ast) := by
  intro p v
  let I := fieldRowsIx X j A
  let S : ∀ q, I q ≃ I (q.translateSources s) := fun q => translateFieldRowsFiber X j s q As
  let T : ∀ q, I q ≃ I (q.translateSources t) := fun q => translateFieldRowsFiber X j t q At
  let U : ∀ q, I q ≃ I (q.translateSources (s + t)) := fun q => translateFieldRowsFiber X j (s + t) q Ast
  have hh (q : Item5RemainderSlot) (w : I q) : HEq (T (q.translateSources s) (S q w)) (U q w) :=
    translateFieldRowsFiber_comp_of_composes X j s t q As At Ast hA w
  exact sigmaCongrRight_comp_heq (exteriorStep D I p s S)
    (exteriorStep D I (p.translateSources s) t T) (exteriorStep D I p (s + t) U)
    (exteriorFibreTypes_comp D I p s t) (exteriorStep_comp D I s t S T U hh p) v

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
