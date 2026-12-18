-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RequestTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

/-! # Composition on the actual fixed trim columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem sigmaCongrRight_comp_heq {K : Type} {A B C E : K → Type}
    (S : ∀ k, A k ≃ B k) (T : ∀ k, B k ≃ C k) (U : ∀ k, A k ≃ E k)
    (h : C = E) (hcomp : ∀ k i, HEq (T k (S k i)) (U k i))
    (i : Σ k, A k) :
    HEq (Equiv.sigmaCongrRight T (Equiv.sigmaCongrRight S i))
      (Equiv.sigmaCongrRight U i) := by
  subst E
  rcases i with ⟨k, v⟩
  exact heq_of_eq (Sigma.ext rfl (hcomp k v))

private theorem viaQuery_comp_of_composes
    {I : Item5RemainderSlot → Type} {s t : Pt}
    (S : ∀ p, I p ≃ I (p.translateSources s))
    (T : ∀ p, I p ≃ I (p.translateSources t))
    (U : ∀ p, I p ≃ I (p.translateSources (s + t)))
    (h : ∀ p (i : I p), HEq (T (p.translateSources s) (S p i)) (U p i))
    (p q r w : Item5RemainderSlot)
    (hs : p.translateSources s = q) (ht : q.translateSources t = r)
    (hu : p.translateSources (s + t) = w) (i : I p) :
    let shift {t : Pt} (lift : ∀ x, I x ≃ I (x.translateSources t))
        {x y : Item5RemainderSlot} (he : x.translateSources t = y) :=
      (lift x).trans (Equiv.cast (congrArg I he))
    HEq (shift T ht (shift S hs i)) (shift U hu i) := by
  subst q
  subst r
  subst w
  exact h p i

namespace Item5RemainderSlot

/-- The fixed sampler label stays selected by the same index under a
composed shift, and the recursive field occurrence follows its query. -/
theorem translateTrimAddresses_comp_of_composes (D : KernelChart) (j : ℕ)
    {A : Item5RemainderSlot → Item5AddressFamily} {s t : Pt}
    (S : Item5SlotTransport A s) (T : Item5SlotTransport A t)
    (U : Item5SlotTransport A (s + t)) (h : S.Composes T U)
    (p : Item5RemainderSlot) (v : Σ i : p.ProbeIx, (A (p.canonicalProbe D j i).slot).Ix) :
    HEq ((p.translateSources s).translateTrimAddresses D j T (p.translateTrimAddresses D j S v))
      (p.translateTrimAddresses D j U v) := by
  rcases p with ⟨e, n, l, x⟩
  cases e with
  | nil =>
    have hx : (fun k => x k + s + t) = fun k => x k + (s + t) :=
      funext fun k => add_assoc (x k) s t
    unfold translateTrimAddresses
    refine sigmaCongrRight_comp_heq _ _ _ ?_ ?_ v
    · exact congrArg (fun y => fun i : Item5OrdinaryTrimAddress =>
        (A (Item5OrdinaryTrimAddress.canonicalProbe D j n l y i).slot).Ix) hx
    · intro i w
      cases i
      · exact h ⟨[], n, l, x⟩ w
      · rfl
  | cons e es =>
    let e₀ : PosWord := (e, es)
    let shiftWord (u : Pt) (e : PosWord) : PosWord :=
      (item5TranslateSource u e.1, e.2.map (item5TranslateSource u))
    let x₁ := fun k => x k + s
    let x₂ := fun k => x₁ k + t
    let x₃ := fun k => x k + (s + t)
    let e₁ := shiftWord s e₀
    let e₂ := shiftWord t e₁
    let e₃ := shiftWord (s + t) e₀
    let P (e : PosWord) (y : Fin n → Pt) (i : Item5SourceTrimAddress) :=
      (Item5SourceTrimAddress.probe D (j + 1) e n l y i).slot
    let Ix (e : PosWord) (y : Fin n → Pt) (i : Item5SourceTrimAddress) := (A (P e y i)).Ix
    have he : e₂ = e₃ := Prod.ext (item5TranslateSource_add s t e) (item5TranslateSourceWord_add s t es)
    have hx : x₂ = x₃ := funext fun k => add_assoc (x k) s t
    have hf : Ix e₂ x₂ = Ix e₃ x₃ := congrArg₂ Ix he hx
    have hs (i : Item5SourceTrimAddress) : (P e₀ x i).translateSources s = P e₁ x₁ i :=
      (congrArg Item5WeightedProbe.slot (Item5SourceTrimAddress.probe_translate D (j + 1) e₀ n l x s i)).symm
    have ht (i : Item5SourceTrimAddress) : (P e₁ x₁ i).translateSources t = P e₂ x₂ i :=
      (congrArg Item5WeightedProbe.slot (Item5SourceTrimAddress.probe_translate D (j + 1) e₁ n l x₁ t i)).symm
    have hu (i : Item5SourceTrimAddress) : (P e₀ x i).translateSources (s + t) = P e₃ x₃ i :=
      (congrArg Item5WeightedProbe.slot (Item5SourceTrimAddress.probe_translate D (j + 1) e₀ n l x (s + t) i)).symm
    unfold translateTrimAddresses
    refine sigmaCongrRight_comp_heq _ _ _ hf ?_ v
    intro i w
    exact viaQuery_comp_of_composes S T U h (P e₀ x i) (P e₁ x₁ i) (P e₂ x₂ i) (P e₃ x₃ i)
      (hs i) (ht i) (hu i) w

end Item5RemainderSlot

end TiltedIsing.Impl.RG.Packet3
