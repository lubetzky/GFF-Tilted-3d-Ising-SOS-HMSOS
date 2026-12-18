-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShapeFibre
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedDatumWeight
public import TiltedIsing.Impl.Reference.PlaneFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedSubsetInverse

/-! # Ordered contracted plane picks with prescribed incoming and outgoing degrees -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- At a fixed incoming word and retained degree, a contracted ordered pick carries
the actual fast colour lists and the full exterior enumeration. -/
abbrev RouteBFixedWordContractedPick
    {r : ℕ} (F : Fin (r+1) → ℕ) (β : ∀ v, Fin (F v) → Bool × Bool) (f : ℕ) :=
  Σ q : ℕ, {p : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ v, Fin (F v) //
    (∀ l, (β (p (.inl l)).1 (p (.inl l)).2).2 = true) ∧
    (∀ l, (β (p (.inr (.inl l))).1 (p (.inr (.inl l))).2).2 = false) ∧
    StrictMono (fun l => jetKernelOneStepInputEnum F (p (.inl l))) ∧
    StrictMono (fun l => jetKernelOneStepInputEnum F (p (.inr (.inl l)))) ∧
    (r = 0 → 0 < q)}

private abbrev ContractedSubsetPick
    {r : ℕ} (F : Fin (r+1) → ℕ) (β : ∀ v, Fin (F v) → Bool × Bool) (f : ℕ) :=
  {x : Σ K : NativePositionRetainedSubset F β, FiniteWindowRetainedPickFibre K //
    x.1.degree = f ∧ (r = 0 → 0 < x.1.pairs)}

private noncomputable def fixedWordPickOfSubset
    {r f : ℕ} {F : Fin (r+1) → ℕ} {β : ∀ v, Fin (F v) → Bool × Bool}
    (x : ContractedSubsetPick F β f) : RouteBFixedWordContractedPick F β f := by
  let K := x.val.1
  let P := x.val.2
  let e := Equiv.sumCongr (Equiv.refl (Fin K.pairs))
    (Equiv.sumCongr (Equiv.refl (Fin K.pairs)) (finCongr x.property.1.symm))
  exact ⟨K.pairs, e.trans P.val, P.property.1, P.property.2.1,
    P.property.2.2.2.1, P.property.2.2.2.2, x.property.2⟩

private theorem fixedWordPickOfSubset_mem
    {r f : ℕ} {F : Fin (r+1) → ℕ} {β : ∀ v, Fin (F v) → Bool × Bool}
    (x : ContractedSubsetPick F β f) (v : Fin (r+1)) (l : Fin (F v)) :
    l ∈ x.val.1.slots v ↔
      blockKind ((fixedWordPickOfSubset x).2.val.symm ⟨v,l⟩) = 2 := by
  let K := x.val.1
  let P := x.val.2
  let e := Equiv.sumCongr (Equiv.refl (Fin K.pairs))
    (Equiv.sumCongr (Equiv.refl (Fin K.pairs)) (finCongr x.property.1.symm))
  refine (P.property.2.2.1 v l).trans ?_
  change blockKind (P.val.symm ⟨v,l⟩) = 2 ↔ blockKind (e.symm (P.val.symm ⟨v,l⟩)) = 2
  have h (u : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree)) :
      blockKind (e.symm u) = blockKind u := by
    rcases u with u | u | u <;> rfl
  rw [h]

/-- Group a fixed-word plane pick by its retained subset without discarding its ordering.
The inverse restores the same fast lists and the same labels of the output slots. -/
noncomputable def routeBFixedWordContractedPickEquiv
    {r f : ℕ} {F : Fin (r+1) → ℕ} (hF : ∀ v, Even (F v)) (hf : 0 < f)
    (β : ∀ v, Fin (F v) → Bool × Bool) :
    {x : Σ K : NativePositionRetainedSubset F β, FiniteWindowRetainedPickFibre K //
      x.1.degree = f ∧ (r = 0 → 0 < x.1.pairs)} ≃ RouteBFixedWordContractedPick F β f := by
  refine Equiv.ofBijective fixedWordPickOfSubset ⟨?_, ?_⟩
  · intro x y h
    have hK : x.val.1 = y.val.1 := by
      apply NativePositionRetainedSubset.ext_slots
      funext v
      ext l
      rw [fixedWordPickOfSubset_mem x, fixedWordPickOfSubset_mem y, h]
    rcases x with ⟨⟨K,P⟩, hx⟩
    rcases y with ⟨⟨M,Q⟩, hy⟩
    change K = M at hK
    subst M
    apply Subtype.ext
    apply congrArg (Sigma.mk K)
    apply Subtype.ext
    have hp := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let e := Equiv.sumCongr (Equiv.refl (Fin K.pairs))
      (Equiv.sumCongr (Equiv.refl (Fin K.pairs)) (finCongr hx.1.symm))
    change e.trans P.val = e.trans Q.val at hp
    exact Equiv.ext fun k => by
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using congrFun (congrArg DFunLike.coe hp) (e.symm k)
  · rintro ⟨q,P,hb,hw,hsb,hsw,hq⟩
    obtain ⟨K,hK,hD,hslots⟩ := finiteWindowRetainedSubset_of_occurrencePick hF hf β P hb hw
    subst q
    subst f
    let cut : FiniteWindowRetainedPickFibre K := ⟨P,hb,hw,hslots,hsb,hsw⟩
    refine ⟨⟨⟨K,cut⟩,rfl,hq⟩, ?_⟩
    apply congrArg (Sigma.mk K.pairs)
    apply Subtype.ext
    apply Equiv.ext
    intro k
    rcases k with k | k | k <;> rfl

/-- Fixing the child words and the owner map, the local-permutation average of the
transported lattice fibres counts the sorted contracted plane picks once. -/
theorem routeB_fixedWordContractedPick_average
    {r m f : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) (he : ∀ v, Even (d v+2)) (hf : 0 < f)
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (relabel : (∀ v, Equiv.Perm (Fin (d v+2))) →
      ∀ K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1),
        Equiv.Perm (Fin K.degree))
    (row : RouteBFixedWordContractedPick (fun v => d v+2) (fun v l => (legs v l).1) f → ℂ) :
    let P := routeBFixedWordContractedPickEquiv he hf (fun v l => (legs v l).1)
    let E π := routeBContractedDatumPickEquiv (f := f) legs π he keep hkeep (relabel π)
    (∑ π, (∏ v, ((d v+2).factorial : ℂ)⁻¹) * (∑' a, row (P ((E π).symm a)))) = ∑' a, row a := by
  classical
  intro P E
  calc
    _ = ∑' x, row (P x) :=
      routeB_retainedDatumPick_average legs he keep hkeep relabel (row ∘ P)
    _ = _ := P.tsum_eq row

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
