-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasTypes
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasDecoration
public import TiltedIsing.Impl.Sos.PositiveBudgetGasSummation

/-! # Complete pattern decorations as an overlap gas
A compatible family of full component types is the same object as a
disjoint pattern collection with one full history per present pattern.
The proof retains the decoration and introduces no scalar replacement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {δ : Type} [DecidableEq δ] (α : Finset δ → Type)

/-- A full component type remembers both its pattern and decoration. -/
abbrev DecoratedOverlapType := Σ P : Finset δ, α P

local instance decoratedOverlapTypeDecEq : DecidableEq (DecoratedOverlapType α) := Classical.decEq _

/-- The source incompatibility relation on full components is overlap
of their pattern; the decoration is retained by the type. -/
def decoratedOverlapCarrier : Overlap.GasTypeCarrier where
  Carrier := DecoratedOverlapType α
  compatible d e := Disjoint d.1 e.1
  compatible_symm := fun _ _ h => h.symm

/-- The literal independently decorated pattern-collection carrier. -/
abbrev DecoratedOverlapCollection :=
  Σ G : EnlargedGas.PatternCollection δ, ∀ P : ↥G.1, α P.1

set_option backward.isDefEq.respectTransparency false in
/-- Forget only the redundant indexing of each full component. -/
def decoratedOverlapFamily (d : DecoratedOverlapCollection α) :
    Overlap.TypeGas.Family (decoratedOverlapCarrier α) := by
  let F := d.1.1.attach.map ⟨(fun P => (⟨P.1,d.2 P⟩ : DecoratedOverlapType α)),
    fun P Q he => Subtype.ext (congrArg Sigma.fst he)⟩
  refine ⟨F,?_⟩
  intro x hx y hy hne
  change x ∈ F at hx
  change y ∈ F at hy
  simp only [F,Finset.mem_map,Function.Embedding.coeFn_mk] at hx hy
  obtain ⟨P,hP,rfl⟩ := hx
  obtain ⟨Q,hQ,rfl⟩ := hy
  apply d.1.2 P.2 Q.2
  intro he
  have he' : P = Q := Subtype.ext he
  subst Q
  exact hne rfl

set_option backward.isDefEq.respectTransparency false in
/-- The product activity is unchanged before any decoration is summed. -/
theorem decoratedOverlapFamily_weight (d : DecoratedOverlapCollection α)
    (w : DecoratedOverlapType α → ENNReal) :
    (∏ x ∈ (decoratedOverlapFamily α d).1, w x) =
      ∏ P : ↥d.1.1, w ⟨P.1,d.2 P⟩ := by
  change (∏ x ∈ d.1.1.attach.map ⟨(fun P => (⟨P.1,d.2 P⟩ : DecoratedOverlapType α)),
    fun P Q he => Subtype.ext (congrArg Sigma.fst he)⟩, w x) = _
  rw [Finset.prod_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pattern indices can be recovered from a full decorated family. -/
theorem decoratedOverlapFamily_patterns (d : DecoratedOverlapCollection α) :
    (decoratedOverlapFamily α d).1.image Sigma.fst = d.1.1 := by
  ext P
  simp only [decoratedOverlapFamily,Finset.mem_map,Finset.mem_image,Finset.mem_attach,true_and,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x,⟨Q,rfl⟩,rfl⟩
    exact Q.2
  · intro hP
    exact ⟨⟨P,d.2 ⟨P,hP⟩⟩,⟨⟨P,hP⟩,rfl⟩,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Retaining the full types loses no source decoration. -/
theorem decoratedOverlapFamily_injective : Function.Injective (decoratedOverlapFamily α) := by
  rintro ⟨G,f⟩ ⟨H,g⟩ he
  have hGH : G = H := Subtype.ext (by
    have hh := congrArg (fun F : Overlap.TypeGas.Family (decoratedOverlapCarrier α) => F.1.image Sigma.fst) he
    simpa only [decoratedOverlapFamily_patterns] using hh)
  subst H
  apply congrArg (Sigma.mk G)
  funext P
  have hm : (⟨P.1,f P⟩ : DecoratedOverlapType α) ∈ (decoratedOverlapFamily α ⟨G,g⟩).1 := by
    rw [← he]
    simp only [decoratedOverlapFamily,Finset.mem_map,Finset.mem_image,Finset.mem_attach,true_and,Function.Embedding.coeFn_mk]
    exact ⟨P,rfl⟩
  simp only [decoratedOverlapFamily,Finset.mem_map,Finset.mem_image,Finset.mem_attach,true_and,Function.Embedding.coeFn_mk] at hm
  obtain ⟨Q,hq⟩ := hm
  have hQP : Q = P := Subtype.ext (congrArg Sigma.fst hq)
  subst Q
  exact (eq_of_heq (Sigma.mk.inj_iff.mp hq).2).symm

set_option backward.isDefEq.respectTransparency false in
/-- No two present full types can have the same nonempty pattern. -/
theorem decoratedOverlapFamily_pattern_inj (hne : ∀ P, α P → P.Nonempty)
    (F : Overlap.TypeGas.Family (decoratedOverlapCarrier α)) :
    Set.InjOn (Sigma.fst : DecoratedOverlapType α → Finset δ) {x : DecoratedOverlapType α | x ∈ F.1} := by
  intro x hx y hy hxy
  by_contra hne'
  have hd := F.2 hx hy hne'
  obtain ⟨t,ht⟩ := hne x.1 x.2
  exact Finset.disjoint_left.mp hd ht (hxy ▸ ht)

/-- Transporting the second component preserves the actual full type. -/
theorem decoratedOverlapType_cast (x : DecoratedOverlapType α) (P : Finset δ) (he : x.1 = P) :
    (⟨P,he ▸ x.2⟩ : DecoratedOverlapType α) = x := by
  obtain ⟨Q,x⟩ := x
  cases he
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every compatible family has its actual pattern-indexed decoration. -/
theorem decoratedOverlapFamily_surjective (hne : ∀ P, α P → P.Nonempty) : Function.Surjective (decoratedOverlapFamily α) := by
  intro F
  let G : EnlargedGas.PatternCollection δ := ⟨F.1.image Sigma.fst,by
    intro P hP Q hQ hpq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hQ
    exact F.2 hx hy (fun h => hpq (congrArg Sigma.fst h))⟩
  have hex (P : ↥G.1) : ∃ x ∈ F.1, x.1 = P.1 := Finset.mem_image.mp P.2
  let pick (P : ↥G.1) := Classical.choose (hex P)
  have hpick (P : ↥G.1) := Classical.choose_spec (hex P)
  let d : DecoratedOverlapCollection α := ⟨G,fun P => (hpick P).2 ▸ (pick P).2⟩
  have hd (P : ↥G.1) : (⟨P.1,d.2 P⟩ : DecoratedOverlapType α) = pick P := by
    exact decoratedOverlapType_cast α (pick P) P.1 (hpick P).2
  refine ⟨d,Subtype.ext ?_⟩
  ext x
  constructor
  · intro hx
    change x ∈ d.1.1.attach.map ⟨(fun P => (⟨P.1,d.2 P⟩ : DecoratedOverlapType α)),
    fun P Q he => Subtype.ext (congrArg Sigma.fst he)⟩ at hx
    simp only [Finset.mem_map,Finset.mem_attach,true_and,Function.Embedding.coeFn_mk] at hx
    obtain ⟨P,rfl⟩ := hx
    change (⟨P.1,d.2 P⟩ : DecoratedOverlapType α) ∈ F.1
    rw [hd]
    exact (hpick P).1
  · intro hx
    let P : ↥G.1 := ⟨x.1,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
    simp only [decoratedOverlapFamily,Finset.mem_map,Finset.mem_image,Finset.mem_attach,true_and,Function.Embedding.coeFn_mk]
    refine ⟨P,?_⟩
    change (⟨P.1,d.2 P⟩ : DecoratedOverlapType α) = x
    rw [hd]
    exact decoratedOverlapFamily_pattern_inj α hne F (hpick P).1 hx (hpick P).2

set_option backward.isDefEq.respectTransparency false in
/-- Complete decorated collections and full-type overlap-gas families
are equivalent, including the empty collection. -/
def decoratedOverlapFamilyEquiv (hne : ∀ P, α P → P.Nonempty) : DecoratedOverlapCollection α ≃
    Overlap.TypeGas.Family (decoratedOverlapCarrier α) :=
  Equiv.ofBijective (decoratedOverlapFamily α)
    ⟨decoratedOverlapFamily_injective α,decoratedOverlapFamily_surjective α hne⟩

set_option backward.isDefEq.respectTransparency false in
/-- Summing all full component decorations gives the exact disjoint
pattern partition, with every internal history summed before an estimate. -/
theorem decoratedOverlapFamily_partition (hne : ∀ P, α P → P.Nonempty)
    (w : DecoratedOverlapType α → ENNReal) :
    (∑' F : Overlap.TypeGas.Family (decoratedOverlapCarrier α), ∏ x ∈ F.1, w x) =
      ∑' G : EnlargedGas.PatternCollection δ, ∏ P : ↥G.1, ∑' a : α P.1, w ⟨P.1,a⟩ := by
  let e := decoratedOverlapFamilyEquiv α hne
  calc
    _ = ∑' d : DecoratedOverlapCollection α, ∏ P : ↥d.1.1, w ⟨P.1,d.2 P⟩ := by
      rw [← e.tsum_eq]
      exact tsum_congr (fun d => decoratedOverlapFamily_weight α d w)
    _ = ∑' G : EnlargedGas.PatternCollection δ,
        ∑' d : ∀ P : ↥G.1, α P.1, ∏ P : ↥G.1, w ⟨P.1,d P⟩ := ENNReal.tsum_sigma' _
    _ = _ := by
      apply tsum_congr
      intro G
      exact sosBudget_tsum_pi_prod (fun P : ↥G.1 => α P.1) (fun P a => w ⟨P.1,a⟩)

end
end TiltedIsing.Impl.Sos
end
