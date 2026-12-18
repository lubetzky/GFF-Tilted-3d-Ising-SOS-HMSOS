-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasObjectReindex

/-! # Reindexing configurations supported on a fixed pattern -/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical
open Relation
noncomputable section

/-- An equivalence of eligible objects induces an equivalence of configurations
supported on those objects; no extension to all objects is needed. -/
def supportedConfigEquiv {ι κ : Type*} (A : Set ι) (B : Set κ) (e : A ≃ B) :
    {c : ι →₀ ℕ // ↑c.support ⊆ A} ≃ {c : κ →₀ ℕ // ↑c.support ⊆ B} :=
  (Finsupp.restrictSupportEquiv A ℕ).trans
    (((Finsupp.domCongr e).toEquiv).trans (Finsupp.restrictSupportEquiv B ℕ).symm)

/-- The local transport preserves every multiplicity at the corresponding object. -/
theorem supportedConfigEquiv_apply {ι κ : Type*} (A : Set ι) (B : Set κ)
    (e : A ≃ B) (c : {c : ι →₀ ℕ // ↑c.support ⊆ A}) (a : A) :
    (supportedConfigEquiv A B e c).1 (e a).1 = c.1 a.1 := by
  simp [supportedConfigEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- The local transport preserves support membership at corresponding objects. -/
theorem supportedConfigEquiv_mem_support {ι κ : Type*} (A : Set ι) (B : Set κ)
    (e : A ≃ B) (c : {c : ι →₀ ℕ // ↑c.support ⊆ A}) (a : A) :
    (e a).1 ∈ (supportedConfigEquiv A B e c).1.support ↔ a.1 ∈ c.1.support := by
  simp only [Finsupp.mem_support_iff, supportedConfigEquiv_apply]

/-- A footprint-preserving local object equivalence preserves the union pattern. -/
theorem GasData.pattern_supportedConfigEquiv {Face : Type} (G H : GasData Face) (P : Finset Face)
    (e : {o // G.foot o ⊆ P} ≃ {o // H.foot o ⊆ P})
    (hf : ∀ o, G.foot o.1 = H.foot (e o).1)
    (c : {c : G.Config // ↑c.support ⊆ {o | G.foot o ⊆ P}}) :
    H.pattern (supportedConfigEquiv _ _ e c).1 = G.pattern c.1 := by
  ext x
  simp only [GasData.pattern, Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hx⟩
    let b : {o // H.foot o ⊆ P} := ⟨o, (supportedConfigEquiv _ _ e c).2 ho⟩
    let a := e.symm b
    refine ⟨a.1, (supportedConfigEquiv_mem_support _ _ e c a).mp ?_, ?_⟩
    · simpa [a, b] using ho
    · rw [hf a]
      simpa [a, b] using hx
  · rintro ⟨o, ho, hx⟩
    let a : {o // G.foot o ⊆ P} := ⟨o, c.2 ho⟩
    exact ⟨(e a).1, (supportedConfigEquiv_mem_support _ _ e c a).mpr ho, (hf a) ▸ hx⟩

/-- Every object occurring in a configuration has footprint in its pattern. -/
theorem GasData.foot_subset_pattern {Face : Type} (G : GasData Face)
    (c : G.Config) (o : G.Obj) (ho : o ∈ c.support) : G.foot o ⊆ G.pattern c := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨o, ho, hx⟩

/-- A group at a pattern is supported on the objects eligible for that pattern. -/
theorem GasData.group_support_subset {Face : Type} (G : GasData Face)
    (P : Finset Face) (g : G.GroupsAt P) :
    ↑g.1.support ⊆ {o | G.foot o ⊆ P} := by
  intro o ho
  rw [← g.2.2]
  exact G.foot_subset_pattern g.1 o ho

/-- Local object transport takes overlap-connected configurations to connected configurations. -/
theorem isGroup_supportedConfigEquiv_forward {ι κ : Type*} (A : Set ι) (B : Set κ)
    (e : A ≃ B) (r : ι → ι → Prop) (s : κ → κ → Prop)
    (h : ∀ a b : A, r a.1 b.1 → s (e a).1 (e b).1)
    (c : {c : ι →₀ ℕ // ↑c.support ⊆ A}) (hc : IsGroup r c.1) :
    IsGroup s (supportedConfigEquiv A B e c).1 := by
  obtain ⟨hne, hconn⟩ := hc
  obtain ⟨root, hroot⟩ : ∃ x, x ∈ c.1.support := by
    by_contra hn
    apply hne
    ext x
    have hx : x ∉ c.1.support := fun hx => hn ⟨x, hx⟩
    simpa [Finsupp.mem_support_iff] using hx
  let rootA : A := ⟨root, c.2 hroot⟩
  let f : ι → κ := fun x => if hx : x ∈ A then (e ⟨x, hx⟩).1 else (e rootA).1
  have hf (x : ι) (hx : x ∈ c.1.support) :
      f x = (e ⟨x, c.2 hx⟩).1 := by simp [f, c.2 hx]
  have hs (x : ι) (hx : x ∈ c.1.support) :
      f x ∈ (supportedConfigEquiv A B e c).1.support := by
    rw [hf x hx]
    exact (supportedConfigEquiv_mem_support A B e c ⟨x, c.2 hx⟩).mpr hx
  refine ⟨?_, ?_⟩
  · intro hz
    have := hs root hroot
    simp [hz] at this
  · intro x hx y hy
    let bx : B := ⟨x, (supportedConfigEquiv A B e c).2 hx⟩
    let by' : B := ⟨y, (supportedConfigEquiv A B e c).2 hy⟩
    let ax := e.symm bx
    let ay := e.symm by'
    have hax : ax.1 ∈ c.1.support :=
      (supportedConfigEquiv_mem_support A B e c ax).mp (by simpa [ax, bx] using hx)
    have hay : ay.1 ∈ c.1.support :=
      (supportedConfigEquiv_mem_support A B e c ay).mp (by simpa [ay, by'] using hy)
    have hp := hconn ax.1 hax ay.1 hay
    have hp' : ReflTransGen (SuppRel s (supportedConfigEquiv A B e c).1)
        (f ax.1) (f ay.1) := by
      apply ReflTransGen.lift f (fun u v huv => ?_) _ _ hp
      refine ⟨hs u huv.1, hs v huv.2.1, ?_⟩
      rw [hf u huv.1, hf v huv.2.1]
      exact h ⟨u, c.2 huv.1⟩ ⟨v, c.2 huv.2.1⟩ huv.2.2
    simpa [hf _ hax, hf _ hay, ax, ay, bx, by'] using hp'

/-- The reverse local transport is the inverse configuration equivalence. -/
theorem supportedConfigEquiv_reverse {ι κ : Type*} (A : Set ι) (B : Set κ)
    (e : A ≃ B) (c : {c : ι →₀ ℕ // ↑c.support ⊆ A}) :
    supportedConfigEquiv B A e.symm (supportedConfigEquiv A B e c) = c := by
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    have h := supportedConfigEquiv_apply B A e.symm (supportedConfigEquiv A B e c) (e a)
    simpa [a, supportedConfigEquiv_apply] using h
  · have h1 : x ∉ (supportedConfigEquiv B A e.symm (supportedConfigEquiv A B e c)).1.support :=
      fun h => hx ((supportedConfigEquiv B A e.symm (supportedConfigEquiv A B e c)).2 h)
    have h2 : x ∉ c.1.support := fun h => hx (c.2 h)
    simp only [Finsupp.mem_support_iff, not_not] at h1 h2
    simp [h1, h2]

/-- Connectedness is invariant under an overlap-preserving local transport. -/
theorem isGroup_supportedConfigEquiv {ι κ : Type*} (A : Set ι) (B : Set κ)
    (e : A ≃ B) (r : ι → ι → Prop) (s : κ → κ → Prop)
    (h : ∀ a b : A, r a.1 b.1 ↔ s (e a).1 (e b).1)
    (c : {c : ι →₀ ℕ // ↑c.support ⊆ A}) :
    IsGroup r c.1 ↔ IsGroup s (supportedConfigEquiv A B e c).1 := by
  constructor
  · exact isGroup_supportedConfigEquiv_forward A B e r s (fun a b => (h a b).mp) c
  · intro hc
    have h' := isGroup_supportedConfigEquiv_forward B A e.symm s r (fun a b hab => by
      apply (h (e.symm a) (e.symm b)).mpr
      simpa using hab) (supportedConfigEquiv A B e c) hc
    simpa only [supportedConfigEquiv_reverse] using h'

/-- Local footprint equivalences induce equivalences of groups at the fixed pattern. -/
def GasData.groupsAtEquivOfLocalObjects {Face : Type} (G H : GasData Face) (P : Finset Face)
    (e : {o // G.foot o ⊆ P} ≃ {o // H.foot o ⊆ P})
    (hf : ∀ o, G.foot o.1 = H.foot (e o).1) : G.GroupsAt P ≃ H.GroupsAt P := by
  let A : Set G.Obj := {o | G.foot o ⊆ P}
  let B : Set H.Obj := {o | H.foot o ⊆ P}
  have hov : ∀ a b : A, G.ov a.1 b.1 ↔ H.ov (e a).1 (e b).1 := by
    intro a b
    simp only [GasData.ov, ← hf a, ← hf b]
  have hf' : ∀ b : B, H.foot b.1 = G.foot (e.symm b).1 := by
    intro b
    simpa using (hf (e.symm b)).symm
  refine {
    toFun := fun g => ⟨(supportedConfigEquiv A B e ⟨g.1, G.group_support_subset P g⟩).1, ?_⟩
    invFun := fun g => ⟨(supportedConfigEquiv B A e.symm ⟨g.1, H.group_support_subset P g⟩).1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · constructor
    · exact (isGroup_supportedConfigEquiv A B e G.ov H.ov hov _).mp g.2.1
    · have hp := G.pattern_supportedConfigEquiv H P e hf ⟨g.1, G.group_support_subset P g⟩
      exact hp.trans g.2.2
  · constructor
    · apply isGroup_supportedConfigEquiv_forward B A e.symm H.ov G.ov _ _ g.2.1
      intro a b hab
      apply (hov (e.symm a) (e.symm b)).mpr
      simpa using hab
    · have hp := H.pattern_supportedConfigEquiv G P e.symm hf' ⟨g.1, H.group_support_subset P g⟩
      exact hp.trans g.2.2
  · intro g
    apply Subtype.ext
    change (supportedConfigEquiv B A e.symm (supportedConfigEquiv A B e
      ⟨g.1, G.group_support_subset P g⟩)).1 = g.1
    exact congrArg Subtype.val (supportedConfigEquiv_reverse A B e ⟨g.1, G.group_support_subset P g⟩)
  · intro g
    apply Subtype.ext
    change (supportedConfigEquiv A B e (supportedConfigEquiv B A e.symm
      ⟨g.1, H.group_support_subset P g⟩)).1 = g.1
    simpa using congrArg Subtype.val (supportedConfigEquiv_reverse B A e.symm ⟨g.1, H.group_support_subset P g⟩)

end
end TiltedIsing.Impl.Interface.MarkedGas
