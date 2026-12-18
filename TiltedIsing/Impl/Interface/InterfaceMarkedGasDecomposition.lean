-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-! # Exact decomposition of a configuration into overlap-connected groups

Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]: "We may therefore regroup these signed terms by the connected groups defined before `lem:interface-perturbed-anchored-lifting`. … This also shows that inserting another group with disjoint footprint preserves every existing mark. History excesses add, and all copies of a repeated label have the same footprint, so their factorial belongs to a single group. The marked weights thus factorize over groups."

This file is the purely combinatorial half of that sentence, for an arbitrary type `ι` of gas objects
and an arbitrary symmetric overlap relation `ov`.  A *configuration* is a finitely supported
multiplicity function `c : ι →₀ ℕ` (a repeated mark of multiplicity `l` is one object in the support).
A *group* is a nonzero configuration whose support is connected for the overlap relation, and two groups
are *separated* when no object of one equals or overlaps an object of the other.  We prove that
`𝒢 ↦ ∑ g ∈ 𝒢, g` is a bijection from finite families of pairwise separated groups onto all
configurations (`markedGasFamilyEquiv`), whose inverse is the decomposition into connected components
of the support.  Consequently every sum over configurations of a function of the configuration equals
the same sum over families of separated groups (`markedGas_tsum_eq`).  No weight, no summability and no
topology on the objects is used: the identity is a reindexing of one `tsum` by an `Equiv`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open Relation
open scoped Classical
noncomputable section

variable {ι : Type*}

/-- The overlap relation is symmetric. -/
def OvSymm (ov : ι → ι → Prop) : Prop := ∀ a b, ov a b → ov b a

/-- The overlap relation restricted to the support of a configuration. -/
def SuppRel (ov : ι → ι → Prop) (c : ι →₀ ℕ) (a b : ι) : Prop :=
  a ∈ c.support ∧ b ∈ c.support ∧ ov a b

/-- A group is a nonzero configuration whose support is connected under the overlap relation. -/
def IsGroup (ov : ι → ι → Prop) (g : ι →₀ ℕ) : Prop :=
  g ≠ 0 ∧ ∀ j ∈ g.support, ∀ k ∈ g.support, ReflTransGen (SuppRel ov g) j k

/-- Two configurations are separated when no object of one equals or overlaps an object of the other. -/
def Separated (ov : ι → ι → Prop) (g g' : ι →₀ ℕ) : Prop :=
  ∀ j ∈ g.support, ∀ k ∈ g'.support, j ≠ k ∧ ¬ ov j k

/-- A finite family of groups is valid when every member is a group and distinct members are separated. -/
def ValidFamily (ov : ι → ι → Prop) (𝒢 : Finset (ι →₀ ℕ)) : Prop :=
  (∀ g ∈ 𝒢, IsGroup ov g) ∧ ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, g ≠ g' → Separated ov g g'

/-- The configuration obtained by superposing a family. -/
def familyConfig (𝒢 : Finset (ι →₀ ℕ)) : ι →₀ ℕ := ∑ g ∈ 𝒢, g

/-- The part of `c` reachable from `i` through overlaps inside the support of `c`. -/
def piece (ov : ι → ι → Prop) (c : ι →₀ ℕ) (i : ι) : ι →₀ ℕ :=
  Finsupp.filter (fun j => ReflTransGen (SuppRel ov c) i j) c

/-- The decomposition of a configuration into the connected pieces of its support. -/
def decomposition (ov : ι → ι → Prop) (c : ι →₀ ℕ) : Finset (ι →₀ ℕ) :=
  c.support.image (piece ov c)

section Lemmas

variable {ov : ι → ι → Prop}

theorem piece_apply (c : ι →₀ ℕ) (i j : ι) :
    piece ov c i j = if ReflTransGen (SuppRel ov c) i j then c j else 0 := by
  simp [piece, Finsupp.filter_apply]

theorem mem_piece_support {c : ι →₀ ℕ} {i j : ι} :
    j ∈ (piece ov c i).support ↔ j ∈ c.support ∧ ReflTransGen (SuppRel ov c) i j := by
  simp [piece, Finsupp.support_filter]

theorem suppRel_symm (hov : OvSymm ov) (c : ι →₀ ℕ) : OvSymm (SuppRel ov c) := by
  intro a b h
  exact ⟨h.2.1, h.1, hov _ _ h.2.2⟩

theorem rtg_symm (hov : OvSymm ov) (c : ι →₀ ℕ) {a b : ι}
    (h : ReflTransGen (SuppRel ov c) a b) : ReflTransGen (SuppRel ov c) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (suppRel_symm hov c _ _ hbc) ih

theorem rtg_mem_support {c : ι →₀ ℕ} {a b : ι} (ha : a ∈ c.support)
    (h : ReflTransGen (SuppRel ov c) a b) : b ∈ c.support := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.1

theorem piece_eq_of_rtg (hov : OvSymm ov) {c : ι →₀ ℕ} {i i' : ι}
    (h : ReflTransGen (SuppRel ov c) i i') : piece ov c i = piece ov c i' := by
  ext j
  rw [piece_apply, piece_apply]
  by_cases hj : ReflTransGen (SuppRel ov c) i' j
  · rw [if_pos hj, if_pos (h.trans hj)]
  · rw [if_neg hj, if_neg]
    intro hij
    exact hj ((rtg_symm hov c h).trans hij)

theorem piece_le (c : ι →₀ ℕ) (i : ι) (j : ι) : piece ov c i j ≤ c j := by
  rw [piece_apply]
  split_ifs <;> simp

theorem piece_isGroup (hov : OvSymm ov) {c : ι →₀ ℕ} {i : ι} (hi : i ∈ c.support) :
    IsGroup ov (piece ov c i) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have : i ∈ (piece ov c i).support := mem_piece_support.mpr ⟨hi, ReflTransGen.refl⟩
    rw [h0] at this
    simp at this
  · have key : ∀ j, ReflTransGen (SuppRel ov c) i j →
        ReflTransGen (SuppRel ov (piece ov c i)) i j := by
      intro j hij
      induction hij with
      | refl => exact ReflTransGen.refl
      | @tail b d hbd hdd ih =>
        have hb : b ∈ (piece ov c i).support :=
          mem_piece_support.mpr ⟨rtg_mem_support hi hbd, hbd⟩
        have hd : d ∈ (piece ov c i).support :=
          mem_piece_support.mpr ⟨hdd.2.1, hbd.tail hdd⟩
        exact ih.tail ⟨hb, hd, hdd.2.2⟩
    intro j hj k hk
    exact (rtg_symm hov _ (key j (mem_piece_support.mp hj).2)).trans
      (key k (mem_piece_support.mp hk).2)

theorem piece_separated (hov : OvSymm ov) {c : ι →₀ ℕ} {i i' : ι}
    (hne : piece ov c i ≠ piece ov c i') :
    Separated ov (piece ov c i) (piece ov c i') := by
  intro j hj k hk
  obtain ⟨hjc, hij⟩ := mem_piece_support.mp hj
  obtain ⟨hkc, hik⟩ := mem_piece_support.mp hk
  constructor
  · rintro rfl
    exact hne (by rw [piece_eq_of_rtg hov hij, piece_eq_of_rtg hov hik])
  · intro hjk
    have : ReflTransGen (SuppRel ov c) i k := hij.tail ⟨hjc, hkc, hjk⟩
    exact hne (by rw [piece_eq_of_rtg hov this, piece_eq_of_rtg hov hik])

theorem decomposition_valid (hov : OvSymm ov) (c : ι →₀ ℕ) :
    ValidFamily ov (decomposition ov c) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    exact piece_isGroup hov hi
  · intro g hg g' hg' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hg'
    exact piece_separated hov hne

theorem decomposition_config (hov : OvSymm ov) (c : ι →₀ ℕ) :
    familyConfig (decomposition ov c) = c := by
  ext j
  unfold familyConfig
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ∈ c.support
  · rw [Finset.sum_eq_single (piece ov c j)]
    · rw [piece_apply, if_pos ReflTransGen.refl]
    · intro g hg hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      rw [piece_apply, if_neg]
      intro hij
      exact hne (piece_eq_of_rtg hov hij)
    · intro hnot
      exact absurd (Finset.mem_image.mpr ⟨j, hj, rfl⟩) hnot
  · have hc : c j = 0 := by simpa using hj
    rw [hc]
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    have := piece_le (ov := ov) c i j
    omega

/-- The support of a superposed valid family is covered by the supports of its members. -/
theorem familyConfig_apply (𝒢 : Finset (ι →₀ ℕ)) (j : ι) :
    familyConfig 𝒢 j = ∑ g ∈ 𝒢, g j := by
  unfold familyConfig
  rw [Finsupp.finsetSum_apply]

theorem exists_member_of_mem_support {𝒢 : Finset (ι →₀ ℕ)} {j : ι}
    (hj : j ∈ (familyConfig 𝒢).support) : ∃ g ∈ 𝒢, j ∈ g.support := by
  by_contra hcon
  push Not at hcon
  have : familyConfig 𝒢 j = 0 := by
    rw [familyConfig_apply]
    apply Finset.sum_eq_zero
    intro g hg
    have := hcon g hg
    simpa using this
  simp [this] at hj

theorem member_apply_eq (𝒢 : Finset (ι →₀ ℕ)) (h : ValidFamily ov 𝒢) {g : ι →₀ ℕ} (hg : g ∈ 𝒢)
    {j : ι} (hj : j ∈ g.support) : familyConfig 𝒢 j = g j := by
  rw [familyConfig_apply]
  rw [Finset.sum_eq_single g]
  · intro g' hg' hne
    have := (h.2 g hg g' hg' (Ne.symm hne)) j hj
    have hz : j ∉ g'.support := fun hj' => (this j hj').1 rfl
    simpa using hz
  · intro hnot
    exact absurd hg hnot

theorem member_eq_piece (hov : OvSymm ov) (𝒢 : Finset (ι →₀ ℕ)) (h : ValidFamily ov 𝒢)
    {g : ι →₀ ℕ} (hg : g ∈ 𝒢) {i : ι} (hi : i ∈ g.support) :
    g = piece ov (familyConfig 𝒢) i := by
  have hsub : (g.support : Finset ι) ⊆ (familyConfig 𝒢).support := by
    intro j hj
    have := member_apply_eq 𝒢 h hg hj
    rw [Finsupp.mem_support_iff, this]
    simpa using hj
  ext j
  rw [piece_apply]
  by_cases hj : j ∈ g.support
  · rw [if_pos, member_apply_eq 𝒢 h hg hj]
    have hik := (h.1 g hg).2 i hi j hj
    have hgrel : ∀ a b, SuppRel ov g a b → SuppRel ov (familyConfig 𝒢) a b :=
      fun a b hab => ⟨hsub hab.1, hsub hab.2.1, hab.2.2⟩
    have hlift : ∀ b, ReflTransGen (SuppRel ov g) i b →
        ReflTransGen (SuppRel ov (familyConfig 𝒢)) i b := by
      intro b hb
      induction hb with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail (hgrel _ _ hbc)
    exact hlift j hik
  · have hg0 : g j = 0 := by simpa using hj
    rw [hg0]
    split_ifs with hrt
    · exfalso
      -- walk along the path from `i` to `j`; every vertex lies in the support of `g`
      have key : ∀ b, ReflTransGen (SuppRel ov (familyConfig 𝒢)) i b → b ∈ g.support := by
        intro b hb
        induction hb with
        | refl => exact hi
        | @tail b d hbd hdd ih =>
          have hb' := ih
          obtain ⟨_, hdc, hov'⟩ := hdd
          obtain ⟨g', hg', hdg'⟩ := exists_member_of_mem_support hdc
          by_cases hgg : g = g'
          · exact hgg ▸ hdg'
          · exfalso
            exact ((h.2 g hg g' hg' hgg) b hb' d hdg').2 hov'
      exact hj (key j hrt)
    · rfl

theorem decomposition_familyConfig (hov : OvSymm ov) (𝒢 : Finset (ι →₀ ℕ))
    (h : ValidFamily ov 𝒢) : decomposition ov (familyConfig 𝒢) = 𝒢 := by
  ext g
  constructor
  · intro hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨g', hg', hig'⟩ := exists_member_of_mem_support hi
    rw [← member_eq_piece hov 𝒢 h hg' hig']
    exact hg'
  · intro hg
    have hne : g ≠ 0 := (h.1 g hg).1
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hsub : (g.support : Finset ι) ⊆ (familyConfig 𝒢).support := by
      intro j hj
      have := member_apply_eq 𝒢 h hg hj
      rw [Finsupp.mem_support_iff, this]
      simpa using hj
    exact Finset.mem_image.mpr ⟨i, hsub hi, (member_eq_piece hov 𝒢 h hg hi).symm⟩

end Lemmas

/-- Finite families of separated groups are in bijection with configurations
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]: the groups are the connected components of the overlap graph). -/
def markedGasFamilyEquiv (ov : ι → ι → Prop) (hov : OvSymm ov) :
    {𝒢 : Finset (ι →₀ ℕ) // ValidFamily ov 𝒢} ≃ (ι →₀ ℕ) where
  toFun 𝒢 := familyConfig 𝒢.1
  invFun c := ⟨decomposition ov c, decomposition_valid hov c⟩
  left_inv 𝒢 := Subtype.ext (decomposition_familyConfig hov 𝒢.1 𝒢.2)
  right_inv c := decomposition_config hov c

/-- **Exact hard-core factorization of a sum over configurations.** Every sum over configurations equals
the sum over finite families of separated groups, the summand being evaluated at the superposition.  This
is a reindexing by `markedGasFamilyEquiv`; no summability hypothesis is needed. -/
theorem markedGas_tsum_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (ov : ι → ι → Prop) (hov : OvSymm ov) (f : (ι →₀ ℕ) → α) :
    ∑' c, f c = ∑' 𝒢 : {𝒢 : Finset (ι →₀ ℕ) // ValidFamily ov 𝒢}, f (familyConfig 𝒢.1) :=
  ((markedGasFamilyEquiv ov hov).tsum_eq f).symm

/-- A multiplicative weight evaluated on a valid family is the product over its groups. -/
theorem familyConfig_prod {α : Type*} [CommMonoid α] (ov : ι → ι → Prop)
    (wt : (ι →₀ ℕ) → α)
    (hmul : ∀ g g' : ι →₀ ℕ, Separated ov g g' → wt (g + g') = wt g * wt g')
    (hone : wt 0 = 1) (𝒢 : Finset (ι →₀ ℕ)) (h : ValidFamily ov 𝒢) :
    wt (familyConfig 𝒢) = ∏ g ∈ 𝒢, wt g := by
  induction 𝒢 using Finset.induction_on with
  | empty => simp [familyConfig, hone]
  | insert g 𝒢 hg ih =>
    have hvalid : ValidFamily ov 𝒢 :=
      ⟨fun g' hg' => h.1 g' (Finset.mem_insert_of_mem hg'),
        fun a ha b hb hab => h.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab⟩
    have hsep : Separated ov g (familyConfig 𝒢) := by
      intro j hj k hk
      obtain ⟨g', hg', hkg'⟩ := exists_member_of_mem_support hk
      have hgg' : g ≠ g' := fun e => hg (e ▸ hg')
      exact h.2 g (Finset.mem_insert_self _ _) g' (Finset.mem_insert_of_mem hg') hgg' j hj k hkg'
    rw [show familyConfig (insert g 𝒢) = g + familyConfig 𝒢 by
      unfold familyConfig; rw [Finset.sum_insert hg], hmul _ _ hsep, ih hvalid,
      Finset.prod_insert hg]

end
end TiltedIsing.Impl.Interface.MarkedGas

/-!
## Statement

* Source: Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]: grouping of objects by overlap
  of footprints into connected components; the weight of a configuration factorizes over its groups; groups
  with disjoint footprints can be inserted and deleted independently; a repeated mark with `1/l!` stays in
  one group.
* `markedGasFamilyEquiv ov hov` : `{𝒢 // ValidFamily ov 𝒢} ≃ (ι →₀ ℕ)` for a symmetric overlap relation
  `ov`.  Quantifier order: type `ι` (decidable equality), relation `ov`, `hov : Symmetric ov`.  No other
  premise: this is the combinatorial statement `configuration = disjoint union of its connected components`.
* `markedGas_tsum_eq` : sums over configurations equal sums over valid families (pure reindexing).
* `familyConfig_prod` : a weight multiplicative over separated configurations is the product of the group
  weights on a valid family.
* Premises are discharged at the interface objects by `interfaceMarkedGas_factorization`
 (`InterfaceMarkedGasInterface.lean`).
-/
