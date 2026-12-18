-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDecomposition
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # The signed marked hard-core gas of groups, abstractly

§3.3.8 [`sec:interface-perturbed-absolute-history`] (the two kinds of contact marks, their weights and footprints),
Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].

A *gas datum* consists of

* a type `Comp` of expanded components (with footprint `cf` on faces and weight `cw = e^{-tE}`), together
 with a hard-core relation `compat` (disjoint expanded footprints) implied by disjointness of footprints,
* a type `Lab` of contact labels (footprint `lf`) and, for each label `x`, a type `Mk x` of marks of the
 label (reference marks `(X,p)` and interaction marks `(X,V)`), each with a signed weight `mw` and the
 finite set `req` of the components it requires (empty for a reference mark, `V` for an interaction
 mark), which must overlap the footprint of the label ("To see why a
 mark in one group still touches the interface when other groups are deleted, consider a plaquette on its carrier `N_X`.
 Any component changing that plaquette has an expanded footprint containing its projection, by
 `prop:interface-perturbed-expanded-footprints`. It therefore meets `A_X^φ` and belongs to the group of `X`.", Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).

An *object* is a component or a mark; a *configuration* is a finitely supported multiplicity function on
objects (a repeated mark of multiplicity `l` carries `w^l/l!`, Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). A configuration is *valid*
when its components have multiplicity one and are pairwise compatible, and every mark's required
components belong to it. Objects are joined when their footprints overlap; the *groups* are the
overlap-connected configurations (`InterfaceMarkedGasDecomposition.lean`). An isolated reference mark is
a group of its own. The weight of a valid configuration is the product of the object weights, and the
decomposition into groups gives the exact hard-core factorization (`weight_tsum_eq`), the activity of a
group involving only the objects of that group (`weight_eq_prod`).

In contrast to `interfaceInputMarkedGroupActivity` (in a module not included in this release), whose group activity
summed over all reference marks of the reference `φ` and so carried the global factor
`e^{U_t(φ)}`, here a reference mark belongs to a group only through footprint overlap.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical ENNReal
noncomputable section

/-- Data of a signed marked hard-core gas over the face type `Face`. -/
structure GasData (Face : Type) where
  Comp : Type
  Lab : Type
  Mk : Lab → Type
  cf : Comp → Finset Face
  lf : Lab → Finset Face
  compat : Comp → Comp → Prop
  compat_of_disjoint : ∀ a b, Disjoint (cf a) (cf b) → compat a b
  cw : Comp → ℝ
  mw : ∀ x, Mk x → ℝ
  req : ∀ x, Mk x → Finset Comp
  req_overlap : ∀ x m, ∀ B ∈ req x m, ¬ Disjoint (cf B) (lf x)

namespace GasData

variable {Face : Type} (G : GasData Face)

/-- Gas objects: expanded components and marks. -/
abbrev Obj : Type := G.Comp ⊕ (Σ x : G.Lab, G.Mk x)

/-- The footprint of an object. -/
def foot : G.Obj → Finset Face
  | Sum.inl B => G.cf B
  | Sum.inr m => G.lf m.1

/-- Two objects overlap when their footprints meet. -/
def ov (o o' : G.Obj) : Prop := ¬ Disjoint (G.foot o) (G.foot o')

theorem ov_symm : OvSymm G.ov := fun a b h => fun hd => h hd.symm

/-- Configurations: finitely supported multiplicity functions on objects. -/
abbrev Config : Type := G.Obj →₀ ℕ

/-- A configuration is valid when components occur at most once and are pairwise compatible, and every
mark of the configuration has its required components in the configuration. -/
def Valid (c : G.Config) : Prop :=
  (∀ B, c (Sum.inl B) ≤ 1) ∧
  (∀ B B', c (Sum.inl B) ≠ 0 → c (Sum.inl B') ≠ 0 → B ≠ B' → G.compat B B') ∧
  (∀ m : Σ x : G.Lab, G.Mk x, c (Sum.inr m) ≠ 0 → ∀ B ∈ G.req m.1 m.2, c (Sum.inl B) ≠ 0)

/-- The weight of an object of multiplicity `l`: `cw^l` for a component, `mw^l / l!` for a mark. -/
def objWeight : G.Obj → ℕ → ℝ
  | Sum.inl B, l => G.cw B ^ l
  | Sum.inr m, l => G.mw m.1 m.2 ^ l / (l.factorial : ℝ)

/-- The signed weight of a configuration: the product of its object weights if valid, else `0`. -/
def weight (c : G.Config) : ℝ := if G.Valid c then c.prod G.objWeight else 0

/-- The absolute weight of a configuration, in `ℝ≥0∞`. -/
def absWeight (c : G.Config) : ℝ≥0∞ := ENNReal.ofReal |G.weight c|

/-- The pattern of a configuration: the union of the footprints of its objects. -/
def pattern (c : G.Config) : Finset Face := c.support.biUnion G.foot

theorem objWeight_zero (o : G.Obj) : G.objWeight o 0 = 1 := by
  cases o <;> simp [objWeight]

theorem valid_zero : G.Valid 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all

theorem weight_zero : G.weight 0 = 1 := by
  simp [weight, G.valid_zero]

section Multiplicative

variable {G}

theorem separated_disjoint {c c' : G.Config} (h : Separated G.ov c c') :
    Disjoint c.support c'.support := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact (h j hj j hj').1 rfl

theorem add_apply_of_mem {c c' : G.Config} (h : Separated G.ov c c') {o : G.Obj}
    (ho : o ∈ c.support) : (c + c') o = c o := by
  have : o ∉ c'.support := Finset.disjoint_left.mp (separated_disjoint h) ho
  simp [Finsupp.notMem_support_iff.mp this]

theorem add_apply_of_mem' {c c' : G.Config} (h : Separated G.ov c c') {o : G.Obj}
    (ho : o ∈ c'.support) : (c + c') o = c' o := by
  have : o ∉ c.support := fun hc => Finset.disjoint_left.mp (separated_disjoint h) hc ho
  simp [Finsupp.notMem_support_iff.mp this]

/-- Validity of a sum of separated configurations is validity of both. -/
theorem valid_add_iff {c c' : G.Config} (h : Separated G.ov c c') :
    G.Valid (c + c') ↔ G.Valid c ∧ G.Valid c' := by
  -- cross compatibility and cross requirements are excluded by separation
  have hcross : ∀ (B : G.Comp) (m : Σ x : G.Lab, G.Mk x), B ∈ G.req m.1 m.2 →
      ¬ (Sum.inr m ∈ c.support ∧ Sum.inl B ∈ c'.support) ∧
        ¬ (Sum.inr m ∈ c'.support ∧ Sum.inl B ∈ c.support) := by
    intro B m hB
    have hov : G.ov (Sum.inl B) (Sum.inr m) := G.req_overlap m.1 m.2 B hB
    constructor
    · rintro ⟨h1, h2⟩
      exact (h _ h1 _ h2).2 (G.ov_symm _ _ hov)
    · rintro ⟨h1, h2⟩
      exact (h _ h2 _ h1).2 hov
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro B
      by_cases hB : Sum.inl B ∈ c.support
      · rw [← add_apply_of_mem h hB]; exact h1 B
      · rw [Finsupp.notMem_support_iff.mp hB]; exact Nat.zero_le _
    · intro B B' hB hB' hne
      apply h2 B B' _ _ hne
      · rw [add_apply_of_mem h (Finsupp.mem_support_iff.mpr hB)]; exact hB
      · rw [add_apply_of_mem h (Finsupp.mem_support_iff.mpr hB')]; exact hB'
    · intro m hm B hB
      have hm' : (c + c') (Sum.inr m) ≠ 0 := by
        rw [add_apply_of_mem h (Finsupp.mem_support_iff.mpr hm)]; exact hm
      have := h3 m hm' B hB
      by_contra hcon
      have hc0 : c (Sum.inl B) = 0 := by simpa using hcon
      have hc' : c' (Sum.inl B) ≠ 0 := by
        intro h0; apply this; simp [hc0, h0]
      exact (hcross B m hB).1 ⟨Finsupp.mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hc'⟩
    · intro B
      by_cases hB : Sum.inl B ∈ c'.support
      · rw [← add_apply_of_mem' h hB]; exact h1 B
      · rw [Finsupp.notMem_support_iff.mp hB]; exact Nat.zero_le _
    · intro B B' hB hB' hne
      apply h2 B B' _ _ hne
      · rw [add_apply_of_mem' h (Finsupp.mem_support_iff.mpr hB)]; exact hB
      · rw [add_apply_of_mem' h (Finsupp.mem_support_iff.mpr hB')]; exact hB'
    · intro m hm B hB
      have hm' : (c + c') (Sum.inr m) ≠ 0 := by
        rw [add_apply_of_mem' h (Finsupp.mem_support_iff.mpr hm)]; exact hm
      have := h3 m hm' B hB
      by_contra hcon
      have hc0 : c' (Sum.inl B) = 0 := by simpa using hcon
      have hc : c (Sum.inl B) ≠ 0 := by
        intro h0; apply this; simp [hc0, h0]
      exact (hcross B m hB).2 ⟨Finsupp.mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hc⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro B
      by_cases hB : Sum.inl B ∈ c.support
      · rw [add_apply_of_mem h hB]; exact a1 B
      · by_cases hB' : Sum.inl B ∈ c'.support
        · rw [add_apply_of_mem' h hB']; exact b1 B
        · have h1 : c (Sum.inl B) = 0 := Finsupp.notMem_support_iff.mp hB
          have h2 : c' (Sum.inl B) = 0 := Finsupp.notMem_support_iff.mp hB'
          simp [h1, h2]
    · intro B B' hB hB' hne
      have hBs : Sum.inl B ∈ (c + c').support := Finsupp.mem_support_iff.mpr hB
      have hB's : Sum.inl B' ∈ (c + c').support := Finsupp.mem_support_iff.mpr hB'
      have hsub : (c + c').support ⊆ c.support ∪ c'.support := Finsupp.support_add
      rcases Finset.mem_union.mp (hsub hBs) with h1 | h1 <;>
        rcases Finset.mem_union.mp (hsub hB's) with h2 | h2
      · exact a2 B B' (Finsupp.mem_support_iff.mp h1) (Finsupp.mem_support_iff.mp h2) hne
      · exact G.compat_of_disjoint _ _ (by
          have := (h _ h1 _ h2).2
          exact not_not.mp this)
      · exact G.compat_of_disjoint _ _ (by
          have := (h _ h2 _ h1).2
          exact (not_not.mp this).symm)
      · exact b2 B B' (Finsupp.mem_support_iff.mp h1) (Finsupp.mem_support_iff.mp h2) hne
    · intro m hm B hB
      have hms : Sum.inr m ∈ (c + c').support := Finsupp.mem_support_iff.mpr hm
      have hsub : (c + c').support ⊆ c.support ∪ c'.support := Finsupp.support_add
      rcases Finset.mem_union.mp (hsub hms) with h1 | h1
      · have h3' := a3 m (Finsupp.mem_support_iff.mp h1) B hB
        have hB' : Sum.inl B ∈ c.support := Finsupp.mem_support_iff.mpr h3'
        rw [add_apply_of_mem h hB']
        exact h3'
      · have := b3 m (Finsupp.mem_support_iff.mp h1) B hB
        have hB' : Sum.inl B ∈ c'.support := Finsupp.mem_support_iff.mpr this
        rw [add_apply_of_mem' h hB']
        exact this

theorem weight_add {c c' : G.Config} (h : Separated G.ov c c') :
    G.weight (c + c') = G.weight c * G.weight c' := by
  by_cases hv : G.Valid c ∧ G.Valid c'
  · have hv' : G.Valid (c + c') := (valid_add_iff h).mpr hv
    simp only [weight, hv.1, hv.2, hv', if_true]
    exact Finsupp.prod_add_index_of_disjoint (separated_disjoint h) _
  · have hv' : ¬ G.Valid (c + c') := fun h' => hv ((valid_add_iff h).mp h')
    simp only [weight, hv', if_false]
    by_cases h1 : G.Valid c
    · have h2 : ¬ G.Valid c' := fun h2 => hv ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

end Multiplicative

/-- **Exact hard-core factorization of the signed gas** (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]): the sum of
the weights of all configurations is the sum over finite families of pairwise separated groups of the
product of the group activities. (A reindexing by `markedGasFamilyEquiv`; no summability is used.) -/
theorem weight_tsum_eq :
    ∑' c : G.Config, G.weight c =
      ∑' 𝒢 : {𝒢 : Finset G.Config // ValidFamily G.ov 𝒢}, ∏ g ∈ 𝒢.1, G.weight g := by
  rw [markedGas_tsum_eq G.ov G.ov_symm G.weight]
  refine tsum_congr fun 𝒢 => ?_
  exact familyConfig_prod G.ov G.weight (fun g g' h => weight_add h) G.weight_zero 𝒢.1 𝒢.2

/-- The same factorization for absolute weights, in `ℝ≥0∞` (no convergence assumption). -/
theorem absWeight_tsum_eq :
    ∑' c : G.Config, G.absWeight c =
      ∑' 𝒢 : {𝒢 : Finset G.Config // ValidFamily G.ov 𝒢}, ∏ g ∈ 𝒢.1, G.absWeight g := by
  rw [markedGas_tsum_eq G.ov G.ov_symm G.absWeight]
  refine tsum_congr fun 𝒢 => ?_
  refine familyConfig_prod G.ov G.absWeight ?_ ?_ 𝒢.1 𝒢.2
  · intro g g' h
    simp only [absWeight, weight_add h, abs_mul]
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  · simp [absWeight, G.weight_zero]

/-- The activity of a valid group is the product over exactly the objects of the group. In particular it
contains no factor from objects outside the group (compare `interfaceInputMarkedGroupActivity`). -/
theorem weight_eq_prod {g : G.Config} (hg : G.Valid g) :
    G.weight g = ∏ o ∈ g.support, G.objWeight o (g o) := by
  simp [weight, hg, Finsupp.prod]

/-- The groups with pattern `P`. -/
abbrev GroupsAt (P : Finset Face) : Type :=
  {g : G.Config // IsGroup G.ov g ∧ G.pattern g = P}

/-- The signed coefficient at the pattern `P`: the sum of the activities of the groups with pattern `P`. -/
def coeff (P : Finset Face) : ℝ := ∑' g : G.GroupsAt P, G.weight g.1

/-- The absolute envelope at the pattern `P`: the sum of the absolute activities of the groups with
pattern `P`. -/
def envelope (P : Finset Face) : ℝ≥0∞ := ∑' g : G.GroupsAt P, G.absWeight g.1

/-- The coefficient is dominated by the absolute envelope. -/
theorem ofReal_abs_coeff_le (P : Finset Face) :
    ENNReal.ofReal |G.coeff P| ≤ G.envelope P := by
  unfold coeff envelope absWeight
  by_cases hs : Summable (fun g : G.GroupsAt P => G.weight g.1)
  · have habs : Summable (fun g : G.GroupsAt P => |G.weight g.1|) := hs.abs
    have h1 : |∑' g : G.GroupsAt P, G.weight g.1| ≤ ∑' g : G.GroupsAt P, |G.weight g.1| := by
      have hn : Summable (fun g : G.GroupsAt P => ‖G.weight g.1‖) := by
        simpa [Real.norm_eq_abs] using habs
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    calc ENNReal.ofReal |∑' g : G.GroupsAt P, G.weight g.1|
        ≤ ENNReal.ofReal (∑' g : G.GroupsAt P, |G.weight g.1|) := ENNReal.ofReal_le_ofReal h1
      _ = ∑' g : G.GroupsAt P, ENNReal.ofReal |G.weight g.1| :=
          (ENNReal.ofReal_tsum_of_nonneg (fun g => abs_nonneg _) habs)
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

end GasData

end
end TiltedIsing.Impl.Interface.MarkedGas

/-!
## Statement

* Source: §3.3.8 [`sec:interface-perturbed-absolute-history`] (marks), Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `GasData Face`: the abstract data (components, labels, marks, footprints, weights, required components).
  The interface instance (`InterfaceMarkedGasInterface.lean`) supplies the concrete data; the hypotheses
  `compat_of_disjoint` and `req_overlap` are proved there.
* `GasData.weight_tsum_eq`, `GasData.absWeight_tsum_eq`: the primitive gas sum factorizes over groups
  (PROVEN, abstract).  Whether the gas sum equals the history sum `F^+` is the separate identity
  `InterfaceMarkedGasPrimitiveIdentity` (statement in `InterfaceMarkedGasInterface.lean`).
* `GasData.weight_eq_prod`: the activity of a group is the product over the objects of the group.
-/
