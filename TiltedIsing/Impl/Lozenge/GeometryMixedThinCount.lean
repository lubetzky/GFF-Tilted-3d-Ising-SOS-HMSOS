-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarSplit
public import TiltedIsing.Impl.Combinatorics.ConnectedSets

/-!
# Rooted thin-pattern count

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: enumerate the triangle-support animal in the 3-regular honeycomb, then its edge subsets. The count deliberately
includes all ordered edge subsets, hence bounds all matching patterns.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Combinatorics TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Rooted honeycomb supports of size at most M (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def rootedHoneycombSupportsUpTo (root : HexVertex) (M : ℕ) : Finset (Finset HexVertex) :=
  (Finset.range (M+1)).biUnion fun m =>
    (rootedConnectedVertexSets_finite honeycomb root m).toFinset

theorem rootedHoneycombSupportsUpTo_card (root : HexVertex) (M : ℕ) (hM : 1 ≤ M) :
    (rootedHoneycombSupportsUpTo root M).card ≤ 18 ^ M := by
  have hcard : (rootedHoneycombSupportsUpTo root M).card ≤ (M+1) * 9 ^ M := by
    apply Finset.card_biUnion_le.trans
    calc
      _ = ∑ m ∈ Finset.range (M+1), (rootedConnectedVertexSets honeycomb root m).ncard := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (Set.ncard_eq_toFinset_card _ (rootedConnectedVertexSets_finite honeycomb root m)).symm
      _ ≤ ∑ _m ∈ Finset.range (M+1), 9 ^ M := by
        apply Finset.sum_le_sum
        intro m hm
        have hcount := rootedConnectedSetCount honeycomb 3 (fun v =>
          ⟨(honeycomb.neighborSet v).toFinite,by
            rw [SimpleGraph.ncard_neighborSet]
            exact (honeycomb_isThreeRegular v).le⟩) root m
        apply hcount.trans
        calc
          3 ^ (2 * (m-1)) = 9 ^ (m-1) := by rw [show 9 = 3 ^ 2 by norm_num,← pow_mul]
          _ ≤ 9 ^ M := Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hm; omega)
      _ = _ := by simp
  have hplus : M+1 ≤ 2 ^ M := by
    have hh : M < 2 ^ M := Nat.lt_two_pow_self
    omega
  calc
    _ ≤ (M+1) * 9 ^ M := hcard
    _ ≤ 2 ^ M * 9 ^ M := Nat.mul_le_mul_right _ hplus
    _ = 18 ^ M := by rw [← Nat.mul_pow]

/-- All honeycomb edges starting at one of V's triangles, on the
existing ordered edge carrier (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def honeycombEdgesFrom (V : Finset HexVertex) : Finset (HexVertex × HexVertex) :=
  V.biUnion fun v => ((honeycomb.neighborSet v).toFinite.toFinset).image (fun w => (v,w))

theorem honeycombEdgesFrom_card (V : Finset HexVertex) : (honeycombEdgesFrom V).card ≤ 3 * V.card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ V, 3 := by
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.card_image_le.trans
      rw [← Set.ncard_eq_toFinset_card _ (honeycomb.neighborSet v).toFinite,
        SimpleGraph.ncard_neighborSet, honeycomb_isThreeRegular v]
    _ = _ := by simp [Nat.mul_comm]

/-- A finite code family containing every rooted connected pattern
with at most M triangles (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def rootedHoneycombPatternCodes (root : HexVertex) (M : ℕ) :
    Finset (Finset (HexVertex × HexVertex)) :=
  (rootedHoneycombSupportsUpTo root M).biUnion fun V => (honeycombEdgesFrom V).powerset

theorem rootedHoneycombPatternCodes_card (root : HexVertex) (M : ℕ) (hM : 1 ≤ M) :
    (rootedHoneycombPatternCodes root M).card ≤ 144 ^ M := by
  apply Finset.card_biUnion_le.trans
  calc
    _ = ∑ V ∈ rootedHoneycombSupportsUpTo root M, 2 ^ (honeycombEdgesFrom V).card := by
      simp only [Finset.card_powerset]
    _ ≤ ∑ _V ∈ rootedHoneycombSupportsUpTo root M, 2 ^ (3*M) := by
      apply Finset.sum_le_sum
      intro V hV
      obtain ⟨m,hm,hV⟩ := Finset.mem_biUnion.mp hV
      have hv := (Set.Finite.mem_toFinset _).mp hV
      have hmM : m ≤ M := by have := Finset.mem_range.mp hm; omega
      exact Nat.pow_le_pow_right (by decide)
        ((honeycombEdgesFrom_card V).trans (by rw [hv.1]; omega))
    _ ≤ 18 ^ M * 2 ^ (3*M) := by
      simp only [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (rootedHoneycombSupportsUpTo_card root M hM)
    _ = 144 ^ M := by
      rw [pow_mul,← Nat.mul_pow]
      norm_num

/-- Rooted thin coefficient patterns, with duplicates removed across
all monotone reference tilings (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def rootedMixedThinPatterns (β : ℝ) (hR : 2 ≤ historyRadius β) (root : HexVertex) (s : ℕ) :
    Set (Finset (HexVertex × HexVertex)) :=
  {P | P.card = s ∧ root ∈ triangleSupport P ∧
    (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected ∧
    ∃ φ : PlanarFootprintReference, (P : Set _) ⊆ φ.tiling ∧ mixedThinCoefficient φ β hR P ≠ 0}

theorem rootedMixedThinPatterns_subset_codes (β : ℝ) (hR : 2 ≤ historyRadius β)
    (root : HexVertex) (s : ℕ) :
    rootedMixedThinPatterns β hR root s ⊆ (rootedHoneycombPatternCodes root (2*s) : Set _) := by
  intro P hP
  obtain ⟨hcard,hroot,hconn,φ,hφ,hthin⟩ := hP
  apply Finset.mem_biUnion.mpr
  refine ⟨triangleSupport P,?_,Finset.mem_powerset.mpr ?_⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨(triangleSupport P).card,Finset.mem_range.mpr ?_,?_⟩
    · have hh := card_triangleSupport_le P
      omega
    · apply (Set.Finite.mem_toFinset _).mpr
      exact ⟨rfl,hroot,hconn⟩
  · intro e he
    apply Finset.mem_biUnion.mpr
    refine ⟨e.1,(mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩,?_⟩
    apply Finset.mem_image.mpr
    exact ⟨e.2,(Set.Finite.mem_toFinset _).mpr (φ.isPerfectMatching.1 e (hφ he)),rfl⟩

/-- `prop:mixed-envelopes#thin-count`, the proof of Proposition 3.12 [`prop:mixed-envelopes`]: one absolute
constant bounds rooted thin patterns, uniformly in β and the root,
with no defect-decomposition labels in the counted family. -/
theorem mixedEnvelopes_thinCount :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (β : ℝ) (hR : 2 ≤ historyRadius β) (root : HexVertex) (s : ℕ),
      (rootedMixedThinPatterns β hR root s).Finite ∧
      (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s := by
  refine ⟨20736,by norm_num,?_⟩
  intro β hR root s
  have hsub := rootedMixedThinPatterns_subset_codes β hR root s
  have hf := (rootedHoneycombPatternCodes root (2*s)).finite_toSet.subset hsub
  refine ⟨hf,?_⟩
  by_cases hs : s = 0
  · subst s
    have he : rootedMixedThinPatterns β hR root 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hP0 : P = ∅ := Finset.card_eq_zero.mp hP.1
      simpa [hP0,triangleSupport] using hP.2.1
    simp [he]
  · apply (Set.ncard_le_ncard hsub (rootedHoneycombPatternCodes root (2*s)).finite_toSet).trans
    have hc := rootedHoneycombPatternCodes_card root (2*s) (by omega)
    simpa [pow_mul,show (144 : ℕ)^2 = 20736 by norm_num] using hc

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:mixed-envelopes#thin-count`

```lean
theorem mixedEnvelopes_thinCount :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (β : ℝ) (hR : 2 ≤ historyRadius β) (root : HexVertex) (s : ℕ),
      (rootedMixedThinPatterns β hR root s).Finite ∧
      (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s
```

* One absolute rooted-count constant: `∃ C₀ : ℕ`, `1 ≤ C₀`, before β, root, and size s.
* Fixed source scales and arbitrary root: `β`, `hR`, `root`; rooting at any specified honeycomb triangle is allowed.
* Every size: `s : ℕ`, including zero, whose rooted family is empty.
* Source family: `rootedMixedThinPatterns` is a set of actual patterns P with P.card=s, containing the root, connected, and having a nonzero actual thin coefficient in some monotone reference containing P.
* Independence of decomposition labels and duplicate removal across references: the counted carrier is a Set of the actual `Finset (HexVertex × HexVertex)` patterns, with reference existence in a proposition.
* Finiteness is proved explicitly, avoiding the junk-value behavior of ncard on an infinite set.
* Source conclusion: `ncard ≤ C₀ ^ s`.
* The proof supplies `C₀ = 20736`, by bounded-degree triangle animals and all possible ordered edge subsets on their supports; no second honeycomb or lozenge carrier is introduced.
-/
