-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedUnionCoefficient
public import TiltedIsing.Impl.RG.Packet

import Mathlib.Tactic

/-!
# Exact overlapping witness insertion

The proof of Lemma 5.45 [`lem:overlapping-witness-insertion`] maps an expansion family to the subfamily meeting the witness support and
the subfamily missing it. This module builds the connected union carrier and the off-union
family predicate used by that reindexing.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical SimpleGraph TiltedIsing.Impl.Lozenge

/-- A union of a connected witness and connected patterns whose supports meet it has connected
triangle support (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem rgMergedPattern_support_connected {T : RGTorusShape}
    (W : RGTorusPattern T) (C : Finset (RGTorusPattern T))
    (hmeet : ∀ P ∈ C, ¬ Disjoint (rgTorusPatternSupport P)
      (rgTorusPatternSupport W)) :
    ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (rgTorusEdgeFamilySupport (W.1 ∪ rgPatternFamilyEdges C) : Set
        (QuotientHexVertex (rgPeriodLattice T.basis)))).Connected := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  let G := quotientHoneycomb (rgPeriodLattice T.basis)
  let S : Finset (QuotientHexVertex (rgPeriodLattice T.basis)) :=
    rgTorusPatternSupport W ∪ C.biUnion rgTorusPatternSupport
  have hsupport : rgTorusEdgeFamilySupport (W.1 ∪ rgPatternFamilyEdges C) = S := by
    ext v
    simp only [S, rgTorusPatternSupport, rgTorusEdgeFamilySupport, rgPatternFamilyEdges,
      Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨e, heW | ⟨P, hP, heP⟩, hv⟩
      · exact Or.inl ⟨e, heW, hv⟩
      · exact Or.inr ⟨P, hP, e, heP, hv⟩
    · rintro (⟨e, heW, hv⟩ | ⟨P, hP, e, heP, hv⟩)
      · exact ⟨e, Or.inl heW, hv⟩
      · exact ⟨e, Or.inr ⟨P, hP, heP⟩, hv⟩
  obtain ⟨e, he⟩ := W.2.1
  let root : QuotientHexVertex (rgPeriodLattice T.basis) := e.1.1
  have hrootW : root ∈ rgTorusPatternSupport W := by
    apply Finset.mem_biUnion.mpr
    refine ⟨e, he, ?_⟩
    simp [root, rgTorusEdgeOrbitSupport]
  have hrootS : root ∈ S := Finset.mem_union_left _ hrootW
  let GW := G.induce (rgTorusPatternSupport W : Set _)
  let H := G.induce (S : Set _)
  let fw : GW →g H :=
    { toFun := fun v => ⟨v.1, Finset.mem_union_left _ v.2⟩
      map_rel' := by intro u v huv; exact huv }
  have reachW (v : QuotientHexVertex (rgPeriodLattice T.basis))
      (hv : v ∈ rgTorusPatternSupport W) :
      H.Reachable (fw ⟨root, hrootW⟩) (fw ⟨v, hv⟩) := by
    exact (W.2.2.2.preconnected ⟨root, hrootW⟩ ⟨v, hv⟩).map fw
  have reachP (P : RGTorusPattern T) (hP : P ∈ C)
      (u v : QuotientHexVertex (rgPeriodLattice T.basis))
      (hu : u ∈ rgTorusPatternSupport P) (hv : v ∈ rgTorusPatternSupport P) :
      H.Reachable ⟨u, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, hu⟩)⟩
        ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, hv⟩)⟩ := by
    let GP := G.induce (rgTorusPatternSupport P : Set _)
    let fp : GP →g H :=
      { toFun := fun z => ⟨z.1, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨P, hP, z.2⟩)⟩
        map_rel' := by intro z z' hzz'; exact hzz' }
    exact (P.2.2.2.preconnected ⟨u, hu⟩ ⟨v, hv⟩).map fp
  have hconn : H.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨root, hrootS⟩, ?_⟩
    intro v
    rcases Finset.mem_union.mp v.2 with hvW | hvC
    · exact reachW v.1 hvW
    · obtain ⟨P, hP, hvP⟩ := Finset.mem_biUnion.mp hvC
      obtain ⟨u, huP, huW⟩ := Finset.not_disjoint_iff.mp (hmeet P hP)
      exact (reachW u huW).trans (reachP P hP u v.1 huP hvP)
  change (G.induce (rgTorusEdgeFamilySupport (W.1 ∪ rgPatternFamilyEdges C) : Set _)).Connected
  rw [hsupport]
  exact hconn

/-- The triangle support of the merged edges is the union of the witness support and the
supports of the merged patterns (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem rgMergedPattern_support_eq {T : RGTorusShape}
    (W : RGTorusPattern T) (C : Finset (RGTorusPattern T)) :
    rgTorusEdgeFamilySupport (W.1 ∪ rgPatternFamilyEdges C) =
      rgTorusPatternSupport W ∪ C.biUnion rgTorusPatternSupport := by
  ext v
  simp only [rgTorusPatternSupport, rgTorusEdgeFamilySupport, rgPatternFamilyEdges,
    Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨e, heW | ⟨P, hP, heP⟩, hv⟩
    · exact Or.inl ⟨e, heW, hv⟩
    · exact Or.inr ⟨P, hP, e, heP, hv⟩
  · rintro (⟨e, heW, hv⟩ | ⟨P, hP, e, heP, hv⟩)
    · exact ⟨e, Or.inl heW, hv⟩
    · exact ⟨e, Or.inr ⟨P, hP, heP⟩, hv⟩

/-- A source witness counted at `x,s` and occurring in `M` (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
def IsRGInsertionWitness {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) (W : RGTorusPattern T) : Prop :=
  W ∈ family ∧ x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ M.1

/-- Expansion families in `M` whose members pairwise have disjoint supports and whose
supports miss the merged support `U` (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
def IsRGInsertionRemainder {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (U : Finset (RGTorusEdgeOrbit T))
    (C : Finset (RGTorusPattern T)) : Prop :=
  (∀ P ∈ C, P.1 ⊆ M.1) ∧
  (∀ P ∈ C, ∀ Q ∈ C, P ≠ Q →
    Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport Q)) ∧
  (∀ P ∈ C, Disjoint (rgTorusPatternSupport P) (rgTorusEdgeFamilySupport U))

/-- The original expansion family split by intersection with the witness support. -/
noncomputable def rgInsertionTouchingFamily {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) (W : RGTorusPattern T) : Finset (RGTorusPattern T) :=
  C.filter (fun P => ¬ Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport W))

/-- The original expansion family members disjoint from the witness support. -/
noncomputable def rgInsertionRemainderFamily {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) (W : RGTorusPattern T) : Finset (RGTorusPattern T) :=
  C.filter (fun P => Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport W))

/-- The two support classes partition every finite expansion family. -/
theorem rgInsertion_filter_split {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) (W : RGTorusPattern T) :
    rgInsertionTouchingFamily C W ∪ rgInsertionRemainderFamily C W = C := by
  classical
  ext P
  by_cases h : Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport W) <;>
    simp [rgInsertionTouchingFamily, rgInsertionRemainderFamily, h]

/-- Original terms in `F(M) T_{x,s}(M)`: a marked witness together with an allowed expansion
family (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
abbrev RGOriginalInsertionData {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :=
  {q : RGTorusPattern T × Finset (RGTorusPattern T) //
    IsRGInsertionWitness family x s M q.1 ∧ IsAllowedRGFamily M.1 q.2}

/-- Reindexed terms after merging the witness with the expansion patterns it touches. -/
structure RGMergedInsertionData {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) where
  U : Finset (RGTorusEdgeOrbit T)
  hU_connected : IsConnectedRGPartialMatching U
  hU_subset : U ⊆ M.1
  W : RGTorusPattern T
  hW_counted : IsRGInsertionWitness family x s M W
  hW_subset : W.1 ⊆ U
  C : Finset (RGTorusPattern T)
  hC_merged : IsRGMarkedOverlapFamily W.1 U C
  R : Finset (RGTorusPattern T)
  hR_remainder : IsRGInsertionRemainder M U R

/-- Structure extensionality for merged insertion data. -/
theorem rgMergedInsertionData_ext {T : RGTorusShape}
    {family : Finset (RGTorusPattern T)}
    {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s : ℕ}
    {M : RGTorusPerfectEdgeMatching T}
    {a b : RGMergedInsertionData family x s M}
    (hU : a.U = b.U) (hW : a.W = b.W) (hC : a.C = b.C) (hR : a.R = b.R) :
    a = b := by
  cases a
  cases b
  simp_all

/-- Triangle support of a pattern is monotone under edge-set inclusion. -/
theorem rgTorusPattern_edges_support_subset {T : RGTorusShape}
    {P : RGTorusPattern T} {U : Finset (RGTorusEdgeOrbit T)}
    (hPU : P.1 ⊆ U) : rgTorusPatternSupport P ⊆ rgTorusEdgeFamilySupport U := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  exact Finset.mem_biUnion.mpr ⟨e, hPU he, hve⟩

/-- Triangle support is monotone under inclusion of edge families. -/
theorem rgTorusEdgeFamilySupport_mono {T : RGTorusShape}
    {A B : Finset (RGTorusEdgeOrbit T)} (hAB : A ⊆ B) :
    rgTorusEdgeFamilySupport A ⊆ rgTorusEdgeFamilySupport B := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  exact Finset.mem_biUnion.mpr ⟨e, hAB he, hve⟩

/-- Split an original term into its touching and off-witness families and merge the former with
the witness (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
noncomputable def mergeRGOriginalInsertionData {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T)
    (d : RGOriginalInsertionData family x s M) : RGMergedInsertionData family x s M := by
  classical
  let W := d.1.1
  let C := d.1.2
  let touching := rgInsertionTouchingFamily C W
  let remainder := rgInsertionRemainderFamily C W
  let U := W.1 ∪ rgPatternFamilyEdges touching
  have hallowed := d.2.2
  have hW := d.2.1
  have hUsub : U ⊆ M := by
    intro e he
    rcases Finset.mem_union.mp he with heW | heC
    · exact hW.2.2.2 heW
    · obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp heC
      exact (hallowed P (Finset.mem_filter.mp hP).1).1 heP
  have hmeet : ∀ P ∈ touching,
      ¬ Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport W) := by
    intro P hP
    exact (Finset.mem_filter.mp hP).2
  have hconn := rgMergedPattern_support_connected W touching hmeet
  have hUmatch : IsRGTorusEdgeMatching U := by
    intro e he f hf hef
    exact M.2.1 e (hUsub he) f (hUsub hf) hef
  have hUconnected : IsConnectedRGPartialMatching U := ⟨hUmatch, hconn⟩
  have hWsub : W.1 ⊆ U := Finset.subset_union_left
  have htouching : IsRGMarkedOverlapFamily W.1 U touching := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, he⟩)
    · intro P hP Q hQ hne
      exact (hallowed P (Finset.mem_filter.mp hP).1).2 Q
        (Finset.mem_filter.mp hQ).1 hne
    · intro P hP
      exact hmeet P hP
    · rfl
  have hremEdges : ∀ P ∈ remainder, P.1 ⊆ M := by
    intro P hP
    exact (hallowed P (Finset.mem_filter.mp hP).1).1
  have hremDisjoint : ∀ P ∈ remainder, ∀ Q ∈ remainder, P ≠ Q →
      Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport Q) := by
    intro P hP Q hQ hne
    exact (hallowed P (Finset.mem_filter.mp hP).1).2 Q
      (Finset.mem_filter.mp hQ).1 hne
  have hremSupport : ∀ P ∈ remainder,
      Disjoint (rgTorusPatternSupport P) (rgTorusEdgeFamilySupport U) := by
    intro P hP
    apply Finset.disjoint_left.mpr
    intro v hvP hvU
    rw [rgMergedPattern_support_eq] at hvU
    rcases Finset.mem_union.mp hvU with hvW | hvTouch
    · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hP).2 hvP hvW
    · obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.mp hvTouch
      have hPQ : P ≠ Q := by
        intro hEq
        subst Q
        exact (Finset.mem_filter.mp hQ).2 (Finset.mem_filter.mp hP).2
      exact Finset.disjoint_left.mp
        ((hallowed P (Finset.mem_filter.mp hP).1).2 Q
          (Finset.mem_filter.mp hQ).1 hPQ)
        hvP hvQ
  exact {
    U := U
    hU_connected := hUconnected
    hU_subset := hUsub
    W := W
    hW_counted := hW
    hW_subset := hWsub
    C := touching
    hC_merged := htouching
    R := remainder
    hR_remainder := ⟨hremEdges, hremDisjoint, hremSupport⟩
  }

/-- Recover the original witness and expansion family from the merged data. -/
noncomputable def recoverRGMergedInsertionData {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T)
    (d : RGMergedInsertionData family x s M) : RGOriginalInsertionData family x s M := by
  classical
  have hallowed : IsAllowedRGFamily M.1 (d.C ∪ d.R) := by
    intro P hP
    rcases Finset.mem_union.mp hP with hPC | hPR
    · constructor
      · intro e he
        exact d.hU_subset ((d.hC_merged.1 P hPC) he)
      · intro Q hQ hne
        rcases Finset.mem_union.mp hQ with hQC | hQR
        · exact d.hC_merged.2.1 P hPC Q hQC hne
        · apply Finset.disjoint_left.mpr
          intro v hvP hvQ
          exact (Finset.disjoint_left.mp (d.hR_remainder.2.2 Q hQR))
            hvQ (rgTorusPattern_edges_support_subset (d.hC_merged.1 P hPC) hvP)
    · constructor
      · exact d.hR_remainder.1 P hPR
      · intro Q hQ hne
        rcases Finset.mem_union.mp hQ with hQC | hQR
        · apply Finset.disjoint_left.mpr
          intro v hvP hvQ
          exact (Finset.disjoint_left.mp (d.hR_remainder.2.2 P hPR))
            hvP (rgTorusPattern_edges_support_subset (d.hC_merged.1 Q hQC) hvQ)
        · exact d.hR_remainder.2.1 P hPR Q hQR hne
  exact ⟨(d.W, d.C ∪ d.R), ⟨d.hW_counted, hallowed⟩⟩

/-- The touching/remainder split gives a bijection from original terms to merged terms
(the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
noncomputable def overlappingWitnessInsertion_mergeEquiv {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :
    RGOriginalInsertionData family x s M ≃ RGMergedInsertionData family x s M where
  toFun := mergeRGOriginalInsertionData family x s M
  invFun := recoverRGMergedInsertionData family x s M
  left_inv := by
    intro d
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change rgInsertionTouchingFamily d.1.2 d.1.1 ∪
        rgInsertionRemainderFamily d.1.2 d.1.1 = d.1.2
      exact rgInsertion_filter_split d.1.2 d.1.1
  right_inv := by
    intro d
    cases d with
    | mk U hU hUs W hW hWs C hC R hR =>
      have hRdisjointW (P : RGTorusPattern T) (hP : P ∈ R) :
          Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport W) := by
        apply Finset.disjoint_left.mpr
        intro v hvP hvW
        exact (Finset.disjoint_left.mp (hR.2.2 P hP)) hvP
          (rgTorusPattern_edges_support_subset hWs hvW)
      have htouch : rgInsertionTouchingFamily (C ∪ R) W = C := by
        ext P
        simp only [rgInsertionTouchingFamily, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hPC | hPR, hmeet⟩
          · exact hPC
          · exact False.elim (hmeet (hRdisjointW P hPR))
        · intro hPC
          exact ⟨Or.inl hPC, hC.2.2.1 P hPC⟩
      have hrem : rgInsertionRemainderFamily (C ∪ R) W = R := by
        ext P
        simp only [rgInsertionRemainderFamily, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hPC | hPR, hdis⟩
          · exact False.elim (hC.2.2.1 P hPC hdis)
          · exact hPR
        · intro hPR
          exact ⟨Or.inr hPR, hRdisjointW P hPR⟩
      apply rgMergedInsertionData_ext
      · change W.1 ∪ rgPatternFamilyEdges
          (rgInsertionTouchingFamily (C ∪ R) W) = U
        rw [htouch]
        exact hC.2.2.2
      · rfl
      · exact htouch
      · exact hrem

/-- The product of expansion coefficients attached to an original witness term. -/
def rgOriginalInsertionWeight {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ)
    {family : Finset (RGTorusPattern T)}
    {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s : ℕ}
    {M : RGTorusPerfectEdgeMatching T}
    (d : RGOriginalInsertionData family x s M) : ℝ :=
  ∏ P ∈ d.1.2, c P

/-- The merged and off-witness pattern products attached to a reindexed term. -/
def rgMergedInsertionWeight {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ)
    {family : Finset (RGTorusPattern T)}
    {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s : ℕ}
    {M : RGTorusPerfectEdgeMatching T}
    (d : RGMergedInsertionData family x s M) : ℝ :=
  (∏ P ∈ d.C, c P) * (∏ P ∈ d.R, c P)

/-- Splitting an allowed family into the members that touch the witness and the members that
miss it preserves the product of all expansion coefficients. -/
theorem rgOriginalInsertionWeight_merge {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ)
    {family : Finset (RGTorusPattern T)}
    {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s : ℕ}
    {M : RGTorusPerfectEdgeMatching T}
    (d : RGOriginalInsertionData family x s M) :
    rgMergedInsertionWeight c (mergeRGOriginalInsertionData family x s M d) =
      rgOriginalInsertionWeight c d := by
  classical
  let W := d.1.1
  let C := d.1.2
  let touching := rgInsertionTouchingFamily C W
  let remainder := rgInsertionRemainderFamily C W
  have hsplit : touching ∪ remainder = C := rgInsertion_filter_split C W
  have hdisjoint : Disjoint touching remainder := by
    apply Finset.disjoint_left.mpr
    intro P hP hQ
    exact (Finset.mem_filter.mp hP).2 (Finset.mem_filter.mp hQ).2
  change (∏ P ∈ touching, c P) * (∏ P ∈ remainder, c P) =
    ∏ P ∈ C, c P
  rw [← hsplit, Finset.prod_union hdisjoint]

/-- The merged insertion data form a finite carrier: they are determined by the four finite
coordinates `U`, `W`, `C`, and `R`, while the remaining fields are propositions. -/
noncomputable instance rgMergedInsertionDataFintype {T : RGTorusShape}
    {family : Finset (RGTorusPattern T)}
    {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s : ℕ}
    {M : RGTorusPerfectEdgeMatching T} :
    Fintype (RGMergedInsertionData family x s M) := by
  classical
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Fintype (RGTorusPattern T) := rgTorusPatternFintype T
  letI : Finite (Finset (RGTorusEdgeOrbit T) ×
      (RGTorusPattern T × (Finset (RGTorusPattern T) × Finset (RGTorusPattern T)))) :=
    inferInstance
  have hinj : Function.Injective (fun d : RGMergedInsertionData family x s M =>
      (d.U, (d.W, (d.C, d.R)))) := by
    intro a b h
    have hU : a.U = b.U := congrArg Prod.fst h
    have hW : a.W = b.W := congrArg (fun q => q.2.1) h
    have hC : a.C = b.C := congrArg (fun q => q.2.2.1) h
    have hR : a.R = b.R := congrArg (fun q => q.2.2.2) h
    exact rgMergedInsertionData_ext hU hW hC hR
  letI : Finite (RGMergedInsertionData family x s M) :=
    Finite.of_injective (fun d : RGMergedInsertionData family x s M =>
      (d.U, (d.W, (d.C, d.R)))) hinj
  exact Fintype.ofFinite _

/-- The finite weighted expansion is unchanged by the exact merging equivalence. This is the
sum-level reindexing behind the identity in the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]. -/
theorem overlappingWitnessInsertion_weightedSum {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) (c : RGTorusPattern T → ℝ) :
    (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
      ∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d := by
  classical
  let e := overlappingWitnessInsertion_mergeEquiv family x s M
  calc
    (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
        ∑ d : RGOriginalInsertionData family x s M,
          rgMergedInsertionWeight c (e d) := by
            apply Finset.sum_congr rfl
            intro d hd
            exact (rgOriginalInsertionWeight_merge c d).symm
    _ = ∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d := by
      exact Equiv.sum_comp e (fun d => rgMergedInsertionWeight c d)

/-- For each fixed matching, root and size threshold, merging the witness with the patterns it
touches is a bijection onto the reindexed data (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem overlappingWitnessInsertion_finiteDataBijection {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (_hs : 1 ≤ s)
    (M : RGTorusPerfectEdgeMatching T) (c : RGTorusPattern T → ℝ) :
    Function.Bijective (mergeRGOriginalInsertionData family x s M) ∧
      (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
        ∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d := by
  exact ⟨(overlappingWitnessInsertion_mergeEquiv family x s M).bijective,
    overlappingWitnessInsertion_weightedSum family x s M c⟩

/-- The allowed expansion families in the unused part of a perfect matching are exactly the
remainder families which miss the merged support. -/
private theorem rgAllowedComplement_iff_insertionRemainder {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (U : Finset (RGTorusEdgeOrbit T))
    (hU : U ⊆ M.1) (R : Finset (RGTorusPattern T)) :
    IsAllowedRGFamily (M.1 \ U) R ↔ IsRGInsertionRemainder M U R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro P hP e he
      exact (Finset.mem_sdiff.mp ((h P hP).1 he)).1
    · intro P hP Q hQ hne
      exact (h P hP).2 Q hQ hne
    · intro P hP
      have hPU := h P hP
      apply Finset.disjoint_left.mpr
      intro v hvP hvU
      obtain ⟨e, heP, hev⟩ := Finset.mem_biUnion.mp hvP
      obtain ⟨f, hfU, hvf⟩ := Finset.mem_biUnion.mp hvU
      have heM : e ∈ M.1 := (Finset.mem_sdiff.mp (hPU.1 heP)).1
      have heNotU : e ∉ U := (Finset.mem_sdiff.mp (hPU.1 heP)).2
      have hfM : f ∈ M.1 := hU hfU
      have hef : e ≠ f := by
        intro hef
        subst f
        exact heNotU hfU
      exact (Finset.disjoint_left.mp (M.2.1 e heM f hfM hef)) hev hvf
  · intro h
    intro P hP
    refine ⟨?_, ?_⟩
    · intro e heP
      refine Finset.mem_sdiff.mpr ⟨h.1 P hP heP, ?_⟩
      intro heU
      have hvP : e.1.1 ∈ rgTorusPatternSupport P :=
        Finset.mem_biUnion.mpr ⟨e, heP, by simp [rgTorusEdgeOrbitSupport]⟩
      have hvU : e.1.1 ∈ rgTorusEdgeFamilySupport U :=
        Finset.mem_biUnion.mpr ⟨e, heU, by simp [rgTorusEdgeOrbitSupport]⟩
      exact (Finset.disjoint_left.mp (h.2.2 P hP)) hvP hvU
    · intro Q hQ hne
      exact h.2.1 P hP Q hQ hne

/-- The connected merged edge sets which occur in the reindexing of the scalar identity. -/
private abbrev RGInsertionMergedSupports {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :=
  {U : Finset (RGTorusEdgeOrbit T) // IsConnectedRGPartialMatching U ∧ U ⊆ M.1}

private abbrev RGInsertionMarkedWitnesses {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) :=
  {W : RGTorusPattern T // W ∈ family.filter (fun W =>
    x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)}

private abbrev RGInsertionTouchingFamilies {T : RGTorusShape}
    (U : Finset (RGTorusEdgeOrbit T)) (W : RGTorusPattern T) :=
  {C : Finset (RGTorusPattern T) // C ∈
    (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U)}

private abbrev RGInsertionComplementFamilies {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (U : Finset (RGTorusEdgeOrbit T)) :=
  {R : Finset (RGTorusPattern T) // R ∈
    (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsAllowedRGFamily (M.1 \ U))}

private abbrev RGInsertionCoordinates {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :=
  Σ U : RGInsertionMergedSupports M,
    Σ W : RGInsertionMarkedWitnesses family x s U.1,
      Σ C : RGInsertionTouchingFamilies U.1 W.1,
        RGInsertionComplementFamilies M U.1

private abbrev RGInsertionOriginalWitnesses {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :=
  {W : RGTorusPattern T // W ∈ family.filter (fun W =>
    x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ M.1)}

private abbrev RGInsertionAllowedFamilies {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :=
  {C : Finset (RGTorusPattern T) // C ∈
    (Finset.univ : Finset (Finset (RGTorusPattern T))).filter (IsAllowedRGFamily M.1)}

private noncomputable def rgOriginalInsertionProductEquiv {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :
    RGOriginalInsertionData family x s M ≃
      RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M := by
  exact {
    toFun := fun d => (⟨d.1.1, by
      simpa [RGInsertionOriginalWitnesses, IsRGInsertionWitness] using d.2.1⟩,
      ⟨d.1.2, by simpa [RGInsertionAllowedFamilies] using d.2.2⟩)
    invFun := fun q => ⟨(q.1.1, q.2.1), by
      constructor
      · simp only [IsRGInsertionWitness]
        rcases Finset.mem_filter.mp q.1.2 with ⟨hfamily, hrest⟩
        exact ⟨hfamily, hrest.1, hrest.2.1, hrest.2.2⟩
      · exact (Finset.mem_filter.mp q.2.2).2⟩
    left_inv := by intro d; rfl
    right_inv := by intro q; cases q with | mk w c => rfl
  }

private noncomputable def rgMergedInsertionCoordinatesEquiv {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :
    RGMergedInsertionData family x s M ≃ RGInsertionCoordinates family x s M := by
  classical
  exact {
    toFun := fun d =>
      ⟨⟨d.U, ⟨d.hU_connected, d.hU_subset⟩⟩,
        ⟨d.W, by
          simp [RGInsertionMarkedWitnesses]
          exact ⟨d.hW_counted.1, d.hW_counted.2.1,
            d.hW_counted.2.2.1, d.hW_subset⟩⟩,
        ⟨d.C, by simpa [RGInsertionTouchingFamilies] using d.hC_merged⟩,
        ⟨d.R, by
          simpa [RGInsertionComplementFamilies] using
            (rgAllowedComplement_iff_insertionRemainder M d.U d.hU_subset d.R).2
              d.hR_remainder⟩⟩
    invFun := fun q => {
      U := q.1.1
      hU_connected := q.1.2.1
      hU_subset := q.1.2.2
      W := q.2.1.1
      hW_counted := by
        have hw := Finset.mem_filter.mp q.2.1.2
        exact ⟨hw.1, hw.2.1, hw.2.2.1,
          Finset.Subset.trans hw.2.2.2 q.1.2.2⟩
      hW_subset := (Finset.mem_filter.mp q.2.1.2).2.2.2
      C := q.2.2.1.1
      hC_merged := by simpa [RGInsertionTouchingFamilies] using
        (Finset.mem_filter.mp q.2.2.1.2).2
      R := q.2.2.2.1
      hR_remainder := (rgAllowedComplement_iff_insertionRemainder M q.1.1
        q.1.2.2 q.2.2.2.1).1 (by
          simpa [RGInsertionComplementFamilies] using
            (Finset.mem_filter.mp q.2.2.2.2).2)
    }
    left_inv := by
      intro d
      exact rgMergedInsertionData_ext rfl rfl rfl rfl
    right_inv := by
      intro q
      rcases q with ⟨⟨U, hU⟩, ⟨W, hW⟩, ⟨C, hC⟩, ⟨R, hR⟩⟩
      rfl
  }

/-- The original witness/family sum is exactly the product of the named matching completion and
the named witness count. -/
private theorem rgOriginalInsertion_sum_eq_completion_mul_count {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) (c : RGTorusPattern T → ℝ) :
    (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
      rgTorusPatternCompletion c M.1 * interactingWitnessCount family x s M.1 := by
  classical
  let e := rgOriginalInsertionProductEquiv family x s M
  let f : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M → ℝ :=
    fun q => ∏ P ∈ q.2.1, c P
  have hsum :
      (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
        ∑ q : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M, f q := by
    calc
      _ = ∑ d : RGOriginalInsertionData family x s M, f (e d) := by
        apply Finset.sum_congr rfl
        intro d hd
        rfl
      _ = _ := Equiv.sum_comp e f
  have hfactor :
      (∑ q : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M, f q) =
        (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) *
          ∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _w : RGInsertionOriginalWitnesses family x s M,
            (1 : ℝ) * ∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P := by
        apply Finset.sum_congr rfl
        intro w hw
        simp [f]
      _ = _ := by rw [Finset.sum_mul]
  have hcomp :
      (∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P) =
        rgTorusPatternCompletion c M.1 := by
    unfold rgTorusPatternCompletion
    symm
    exact Finset.sum_subtype
      (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsAllowedRGFamily M.1))
      (by intro C; rfl)
      (fun C => ∏ P ∈ C, c P)
  have hcount :
      (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) =
        interactingWitnessCount family x s M.1 := by
    let S := family.filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ M.1)
    let B := family.filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W)
    have hS : S = B.filter (fun W => W.1 ⊆ M.1) := by
      ext W
      simp [S, B, and_assoc]
    calc
      (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) =
          ∑ W ∈ S, (1 : ℝ) := by
        symm
        exact Finset.sum_subtype S (by intro W; rfl) (fun _ => 1)
      _ = ∑ W ∈ B.filter (fun W => W.1 ⊆ M.1), (1 : ℝ) := by rw [hS]
      _ = interactingWitnessCount family x s M.1 := by
        unfold interactingWitnessCount interactingWitnessOccurs
        simp only [B]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro W hW
        simp
  calc
    (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
        ∑ q : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M, f q :=
      hsum
    _ = (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) *
          ∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P := hfactor
    _ = rgTorusPatternCompletion c M.1 * interactingWitnessCount family x s M.1 := by
      rw [hcomp, hcount]
      ring

/-- The merged-data sum is the named marked-union coefficient times the completion on the
complementary matching (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
private theorem rgMergedInsertion_sum_eq_markedUnion_mul_completion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (s : ℕ) (hs : 1 ≤ s) (M : RGTorusPerfectEdgeMatching T) :
    (∑ d : RGMergedInsertionData (marked.marked β ξ T hT) x s M,
      rgMergedInsertionWeight (D.torusCoefficient β ξ T hT) d) =
      ∑ U : RGInsertionMergedSupports M,
        markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
          rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U.1) := by
  classical
  let family := marked.marked β ξ T hT
  let c := D.torusCoefficient β ξ T hT
  let e := rgMergedInsertionCoordinatesEquiv family x s M
  have hmark (U : RGInsertionMergedSupports M) :
      (∑ W : RGInsertionMarkedWitnesses family x s U.1,
        ∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) =
        markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 := by
    unfold markedUnionCoefficient
    have hinner (W : RGTorusPattern T) :
        (∑ C : RGInsertionTouchingFamilies U.1 W, ∏ P ∈ C.1, c P) =
          ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
              (IsRGMarkedOverlapFamily W.1 U.1),
            ∏ P ∈ C, c P := by
      symm
      exact Finset.sum_subtype
        (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
          (IsRGMarkedOverlapFamily W.1 U.1))
        (by intro C; rfl)
        (fun C => ∏ P ∈ C, c P)
    calc
      (∑ W : RGInsertionMarkedWitnesses family x s U.1,
        ∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) =
          ∑ W : RGInsertionMarkedWitnesses family x s U.1,
            ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
                (IsRGMarkedOverlapFamily W.1 U.1),
              ∏ P ∈ C, c P := by
        apply Finset.sum_congr rfl
        intro W hW
        simpa [c] using hinner W
      _ =
          ∑ W ∈ family.filter (fun W =>
              x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U.1),
            ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
                (IsRGMarkedOverlapFamily W.1 U.1),
              ∏ P ∈ C, c P := by
        symm
        exact Finset.sum_subtype
          (s := family.filter (fun W =>
            x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U.1))
          (by intro W; rfl)
          (fun W => ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
            (IsRGMarkedOverlapFamily W.1 U.1), ∏ P ∈ C, c P)
      _ = _ := by simpa [family, c]
  have hcomp (U : RGInsertionMergedSupports M) :
      (∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P) =
        rgTorusPatternCompletion c (M.1 \ U.1) := by
    unfold rgTorusPatternCompletion
    symm
    exact Finset.sum_subtype
      (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsAllowedRGFamily (M.1 \ U.1)))
      (by intro R; rfl)
      (fun R => ∏ P ∈ R, c P)
  have hcoordinate :
      (∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d) =
        ∑ U : RGInsertionMergedSupports M,
          ∑ W : RGInsertionMarkedWitnesses family x s U.1,
            ∑ C : RGInsertionTouchingFamilies U.1 W.1,
              ∑ R : RGInsertionComplementFamilies M U.1,
                (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P) := by
    calc
      _ = ∑ q : RGInsertionCoordinates family x s M,
            rgMergedInsertionWeight c (e.symm q) := by
        exact (Equiv.sum_comp e.symm (fun d => rgMergedInsertionWeight c d)).symm
      _ = ∑ U : RGInsertionMergedSupports M,
            ∑ W : RGInsertionMarkedWitnesses family x s U.1,
              ∑ C : RGInsertionTouchingFamilies U.1 W.1,
                ∑ R : RGInsertionComplementFamilies M U.1,
                  (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P) := by
        simp only [RGInsertionCoordinates, Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro U hU
        apply Finset.sum_congr rfl
        intro W hW
        apply Finset.sum_congr rfl
        intro C hC
        apply Finset.sum_congr rfl
        intro R hR
        rfl
  calc
    (∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d) =
        ∑ U : RGInsertionMergedSupports M,
          ∑ W : RGInsertionMarkedWitnesses family x s U.1,
            ∑ C : RGInsertionTouchingFamilies U.1 W.1,
              ∑ R : RGInsertionComplementFamilies M U.1,
                (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P) := hcoordinate
    _ = ∑ U : RGInsertionMergedSupports M,
          markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion c (M.1 \ U.1) := by
      apply Finset.sum_congr rfl
      intro U hU
      calc
        (∑ W : RGInsertionMarkedWitnesses family x s U.1,
          ∑ C : RGInsertionTouchingFamilies U.1 W.1,
            ∑ R : RGInsertionComplementFamilies M U.1,
              (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P)) =
            ∑ W : RGInsertionMarkedWitnesses family x s U.1,
              ∑ C : RGInsertionTouchingFamilies U.1 W.1,
                (∏ P ∈ C.1, c P) *
                  ∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P := by
          simp only [← Finset.mul_sum]
        _ = (∑ W : RGInsertionMarkedWitnesses family x s U.1,
              (∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) *
                ∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P) := by
          apply Finset.sum_congr rfl
          intro W hW
          exact (Finset.sum_mul _ _ _).symm
        _ = (∑ W : RGInsertionMarkedWitnesses family x s U.1,
              ∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) *
              ∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P := by
          exact (Finset.sum_mul _ _ _).symm
        _ = markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
              rgTorusPatternCompletion c (M.1 \ U.1) := by rw [hmark U, hcomp U]

/-! ### Helper statement — finite-data bijection

`overlappingWitnessInsertion_finiteDataBijection` proves bijectivity of the combinatorial
reindexing and preservation of the finite product weight. The target theorem below identifies
the resulting sums with the named completion, witness count and marked-union coefficient.
-/

/-- The matching identity in the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`], using the repository's named pattern completion,
witness count and marked-union coefficient. -/
theorem overlappingWitnessInsertion_mergeBijection
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (M : RGTorusPerfectEdgeMatching T) :
    Function.Bijective
        (mergeRGOriginalInsertionData (marked.marked β ξ T hT) x s M) ∧
      rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
          interactingWitnessCount (marked.marked β ξ T hT) x s M.1 =
        ∑ U : {U : Finset (RGTorusEdgeOrbit T) //
            IsConnectedRGPartialMatching U ∧ U ⊆ M.1},
          markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U.1) := by
  classical
  let family := marked.marked β ξ T hT
  let c := D.torusCoefficient β ξ T hT
  constructor
  · exact (overlappingWitnessInsertion_mergeEquiv family x s M).bijective
  · calc
      rgTorusPatternCompletion c M.1 * interactingWitnessCount family x s M.1 =
          ∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d :=
        (rgOriginalInsertion_sum_eq_completion_mul_count family x s M c).symm
      _ = ∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d :=
        overlappingWitnessInsertion_weightedSum family x s M c
      _ = ∑ U : {U : Finset (RGTorusEdgeOrbit T) //
            IsConnectedRGPartialMatching U ∧ U ⊆ M.1},
            markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
              rgTorusPatternCompletion c (M.1 \ U.1) := by
        simpa [RGInsertionMergedSupports, family, c] using
          rgMergedInsertion_sum_eq_markedUnion_mul_completion D marked β hβ ξ hξ hT x s hs M

/-! ### Statement — `lem:overlapping-witness-insertion#merge-bijection`

Lean statement, verbatim:

```lean
theorem overlappingWitnessInsertion_mergeBijection
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (M : RGTorusPerfectEdgeMatching T) :
    Function.Bijective
        (mergeRGOriginalInsertionData (marked.marked β ξ T hT) x s M) ∧
      rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
          interactingWitnessCount (marked.marked β ξ T hT) x s M.1 =
        ∑ U : {U : Finset (RGTorusEdgeOrbit T) //
            IsConnectedRGPartialMatching U ∧ U ⊆ M.1},
          markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U.1)
```

* Source coefficient-family hypothesis `def:rg-admissible`: `D : RGAdmissible Ξ`.
* Source marked-family hypothesis `it:rg-marked`: `marked : RGMarkedWitnessBounds D`, whose
  `marked.marked β ξ T hT` is `scW_N`.
* The source coefficient `c(P)` used by `F(M)` and `b_{x,s}(U)` is
  `D.torusCoefficient β ξ T hT`.
* Source parameters `β`, `ξ`, and `T` lie in their admissible sets via `hβ`, `hξ`, and `hT`.
* Source root and threshold quantifiers are `x` and `s` with `hs : 1 ≤ s`; the witness clauses
  for membership in `scW_N`, root membership, size threshold, and containment in `M` are
  `IsRGInsertionWitness`.
* The universal matching quantifier is `M : RGTorusPerfectEdgeMatching T`.
* The source expansion family in `F(M)` is summed by `rgTorusPatternCompletion` over
  `IsAllowedRGFamily M.1`.
* The source map conclusion is the first conjunct: split/merge is bijective; merged objects
  have connected `U ⊆ M`, touching patterns whose union with the witness is `U`, and a
  pairwise disjoint remainder in `M \ U` missing `S(U)`.
* The source scalar conclusion is the second conjunct: `F(M) T_{x,s}(M)` equals the sum of
  `b_{x,s}(U)` times the named completion on the complementary matching.

-/

end TiltedIsing.Impl.RG

end
