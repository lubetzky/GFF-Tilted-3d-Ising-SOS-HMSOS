-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinMatching

import Mathlib.Tactic

/-!
# Forced labelled edges in the torus Gaussian matching sum

This module replaces the black rows selected by an inserted edge list with their exact labelled
edge, so parallel quotient edges remain distinguished (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open Classical

/-- Edge weights after fixing the labelled edges in an insertion list. -/
noncomputable def rgBerezinForcedEdgeWeight {T : RGTorusShape}
    (l : List (RGTorusEdgeOrbit T)) (a : RGTorusEdgeOrbit T → ℂ)
    (e : RGTorusEdgeOrbit T) : ℂ :=
  if ∃ f ∈ l, (rgBerezinOrbitPair f).1 = (rgBerezinOrbitPair e).1 then
    if e ∈ l then 1 else 0
  else a e

private theorem rgBerezinForcedEdgeWeight_eq_one_of_mem {T : RGTorusShape}
    {l : List (RGTorusEdgeOrbit T)} (a : RGTorusEdgeOrbit T → ℂ)
    {e : RGTorusEdgeOrbit T} (he : e ∈ l) :
    rgBerezinForcedEdgeWeight l a e = 1 := by
  have hrow : ∃ f ∈ l, (rgBerezinOrbitPair f).1 = (rgBerezinOrbitPair e).1 :=
    ⟨e, he, rfl⟩
  simp [rgBerezinForcedEdgeWeight, he, hrow]

private theorem rgBerezinForcedEdgeWeight_eq_zero_of_row_mem_not_mem {T : RGTorusShape}
    {l : List (RGTorusEdgeOrbit T)} (a : RGTorusEdgeOrbit T → ℂ)
    {e : RGTorusEdgeOrbit T}
    (hrow : ∃ f ∈ l, (rgBerezinOrbitPair f).1 = (rgBerezinOrbitPair e).1)
    (he : e ∉ l) : rgBerezinForcedEdgeWeight l a e = 0 := by
  simp [rgBerezinForcedEdgeWeight, hrow, he]

private theorem rgBerezinForcedEdgeWeight_eq_of_no_row {T : RGTorusShape}
    {l : List (RGTorusEdgeOrbit T)} (a : RGTorusEdgeOrbit T → ℂ)
    {e : RGTorusEdgeOrbit T}
    (hrow : ¬ ∃ f ∈ l, (rgBerezinOrbitPair f).1 = (rgBerezinOrbitPair e).1) :
    rgBerezinForcedEdgeWeight l a e = a e := by
  simp [rgBerezinForcedEdgeWeight, hrow]

private theorem rgBerezin_edge_eq_of_mem_same_black {T : RGTorusShape}
    {l : List (RGTorusEdgeOrbit T)}
    (hl : ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup)
    {e f : RGTorusEdgeOrbit T} (he : e ∈ l) (hf : f ∈ l)
    (hrow : (rgBerezinOrbitPair e).1 = (rgBerezinOrbitPair f).1) : e = f := by
  induction l generalizing e f with
  | nil => simp at he
  | cons g l ih =>
      simp only [List.map_cons, List.nodup_cons] at hl
      simp only [List.mem_cons] at he hf
      rcases he with rfl | he
      · rcases hf with rfl | hf
        · rfl
        · exact False.elim (hl.1 (List.mem_map.mpr ⟨rgBerezinOrbitPair f,
            List.mem_map.mpr ⟨f, hf, rfl⟩, hrow.symm⟩))
      · rcases hf with rfl | hf
        · exact False.elim (hl.1 (List.mem_map.mpr ⟨rgBerezinOrbitPair e,
            List.mem_map.mpr ⟨e, he, rfl⟩, hrow⟩))
        · exact ih hl.2 he hf hrow

/-- Row replacement by inserted pairs is the edge kernel with exactly those labelled edges
forced to coefficient one. -/
theorem rgBerezin_pairRows_eq_forcedWeightedKernel {T : RGTorusShape}
    (l : List (RGTorusEdgeOrbit T))
    (hl : ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup)
    (a : RGTorusEdgeOrbit T → ℂ) :
    pairRows (l.map rgBerezinOrbitPair) (rgBerezinWeightedKernel a) =
      rgBerezinWeightedKernel (rgBerezinForcedEdgeWeight l a) := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  ext b v
  by_cases hb : b ∈ (l.map rgBerezinOrbitPair).map Prod.fst
  · obtain ⟨p, hp, hrow⟩ := List.mem_map.mp hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have heq : rgBerezinEdgeAt b e.2 = e := by
      exact (rgBerezinEdgeAt_eq_of_black e b hrow).symm
    have hforce (r : Fin 3) :
        rgBerezinForcedEdgeWeight l a (rgBerezinEdgeAt b r) =
          if r = e.2 then 1 else 0 := by
      by_cases hr : rgBerezinEdgeAt b r ∈ l
      · have hsame := rgBerezin_edge_eq_of_mem_same_black hl hr he
          (rgBerezinEdgeAt_black b r |>.trans hrow.symm)
        have hrEq : r = e.2 := by
          have h := congrArg Prod.snd hsame
          simpa [rgBerezinEdgeAt] using h
        subst r
        rw [heq] at hr
        simpa [heq] using rgBerezinForcedEdgeWeight_eq_one_of_mem a hr
      · have hdir : r ≠ e.2 := by
          intro heqdir
          subst r
          rw [heq] at hr
          exact hr he
        have hforced : ∃ f ∈ l,
            (rgBerezinOrbitPair f).1 =
              (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).1 := by
          exact ⟨e, he, by rw [hrow, rgBerezinEdgeAt_black]⟩
        rw [if_neg hdir]
        exact rgBerezinForcedEdgeWeight_eq_zero_of_row_mem_not_mem a hforced hr
    have hsum : (∑ r : Fin 3,
        if (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).2 = v then
          rgBerezinForcedEdgeWeight l a (rgBerezinEdgeAt b r) else 0) =
        if (rgBerezinOrbitPair e).2 = v then 1 else 0 := by
      rw [Finset.sum_eq_single e.2]
      · rw [heq, rgBerezinForcedEdgeWeight_eq_one_of_mem a he]
      · intro r hr hne
        simp [hforce r, hne]
      · simp
    calc
      pairRows (l.map rgBerezinOrbitPair) (rgBerezinWeightedKernel a) b v =
          ((Pi.single (rgBerezinOrbitPair e).2 (1 : ℂ) :
            Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) v) := by
            have hrowFun := congrArg
              (fun i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) =>
                pairRows (l.map rgBerezinOrbitPair) (rgBerezinWeightedKernel a) i)
              hrow.symm
            have hreplace : pairRows (l.map rgBerezinOrbitPair)
                (rgBerezinWeightedKernel a) (rgBerezinOrbitPair e).1 =
                  (Pi.single (rgBerezinOrbitPair e).2 (1 : ℂ) :
                    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) :=
              pairRows_apply_of_mem (l.map rgBerezinOrbitPair) hl
              (rgBerezinWeightedKernel a) (rgBerezinOrbitPair e)
              (List.mem_map.mpr ⟨e, he, rfl⟩)
            calc
              pairRows (l.map rgBerezinOrbitPair) (rgBerezinWeightedKernel a) b v =
                  pairRows (l.map rgBerezinOrbitPair) (rgBerezinWeightedKernel a)
                    (rgBerezinOrbitPair e).1 v := congrFun hrowFun v
              _ = ((Pi.single (rgBerezinOrbitPair e).2 (1 : ℂ) :
                    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) v) :=
                    congrFun hreplace v
      _ = if (rgBerezinOrbitPair e).2 = v then 1 else 0 := by
            simp [Pi.single_apply, eq_comm]
      _ = rgBerezinWeightedKernel (rgBerezinForcedEdgeWeight l a) b v := by
            exact hsum.symm
  · have hnot : b ∉ (l.map rgBerezinOrbitPair).map Prod.fst := hb
    have hrow (r : Fin 3) :
        (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).1 ∉
          (l.map rgBerezinOrbitPair).map Prod.fst := by
      simpa [rgBerezinEdgeAt_black] using hnot
    have hnotedge (r : Fin 3) : rgBerezinEdgeAt b r ∉ l := by
      intro he
      have hforced : (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).1 ∈
          (l.map rgBerezinOrbitPair).map Prod.fst := by
        exact List.mem_map.mpr ⟨rgBerezinOrbitPair (rgBerezinEdgeAt b r),
          List.mem_map.mpr ⟨rgBerezinEdgeAt b r, he, rfl⟩, rfl⟩
      exact hrow r hforced
    rw [pairRows_apply_of_not_mem (l.map rgBerezinOrbitPair)
      (rgBerezinWeightedKernel a) b hnot]
    change rgBerezinWeightedKernel a b v =
      rgBerezinWeightedKernel (rgBerezinForcedEdgeWeight l a) b v
    simp only [rgBerezinWeightedKernel]
    apply Finset.sum_congr rfl
    intro r hr
    have hnoForced : ¬ ∃ e ∈ l,
        (rgBerezinOrbitPair e).1 =
          (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).1 := by
      intro h
      obtain ⟨e, he, heq⟩ := h
      have hmem : b ∈ (l.map rgBerezinOrbitPair).map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨rgBerezinOrbitPair e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
        simpa [rgBerezinEdgeAt_black] using heq
      exact hnot hmem
    rw [rgBerezinForcedEdgeWeight_eq_of_no_row a hnoForced]

private theorem rgBerezin_edgeList_rows_nodup_implies_nodup {T : RGTorusShape}
    {l : List (RGTorusEdgeOrbit T)}
    (hl : ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.nodup_cons] at hl
      refine List.nodup_cons.mpr ⟨?_, ih hl.2⟩
      intro he
      have hmem : (rgBerezinOrbitPair e).1 ∈ (l.map rgBerezinOrbitPair).map Prod.fst := by
        exact List.mem_map.mpr ⟨rgBerezinOrbitPair e,
          List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
      exact hl.1 hmem

private theorem rgBerezinMatching_edge_unique_same_black {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) {e f : RGTorusEdgeOrbit T}
    (he : e ∈ M.1) (hf : f ∈ M.1)
    (hrow : (rgBerezinOrbitPair e).1 = (rgBerezinOrbitPair f).1) : e = f := by
  by_contra hne
  have hdisj := M.2.1 e he f hf hne
  have hcoord : e.1.1.1 = f.1.1.1 := by
    have h := congrArg (rgBerezinCoordinateIndex T) hrow
    simpa [rgBerezinOrbitPair, rgBerezinBlackEndpoint] using h
  have hcolor : e.1.1.2 = f.1.1.2 := by
    exact e.1.2.trans f.1.2.symm
  have hblack : e.1.1 = f.1.1 := Prod.ext hcoord hcolor
  have heV : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hfV : e.1.1 ∈ rgTorusEdgeOrbitSupport f := by
    rw [hblack]
    simp [rgTorusEdgeOrbitSupport]
  exact (Finset.disjoint_left.mp hdisj) heV hfV

private theorem rgBerezin_edgeList_weight_product_forced {T : RGTorusShape}
    (l : List (RGTorusEdgeOrbit T))
    (hl : ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup)
    (a : RGTorusEdgeOrbit T → ℂ) (M : RGTorusPerfectEdgeMatching T) :
    (l.map a).prod * rgBerezinWeightedMatchingEdgeWeight
        (rgBerezinForcedEdgeWeight l a) M =
      if ∀ e ∈ l, e ∈ M.1 then ∏ e ∈ M.1, a e else 0 := by
  classical
  let E := l.toFinset
  have hnodup : l.Nodup := rgBerezin_edgeList_rows_nodup_implies_nodup hl
  have hlistProd : (l.map a).prod = ∏ e ∈ E, a e := by
    rw [← List.prod_toFinset a hnodup]
  by_cases hcontains : ∀ e ∈ l, e ∈ M.1
  · have hsubset : E ⊆ M.1 := by
      intro e he
      exact hcontains e (List.mem_toFinset.mp he)
    have hforcedE : ∏ e ∈ E, rgBerezinForcedEdgeWeight l a e = 1 := by
      apply Finset.prod_eq_one
      intro e he
      exact rgBerezinForcedEdgeWeight_eq_one_of_mem a
        (List.mem_toFinset.mp he)
    have hfree : ∀ e ∈ M.1 \ E, rgBerezinForcedEdgeWeight l a e = a e := by
      intro e he
      have heM : e ∈ M.1 := (Finset.mem_sdiff.mp he).1
      have heNotE : e ∉ E := (Finset.mem_sdiff.mp he).2
      have hno : ¬ ∃ f ∈ l, (rgBerezinOrbitPair f).1 = (rgBerezinOrbitPair e).1 := by
        rintro ⟨f, hf, hrow⟩
        have hfM : f ∈ M.1 := hcontains f hf
        have hef := rgBerezinMatching_edge_unique_same_black M heM hfM hrow.symm
        exact heNotE (by rw [hef]; exact List.mem_toFinset.mpr hf)
      exact rgBerezinForcedEdgeWeight_eq_of_no_row a hno
    have hforcedM : rgBerezinWeightedMatchingEdgeWeight
        (rgBerezinForcedEdgeWeight l a) M = ∏ e ∈ M.1 \ E, a e := by
      unfold rgBerezinWeightedMatchingEdgeWeight
      have hsplit := Finset.prod_sdiff (s₁ := E) (s₂ := M.1)
        (f := rgBerezinForcedEdgeWeight l a) hsubset
      rw [hforcedE, mul_one] at hsplit
      rw [hsplit.symm]
      apply Finset.prod_congr rfl
      intro e he
      exact hfree e he
    rw [if_pos hcontains, hlistProd, hforcedM]
    calc
      (∏ e ∈ E, a e) * ∏ e ∈ M.1 \ E, a e =
          (∏ e ∈ M.1 \ E, a e) * ∏ e ∈ E, a e := by ring
      _ = ∏ e ∈ M.1, a e :=
        Finset.prod_sdiff (s₁ := E) (s₂ := M.1) (f := a) hsubset
  · have hbad : ∃ e ∈ l, e ∉ M.1 := by
      push Not at hcontains
      exact hcontains
    obtain ⟨e, he, heM⟩ := hbad
    obtain ⟨f, hf, hrow⟩ := rgBerezinMatching_edge_exists M
      (rgBerezinOrbitPair e).1
    have hrowEf : (rgBerezinOrbitPair e).1 = (rgBerezinOrbitPair f).1 := hrow.symm
    have hfnot : f ∉ l := by
      intro hfl
      have hfe := rgBerezin_edge_eq_of_mem_same_black hl he hfl hrowEf
      have hfeM : e ∈ M.1 := hfe.symm ▸ hf
      exact heM hfeM
    have hzero : rgBerezinForcedEdgeWeight l a f = 0 :=
      rgBerezinForcedEdgeWeight_eq_zero_of_row_mem_not_mem a
        ⟨e, he, hrowEf⟩ hfnot
    have hprodZero : rgBerezinWeightedMatchingEdgeWeight
        (rgBerezinForcedEdgeWeight l a) M = 0 := by
      unfold rgBerezinWeightedMatchingEdgeWeight
      exact Finset.prod_eq_zero hf hzero
    rw [if_neg hcontains, hlistProd, hprodZero]
    simp

/-- A scalar-weighted labelled edge insertion is the sum over perfect matchings extending every
inserted edge; all remaining edges contribute their original weight (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem rgBerezin_forcedEdgeList_integral {T : RGTorusShape}
    (a : RGTorusEdgeOrbit T → ℂ) (l : List (RGTorusEdgeOrbit T)) (z : ℂ) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (((z * (l.map a).prod) •
          ((l.map rgBerezinOrbitPair).map fun p => pair p.1 p.2).prod) *
          bilinearExp _ (rgBerezinWeightedKernel a)) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        if ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup ∧
            (∀ e ∈ l, e ∈ M.1) then
          z * (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
            ∏ e ∈ M.1, a e else 0 := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let p := l.map rgBerezinOrbitPair
  let I := (p.map fun q => pair q.1 q.2).prod
  let c := z * (l.map a).prod
  by_cases hl : ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup
  · have hrow := rgBerezin_pairRows_eq_forcedWeightedKernel l hl a
    calc
      berezin n ((c • I) * bilinearExp n (rgBerezinWeightedKernel a)) =
          c * berezin n (I * bilinearExp n (rgBerezinWeightedKernel a)) := by
            rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = c * Matrix.det (pairRows p (rgBerezinWeightedKernel a)) := by
            rw [berezin_pair_list p hl]
      _ = c * Matrix.det (rgBerezinWeightedKernel (rgBerezinForcedEdgeWeight l a)) := by
            rw [hrow]
      _ = c * berezin n
          (bilinearExp n (rgBerezinWeightedKernel (rgBerezinForcedEdgeWeight l a))) := by
            rw [berezin_exp_bilinear]
      _ = c * ∑ M : RGTorusPerfectEdgeMatching T,
            (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
              rgBerezinWeightedMatchingEdgeWeight (rgBerezinForcedEdgeWeight l a) M := by
            rw [rgBerezin_weighted_gaussian_matching_expansion]
      _ = ∑ M : RGTorusPerfectEdgeMatching T,
            if (((l.map rgBerezinOrbitPair).map Prod.fst).Nodup ∧
                (∀ e ∈ l, e ∈ M.1)) then
              z * (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                ∏ e ∈ M.1, a e else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro M hM
            by_cases hcontains : ∀ e ∈ l, e ∈ M.1
            · rw [if_pos ⟨hl, hcontains⟩]
              have hweight := rgBerezin_edgeList_weight_product_forced l hl a M
              rw [if_pos hcontains] at hweight
              calc
                c * ((Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                    rgBerezinWeightedMatchingEdgeWeight (rgBerezinForcedEdgeWeight l a) M) =
                  z * (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                    ((l.map a).prod *
                      rgBerezinWeightedMatchingEdgeWeight (rgBerezinForcedEdgeWeight l a) M) := by
                        dsimp [c]
                        ring
                _ = z * (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                    (∏ e ∈ M.1, a e) := by rw [hweight]
            · rw [if_neg (by intro hh; exact hcontains hh.2)]
              have hweight := rgBerezin_edgeList_weight_product_forced l hl a M
              rw [if_neg hcontains] at hweight
              calc
                c * ((Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                    rgBerezinWeightedMatchingEdgeWeight (rgBerezinForcedEdgeWeight l a) M) =
                  z * (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℂ) *
                    ((l.map a).prod *
                      rgBerezinWeightedMatchingEdgeWeight (rgBerezinForcedEdgeWeight l a) M) := by
                        dsimp [c]
                        ring
                _ = 0 := by rw [hweight]; simp
  · have hzero : I = 0 := by
      exact bipartitePairList_eq_zero_of_not_nodup p (by simpa [p] using hl)
    change berezin n ((c • I) * bilinearExp n (rgBerezinWeightedKernel a)) = _
    rw [hzero]
    have hl' : ¬ (l.map (Prod.fst ∘ rgBerezinOrbitPair)).Nodup := by
      simpa only [List.map_map] using hl
    simp [hl']

end TiltedIsing.Impl.RG

end
