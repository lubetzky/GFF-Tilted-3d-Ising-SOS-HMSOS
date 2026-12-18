-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelProbabilityBridge

import Mathlib.Tactic

/-! # Reindexing finite alternating paths into the path-level series

The finite path records used by the deletion union bound are the source's
simple alternating paths, indexed by length, starting color, initial contour,
and continuation tuple (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising.ContourGas

open TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Ising.MatchingCylinder
attribute [local instance] Classical.propDecidable

/-- The transfer weight attached to a finite simple-path record. -/
def simpleContourPathDataTransferWeight
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    {S : Finset (Contour L height)}
    {A : Finset (CubeClass L)}
    {removed : Set {γ : Contour L height // γ ∈ S}}
    (β : ℝ) (d : SimpleContourPathData S A removed) : ℝ :=
  contourPathActivity β d.2.2.1.val *
    contourContinuationWeight (contourTransfer β S) d.1.val d.2.2.1 d.2.2.2.1

private theorem simpleContourPathDataTransferWeight_nonneg
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    {S : Finset (Contour L height)} {A : Finset (CubeClass L)}
    {removed : Set {γ : Contour L height // γ ∈ S}}
    (β : ℝ) (d : SimpleContourPathData S A removed) :
    0 ≤ simpleContourPathDataTransferWeight β d := by
  unfold simpleContourPathDataTransferWeight
  apply mul_nonneg
  · dsimp [contourPathActivity, activity]
    positivity
  · apply contourContinuationWeight_nonneg
    intro γ δ
    dsimp [contourTransfer]
    split_ifs
    · dsimp [contourPathActivity, activity]
      positivity
    · exact le_rfl

/-- A nodup continuation has distinct indexed vertices. -/
private theorem contourContinuationList_length {ι : Type} :
    ∀ (n : ℕ) (q : ContourContinuation ι n), (contourContinuationList n q).length = n := by
  intro n
  induction n with
  | zero => intro q; cases q; rfl
  | succ n ih =>
      intro q
      cases q with
      | mk q₀ qtail => simp [contourContinuationList, ih qtail]

private def contourPathListIndex {ι : Type} {n : ℕ}
    (i : ι) (q : ContourContinuation ι n) (j : Fin (n + 1)) :
    Fin (i :: contourContinuationList n q).length :=
  ⟨j.val, by rw [List.length_cons, contourContinuationList_length]; exact j.isLt⟩

private theorem contourPathVertex_eq_listGet {ι : Type} :
    ∀ (n : ℕ) (i : ι) (q : ContourContinuation ι n) (j : Fin (n + 1)),
      contourPathVertex n i q j =
        (i :: contourContinuationList n q).get (contourPathListIndex i q j) := by
  intro n
  induction n with
  | zero =>
      intro i q j
      cases q
      fin_cases j
      simp [contourPathVertex, contourContinuationList, contourPathListIndex]
  | succ n ih =>
      intro i q j
      cases q with
      | mk q₀ qtail =>
          cases j using Fin.cases with
          | zero => simp [contourPathVertex, contourContinuationList, contourPathListIndex]
          | succ j =>
              simpa [contourPathVertex, contourContinuationTuple,
                contourContinuationList, contourPathListIndex] using ih q₀ qtail j

/-- A nodup continuation has distinct indexed vertices. -/
private theorem contourPathVertex_injective_of_nodup {ι : Type} {n : ℕ}
    (i : ι) (q : ContourContinuation ι n)
    (h : (i :: contourContinuationList n q).Nodup) :
    Function.Injective (contourPathVertex n i q) := by
  have hget : Function.Injective (List.get (i :: contourContinuationList n q)) :=
    h.injective_get
  intro j k hjk
  apply Fin.ext
  have hidx : contourPathListIndex i q j = contourPathListIndex i q k := by
    apply hget
    rw [← contourPathVertex_eq_listGet n i q j,
      ← contourPathVertex_eq_listGet n i q k]
    exact hjk
  simpa [contourPathListIndex] using congrArg Fin.val hidx

/-- The two parity classes of an injectively indexed alternating path partition its vertices. -/
private theorem alternatingColorProducts_eq_allVertices {ι : Type} [DecidableEq ι] {n : ℕ}
    (color : Fin 2) (vertex : Fin (n + 1) → ι)
    (hinj : Function.Injective vertex) (w : ι → NNReal) :
    (∏ γ ∈ ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j => (color.val + j.val) % 2 = 0)).image vertex, (w γ : ENNReal)) *
      (∏ γ ∈ ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j => (color.val + j.val) % 2 = 1)).image vertex, (w γ : ENNReal)) =
      ∏ j : Fin (n + 1), (w (vertex j) : ENNReal) := by
  classical
  have hzero (j : Fin (n + 1)) :
      (color.val + j.val) % 2 = 1 ↔ ¬ (color.val + j.val) % 2 = 0 := by omega
  rw [Finset.prod_image (fun j hj k hk h => hinj h),
    Finset.prod_image (fun j hj k hk h => hinj h)]
  simp_rw [hzero]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

/-- The transfer recursion is the product of the activities at the continuation vertices. -/
private theorem contourContinuationWeight_eq_tupleProduct
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    (β : ℝ) (S : Finset (Contour L height)) :
    ∀ {n : ℕ} (i : {γ : Contour L height // γ ∈ S})
      (q : ContourContinuation {γ : Contour L height // γ ∈ S} n),
      (i :: contourContinuationList n q).IsChain
        (fun γ δ : {γ : Contour L height // γ ∈ S} => Incompatible γ.val δ.val) →
      contourContinuationWeight (contourTransfer β S) n i q =
        ∏ j : Fin n, contourPathActivity β (contourContinuationTuple n q j).val := by
  intro n
  induction n with
  | zero =>
      intro i q h
      simp [contourContinuationWeight]
  | succ n ih =>
      intro i q h
      cases q with
      | mk q₀ qtail =>
          have hc := List.isChain_cons_cons.mp h
          change (if Incompatible i.val q₀.val then contourPathActivity β q₀.val else 0) *
              contourContinuationWeight (contourTransfer β S) n q₀ qtail = _
          rw [if_pos hc.1, ih q₀ qtail hc.2]
          simp [contourContinuationTuple, Fin.prod_univ_succ]

/-- The color-split product supplied by deletion is exactly the mass-weighted transfer weight
of its simple path record (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathData_coloredActivityProduct_eq_transferWeight
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    {S : Finset (Contour L height)}
    {A : Finset (CubeClass L)}
    {removed : Set {γ : Contour L height // γ ∈ S}}
    (β : ℝ) (d : SimpleContourPathData S A removed) :
    (∏ γ ∈ simpleContourPathDataFirstTypes d,
        (contourPathActivityNNReal β γ : ENNReal)) *
      (∏ γ ∈ simpleContourPathDataSecondTypes d,
        (contourPathActivityNNReal β γ : ENNReal)) =
      ENNReal.ofReal (simpleContourPathDataTransferWeight β d) := by
  classical
  let n := d.1.val
  let color := d.2.1
  let i := d.2.2.1
  let q := d.2.2.2.1
  have hnodup : (i :: contourContinuationList n q).Nodup :=
    d.2.2.2.2.2.1
  let vertex : Fin (n + 1) → Contour L height :=
    fun j => (contourPathVertex n i q j).val
  letI : DecidableEq (Contour L height) := Subtype.instDecidableEq
  have hinj : Function.Injective vertex := by
    intro j k h
    exact contourPathVertex_injective_of_nodup i q hnodup (Subtype.ext h)
  have hproducts := alternatingColorProducts_eq_allVertices color vertex hinj
    (contourPathActivityNNReal β)
  have hreal :
      ∏ j : Fin (n + 1), (contourPathActivityNNReal β (vertex j) : ℝ) =
        simpleContourPathDataTransferWeight β d := by
    have hchain := d.2.2.2.2.2.2.1
    have htail := contourContinuationWeight_eq_tupleProduct β S i q hchain
    rw [Fin.prod_univ_succ]
    have hroot : (contourPathActivityNNReal β (vertex 0) : ℝ) =
        contourPathActivity β i.val := by rfl
    have htail' : (∏ j : Fin n,
        (contourPathActivityNNReal β (vertex j.succ) : ℝ)) =
          ∏ j : Fin n, contourPathActivity β (contourContinuationTuple n q j).val := by
      apply Finset.prod_congr rfl
      intro j hj
      rfl
    rw [hroot, htail', ← htail]
    rfl
  have hnn : 0 ≤ simpleContourPathDataTransferWeight β d := by
    rw [← hreal]
    exact Finset.prod_nonneg fun j hj => NNReal.coe_nonneg _
  have hfirst : simpleContourPathDataFirstTypes d =
      ((Finset.univ.filter (fun j : Fin (n + 1) =>
        (color.val + j.val) % 2 = 0)).image vertex) := by
    ext γ
    have hleft : γ ∈ simpleContourPathDataFirstTypes d ↔
        ∃ j : Fin (n + 1), (color.val + j.val) % 2 = 0 ∧
          (contourPathVertex n i q j).val = γ := by
      letI : DecidableEq (Contour L height) := Classical.decEq _
      simp only [simpleContourPathDataFirstTypes, simpleContourPathFirstCarrierTypes]
      change γ ∈ ((Finset.univ.filter (fun j : Fin (n + 1) =>
        (color.val + j.val) % 2 = 0)).image
          (fun j => (contourPathVertex n i q j).val)) ↔ _
      rw [Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hright : γ ∈ (Finset.univ.filter (fun j : Fin (n + 1) =>
        (color.val + j.val) % 2 = 0)).image vertex ↔
        ∃ j : Fin (n + 1), (color.val + j.val) % 2 = 0 ∧
          (contourPathVertex n i q j).val = γ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, vertex] using
        (Finset.mem_image (f := vertex)
          (s := Finset.univ.filter (fun j : Fin (n + 1) =>
            (color.val + j.val) % 2 = 0)) (b := γ))
    exact hleft.trans hright.symm
  have hsecond : simpleContourPathDataSecondTypes d =
      ((Finset.univ.filter (fun j : Fin (n + 1) =>
        (color.val + j.val) % 2 = 1)).image vertex) := by
    ext γ
    have hleft : γ ∈ simpleContourPathDataSecondTypes d ↔
        ∃ j : Fin (n + 1), (color.val + j.val) % 2 = 1 ∧
          (contourPathVertex n i q j).val = γ := by
      letI : DecidableEq (Contour L height) := Classical.decEq _
      simp only [simpleContourPathDataSecondTypes, simpleContourPathSecondCarrierTypes]
      change γ ∈ ((Finset.univ.filter (fun j : Fin (n + 1) =>
        (color.val + j.val) % 2 = 1)).image
          (fun j => (contourPathVertex n i q j).val)) ↔ _
      rw [Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hright : γ ∈ (Finset.univ.filter (fun j : Fin (n + 1) =>
        (color.val + j.val) % 2 = 1)).image vertex ↔
        ∃ j : Fin (n + 1), (color.val + j.val) % 2 = 1 ∧
          (contourPathVertex n i q j).val = γ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, vertex] using
        (Finset.mem_image (f := vertex)
          (s := Finset.univ.filter (fun j : Fin (n + 1) =>
            (color.val + j.val) % 2 = 1)) (b := γ))
    exact hleft.trans hright.symm
  have hprodNN : (∏ j : Fin (n + 1), contourPathActivityNNReal β (vertex j)) =
      NNReal.mk (simpleContourPathDataTransferWeight β d) hnn := by
    apply NNReal.coe_injective
    rw [NNReal.coe_prod (Finset.univ : Finset (Fin (n + 1)))]
    rw [NNReal.coe_mk]
    exact hreal
  calc
    _ = ∏ j : Fin (n + 1), (contourPathActivityNNReal β (vertex j) : ENNReal) := by
      rw [hfirst, hsecond]
      exact hproducts
    _ = ENNReal.ofReal (simpleContourPathDataTransferWeight β d) := by
      calc
        _ = ENNReal.ofNNRealHom (∏ j : Fin (n + 1),
            contourPathActivityNNReal β (vertex j)) := by
          symm
          change ENNReal.ofNNRealHom
            (∏ j : Fin (n + 1), contourPathActivityNNReal β (vertex j)) = _
          exact map_prod ENNReal.ofNNRealHom
            (fun j : Fin (n + 1) => contourPathActivityNNReal β (vertex j)) Finset.univ
        _ = ENNReal.ofNNRealHom
            (NNReal.mk (simpleContourPathDataTransferWeight β d) hnn) :=
          congrArg ENNReal.ofNNRealHom hprodNN
        _ = ENNReal.ofReal (simpleContourPathDataTransferWeight β d) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hnn]
          rfl

/-- The finite transfer weight is the product of the activities at every vertex of its
simple path record (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathDataTransferWeight_eq_vertexProduct
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    {S : Finset (Contour L height)}
    {A : Finset (CubeClass L)}
    {removed : Set {γ : Contour L height // γ ∈ S}}
    (β : ℝ) (d : SimpleContourPathData S A removed) :
    simpleContourPathDataTransferWeight β d =
      ∏ j : Fin (d.1.val + 1),
        contourPathActivity β
          (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).val := by
  let n := d.1.val
  let i := d.2.2.1
  let q := d.2.2.2.1
  have hchain := d.2.2.2.2.2.2.1
  have htail := contourContinuationWeight_eq_tupleProduct β S i q hchain
  rw [Fin.prod_univ_succ]
  have hroot : contourPathActivity β
      (contourPathVertex n i q 0).val = contourPathActivity β i.val := rfl
  have htail' : (∏ j : Fin n,
      contourPathActivity β (contourPathVertex n i q j.succ).val) =
        ∏ j : Fin n, contourPathActivity β (contourContinuationTuple n q j).val := by
    apply Finset.prod_congr rfl
    intro j hj
    rfl
  rw [hroot, htail', ← htail]
  rfl

/- Statement — finite path-record sum reindexed into the path-level series
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

The declaration is the finite-record-to-series bridge. The probability of the removed-component
event is bounded by the series in a separate theorem below.
-/

/-- Summing the finite path records exactly reindexes them by their lengths. At each length,
the subtype condition in `SimpleContourPathData` is the indicator in
`simpleContourPathLevel` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathDataTransferWeight_sum_eq_levels
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    (S : Finset (Contour L height))
    (A : Finset (CubeClass L))
    (removed : Set {γ : Contour L height // γ ∈ S})
    (β : ℝ) :
    (∑ d : SimpleContourPathData S A removed,
      simpleContourPathDataTransferWeight β d) =
      ∑ n : Fin S.card, simpleContourPathLevel β S A removed n.val := by
  classical
  unfold SimpleContourPathData
  simp only [Fintype.sum_sigma]
  unfold simpleContourPathDataTransferWeight simpleContourPathLevel
    filteredContourPathLevel
  congr 1
  ext n
  congr 1
  ext color
  congr 1
  ext i
  have hq (P : ContourContinuation {γ : Contour L height // γ ∈ S} n.val → Prop)
      (w : ContourContinuation {γ : Contour L height // γ ∈ S} n.val → ℝ) :
      (∑ q : {q : ContourContinuation {γ : Contour L height // γ ∈ S} n.val // P q},
        w q.val) = ∑ q, if P q then w q else 0 := by
    classical
    let f := fun q => if P q then w q else 0
    have hsplit := Fintype.sum_subtype_add_sum_subtype P f
    have hvalid : (∑ q : {q : ContourContinuation {γ : Contour L height // γ ∈ S} n.val // P q},
        f q.val) = ∑ q : {q : ContourContinuation {γ : Contour L height // γ ∈ S} n.val // P q},
          w q.val := by
      apply Fintype.sum_congr
      intro q
      simp [f, q.property]
    have hinvalid : (∑ q : {q : ContourContinuation {γ : Contour L height // γ ∈ S} n.val // ¬ P q},
        f q.val) = 0 := by
      apply Fintype.sum_eq_zero
      intro q
      simp [f, q.property]
    calc
      _ = (∑ q : {q : ContourContinuation {γ : Contour L height // γ ∈ S} n.val // P q},
          f q.val) +
          ∑ q : {q : ContourContinuation {γ : Contour L height // γ ∈ S} n.val // ¬ P q},
            f q.val := by rw [← hvalid, hinvalid]; simp
      _ = ∑ q, f q := hsplit
      _ = _ := rfl
  exact hq (IsSimpleContourPath S A removed n.val color i)
    (fun q => contourPathActivity β i.val *
      contourContinuationWeight (contourTransfer β S) n.val i q)

/-- The simple-path level vanishes once its length reaches the number of available contour
types, because a simple path has distinct vertices (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathLevel_eq_zero_of_card_le
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    (S : Finset (Contour L height)) (A : Finset (CubeClass L)) (removed : Set S)
    (β : ℝ) {n : ℕ} (hn : S.card ≤ n) :
    simpleContourPathLevel β S A removed n = 0 := by
  classical
  unfold simpleContourPathLevel filteredContourPathLevel
  apply Finset.sum_eq_zero
  intro color hcolor
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro p hp
  have hfalse : ¬ IsSimpleContourPath S A removed n color i p := by
    intro hs
    exact (not_lt_of_ge hn) hs.1
  simp [hfalse]

/-- The finite record sum is the complete path-level sum, since all levels `n ≥ |S|` vanish.
This makes the finite reindexing an exact identity with the infinite series (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/
theorem simpleContourPathDataTransferWeight_sum_eq_tsum
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    (S : Finset (Contour L height))
    (A : Finset (CubeClass L))
    (removed : Set {γ : Contour L height // γ ∈ S})
    (β : ℝ) :
    (∑ d : SimpleContourPathData S A removed,
      simpleContourPathDataTransferWeight β d) =
      ∑' n, simpleContourPathLevel β S A removed n := by
  rw [simpleContourPathDataTransferWeight_sum_eq_levels]
  have htsum : (∑' n, simpleContourPathLevel β S A removed n) =
      ∑ n ∈ Finset.range S.card, simpleContourPathLevel β S A removed n := by
    apply tsum_eq_sum
    intro n hn
    have hcard : S.card ≤ n := by simpa using hn
    exact simpleContourPathLevel_eq_zero_of_card_le S A removed β hcard
  calc
    _ = ∑ n ∈ Finset.range S.card, simpleContourPathLevel β S A removed n := by
      rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑' n, simpleContourPathLevel β S A removed n := htsum.symm

/-- The finite-record sum is bounded by the full simple-path series whenever the latter is
summable (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathDataTransferWeight_sum_le_tsum
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    (S : Finset (Contour L height))
    (A : Finset (CubeClass L))
    (removed : Set {γ : Contour L height // γ ∈ S})
    (β : ℝ)
    (hlevel : Summable (simpleContourPathLevel β S A removed)) :
    (∑ d : SimpleContourPathData S A removed,
      simpleContourPathDataTransferWeight β d) ≤
      ∑' n, simpleContourPathLevel β S A removed n := by
  rw [simpleContourPathDataTransferWeight_sum_eq_levels]
  have hnonneg (n : ℕ) : 0 ≤ simpleContourPathLevel β S A removed n := by
    unfold simpleContourPathLevel filteredContourPathLevel
    apply Finset.sum_nonneg
    intro color hc
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro p hp
    split_ifs
    · exact mul_nonneg (by
        dsimp [contourPathActivity, activity]
        positivity) (contourContinuationWeight_nonneg
          (contourTransfer β S) (fun γ δ => by
            dsimp [contourTransfer]
            split_ifs
            · dsimp [contourPathActivity, activity]
              positivity
            · exact le_rfl) n i p)
    · exact le_rfl
  calc
    _ = ∑ n ∈ Finset.range S.card, simpleContourPathLevel β S A removed n := by
      rw [← Fin.sum_univ_eq_sum_range]
    _ ≤ ∑' n, simpleContourPathLevel β S A removed n :=
      hlevel.sum_le_tsum (Finset.range S.card) (fun n _ => hnonneg n)

/-- The removed-component probability is bounded by the source's path-level series. The finite
record union bound is converted to its transfer weight using the alternating-color product
identity, then reindexed by length (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_mass_le_pathLevel_tsum
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ}
    (β : ℝ) (hβ : 0 ≤ β)
    (S S' : Finset (Contour L height)) (hS' : S' ⊆ S)
    (A : Finset (CubeClass L))
    (π : Law (G := cylinderContourGas L height) (contourBoltzmannActivity β)
      (S : Set (Contour L height)))
    (ρ : Law (G := cylinderContourGas L height) (contourBoltzmannActivity β)
      (S' : Set (Contour L height)))
    (hlevel : Summable (simpleContourPathLevel β S A {γ : S | γ.val ∉ S'})) :
    (∑' p : GasAllowedPair (G := cylinderContourGas L height)
        (S : Set (Contour L height)) (S' : Set (Contour L height)),
      if removedComponentEvent (G := cylinderContourGas L height)
          (S : Set (Contour L height)) (S' : Set (Contour L height))
          (contourWindowTypes A) p then
        lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      ENNReal.ofReal (∑' j, simpleContourPathLevel β S A
        {γ : S | γ.val ∉ S'} j) := by
  classical
  letI : Fintype (SimpleContourPathData S A {γ : S | γ.val ∉ S'}) :=
    by
      unfold SimpleContourPathData
      infer_instance
  have hraw := removedComponentEvent_mass_le_sumWeightedSimplePathProducts
    β hβ S S' hS' A π ρ
  simp only [tsum_fintype] at hraw ⊢
  calc
    _ ≤ ∑ d : SimpleContourPathData S A {γ : S | γ.val ∉ S'},
        (∏ γ ∈ simpleContourPathDataFirstTypes d,
          (contourPathActivityNNReal β γ : ENNReal)) *
        (∏ γ ∈ simpleContourPathDataSecondTypes d,
          (contourPathActivityNNReal β γ : ENNReal)) := hraw
    _ = ∑ d : SimpleContourPathData S A {γ : S | γ.val ∉ S'},
        ENNReal.ofReal (simpleContourPathDataTransferWeight β d) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact simpleContourPathData_coloredActivityProduct_eq_transferWeight β d
    _ = ENNReal.ofReal (∑ d : SimpleContourPathData S A
        {γ : S | γ.val ∉ S'}, simpleContourPathDataTransferWeight β d) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro d hd
      exact simpleContourPathDataTransferWeight_nonneg β d
    _ ≤ ENNReal.ofReal (∑' j, simpleContourPathLevel β S A
        {γ : S | γ.val ∉ S'} j) := by
      apply ENNReal.ofReal_le_ofReal
      exact simpleContourPathDataTransferWeight_sum_le_tsum S A
        {γ : S | γ.val ∉ S'} β hlevel

end TiltedIsing.Impl.Ising.ContourGas

end
