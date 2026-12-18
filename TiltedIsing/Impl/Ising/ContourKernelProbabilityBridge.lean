-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelPathBridge
public import TiltedIsing.Impl.Ising.ContourSimplePathBudget
public import TiltedIsing.Impl.Ising.ContourCollectionDeletion

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic

/-! # Probability bound from removed components to colored paths

The event-to-path step in the proof of the contour-kernel estimate
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising.ContourGas

open TiltedIsing.Impl.Ising.MatchingCylinder
attribute [local instance] Classical.propDecidable
variable {G : ContourGasCarrier}

/-- Finite union bound over path witnesses. A sample in the exceptional event
is charged to at least one path occurrence, and each path occurrence is then
bounded separately (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem finiteEventMass_le_sumPathOccurrenceMass {Ω P : Type}
    (samples : Finset Ω) (paths : Finset P) (mass : Ω → ENNReal)
    (event : Ω → Prop) (occurs : P → Ω → Prop) [DecidablePred event]
    [∀ p, DecidablePred (occurs p)] (pathMass : P → ENNReal)
    (hcover : ∀ ω ∈ samples, event ω → ∃ p ∈ paths, occurs p ω)
    (hpath : ∀ p ∈ paths,
      (∑ ω ∈ samples, if occurs p ω then mass ω else 0) ≤ pathMass p) :
    (∑ ω ∈ samples, if event ω then mass ω else 0) ≤
      ∑ p ∈ paths, pathMass p := by
  classical
  calc
    (∑ ω ∈ samples, if event ω then mass ω else 0) ≤
        ∑ ω ∈ samples, ∑ p ∈ paths, if occurs p ω then mass ω else 0 := by
      apply Finset.sum_le_sum
      intro ω hω
      by_cases he : event ω
      · obtain ⟨p, hp, ho⟩ := hcover ω hω he
        rw [if_pos he]
        simpa [ho] using Finset.single_le_sum
          (s := paths) (f := fun p => if occurs p ω then mass ω else 0)
          (fun _ _ => bot_le) hp
      · rw [if_neg he]
        exact Finset.sum_nonneg fun p hp => by split_ifs <;> exact bot_le
    _ = ∑ p ∈ paths, ∑ ω ∈ samples, if occurs p ω then mass ω else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ paths, pathMass p :=
      Finset.sum_le_sum fun p hp => hpath p hp

/-- Real-valued finite union bound over path witnesses, in the form used for
the independent contour-pair law (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem finiteEventMassReal_le_sumPathOccurrenceMass {Ω P : Type}
    (samples : Finset Ω) (paths : Finset P) (mass : Ω → ℝ)
    (mass_nonneg : ∀ ω, 0 ≤ mass ω)
    (event : Ω → Prop) (occurs : P → Ω → Prop)
    [DecidablePred event] [∀ p, DecidablePred (occurs p)]
    (pathMass : P → ℝ)
    (hcover : ∀ ω ∈ samples, event ω → ∃ p ∈ paths, occurs p ω)
    (hpath : ∀ p ∈ paths,
      (∑ ω ∈ samples, if occurs p ω then mass ω else 0) ≤ pathMass p) :
    (∑ ω ∈ samples, if event ω then mass ω else 0) ≤
      ∑ p ∈ paths, pathMass p := by
  classical
  calc
    (∑ ω ∈ samples, if event ω then mass ω else 0) ≤
        ∑ ω ∈ samples, ∑ p ∈ paths, if occurs p ω then mass ω else 0 := by
      apply Finset.sum_le_sum
      intro ω hω
      by_cases he : event ω
      · obtain ⟨p, hp, ho⟩ := hcover ω hω he
        rw [if_pos he]
        simpa [ho] using Finset.single_le_sum
          (s := paths) (f := fun p => if occurs p ω then mass ω else 0)
          (fun _ _ => by
            split_ifs
            exact mass_nonneg ω
            exact le_rfl) hp
      · rw [if_neg he]
        exact Finset.sum_nonneg fun p hp => by
          by_cases ho : occurs p ω
          · simp [ho, mass_nonneg]
          · simp [ho]
    _ = ∑ p ∈ paths, ∑ ω ∈ samples, if occurs p ω then mass ω else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ paths, pathMass p :=
      Finset.sum_le_sum fun p hp => hpath p hp

/-- The color at step `n` of an alternating path. -/
def contourPathColor (first : Bool) : ℕ → Bool
  | 0 => first
  | n + 1 => !(contourPathColor first n)

/-- The transfer-sum color index corresponding to a Boolean first sample. -/
def contourPathStartingColor (first : Bool) : Fin 2 :=
  ⟨if first then 0 else 1, by split_ifs <;> omega⟩

/-- The alternating color depends only on the parity of the path index. -/
theorem contourPathColor_eq_of_mod_two_eq (first : Bool) {j k : ℕ}
    (h : j % 2 = k % 2) : contourPathColor first j = contourPathColor first k := by
  have hformula : ∀ n, contourPathColor first n =
      if n % 2 = 0 then first else !first := by
    intro n
    induction n with
    | zero => simp [contourPathColor]
    | succ n ih =>
        rw [contourPathColor, ih]
        by_cases hn : n % 2 = 0
        · have hnext : (n + 1) % 2 = 1 := by omega
          simp [hn, hnext]
        · have hn' : n % 2 = 1 := by omega
          have hnext : (n + 1) % 2 = 0 := by omega
          simp [hn', hnext]
  rw [hformula j, hformula k, h]

/-- Recode the ordered vertices of a finite graph walk as the continuation tuple used by the
transfer-operator path sum. Every vertex is lifted to the finite set `s` containing the walk
support (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def walkToContourContinuation {V : Type} (H : SimpleGraph V) {s : Finset V} :
    ∀ {u v : V} (w : H.Walk u v),
      (∀ x ∈ w.support, x ∈ s) →
        TiltedIsing.Impl.Ising.ContourContinuation {x // x ∈ s} w.length
  | _, _, .nil, _ => PUnit.unit
  | _, _, @SimpleGraph.Walk.cons _ _ u v z hadj tail, hs =>
      (⟨v, hs v (by simp [SimpleGraph.Walk.support_cons])⟩,
        walkToContourContinuation H tail (fun x hx => hs x (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hx)))

/-- The support list of a walk, lifted to the finite contour index set. -/
def walkSupportLifted {V : Type} {s : Finset V} {H : SimpleGraph V} {u v : V}
    (w : H.Walk u v) (hs : ∀ x ∈ w.support, x ∈ s) :
    List {x // x ∈ s} :=
  w.support.attach.map fun x => ⟨x.1, hs x.1 x.2⟩

/-- The continuation tuple lists exactly the walk support after its initial vertex. -/
theorem walkToContourContinuation_support {V : Type} (H : SimpleGraph V)
    {s : Finset V} {u v : V} (w : H.Walk u v)
    (hs : ∀ x ∈ w.support, x ∈ s) :
    (⟨u, hs u (by simp)⟩ ::
        TiltedIsing.Impl.Ising.contourContinuationList w.length
          (walkToContourContinuation H w hs)) = walkSupportLifted w hs := by
  induction w with
  | nil =>
      simp [walkSupportLifted, walkToContourContinuation,
        TiltedIsing.Impl.Ising.contourContinuationList]
  | @cons u v z hadj tail ih =>
      have hsTail : ∀ x ∈ tail.support, x ∈ s := by
        intro x hx
        exact hs x (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hx)
      have hrec := ih hsTail
      simp [walkSupportLifted, walkToContourContinuation,
        TiltedIsing.Impl.Ising.contourContinuationList,
        SimpleGraph.Walk.support_cons, hrec]

/-- The terminal vertex of the continuation encoding is the endpoint of the
original walk. -/
theorem walkToContourContinuation_last {V : Type} (H : SimpleGraph V)
    {s : Finset V} {u v : V} (w : H.Walk u v)
    (hs : ∀ x ∈ w.support, x ∈ s) :
    TiltedIsing.Impl.Ising.contourContinuationLast w.length
      ⟨u, hs u w.start_mem_support⟩ (walkToContourContinuation H w hs) =
        ⟨v, hs v w.end_mem_support⟩ := by
  induction w with
  | nil => rfl
  | @cons u v z hadj tail ih =>
      have hsTail : ∀ x ∈ tail.support, x ∈ s := by
        intro x hx
        exact hs x (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hx)
      simpa [walkToContourContinuation, TiltedIsing.Impl.Ising.contourContinuationLast] using
        ih hsTail

/-- Every indexed continuation vertex is the corresponding vertex of the
original graph walk. -/
theorem walkToContourContinuation_getVert {V : Type} (H : SimpleGraph V)
    {s : Finset V} {u v : V} (w : H.Walk u v)
    (hs : ∀ x ∈ w.support, x ∈ s) :
    ∀ j : Fin (w.length + 1),
      (TiltedIsing.Impl.Ising.contourPathVertex w.length
        ⟨u, hs u w.start_mem_support⟩
        (walkToContourContinuation H w hs) j).val = w.getVert j.val := by
  induction w with
  | nil =>
      intro j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      rfl
  | @cons u v z hadj tail ih =>
      intro j
      have hsTail : ∀ x ∈ tail.support, x ∈ s := by
        intro x hx
        exact hs x (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hx)
      have hrec := ih hsTail
      refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j
      · rfl
      · simp [walkToContourContinuation, TiltedIsing.Impl.Ising.contourPathVertex,
          TiltedIsing.Impl.Ising.contourContinuationTuple,
          SimpleGraph.Walk.getVert_cons_succ]
      · have hidx : (Fin.succ j'').val = j''.val + 1 := rfl
        have htail := hrec (Fin.succ j'')
        simpa [walkToContourContinuation, TiltedIsing.Impl.Ising.contourPathVertex,
          TiltedIsing.Impl.Ising.contourContinuationTuple,
          SimpleGraph.Walk.getVert_cons_succ] using htail

/-- A path walk remains without repeated vertices after its support is lifted
to a finite vertex subtype. -/
theorem walkSupportLifted_nodup {V : Type} {s : Finset V} {H : SimpleGraph V}
    {u v : V} (w : H.Walk u v) (hs : ∀ x ∈ w.support, x ∈ s)
    (hw : w.IsPath) : (walkSupportLifted w hs).Nodup := by
  unfold walkSupportLifted
  apply List.Nodup.map
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {a // a ∈ s} => z.1) h
  · exact (List.nodup_attach.mpr hw.support_nodup)

/-- A simple walk supported on a finite set has fewer edges than vertices in
that set. -/
theorem walk_length_lt_card_of_support_subset {V : Type} {s : Finset V}
    {H : SimpleGraph V} {u v : V} (w : H.Walk u v)
    (hs : ∀ x ∈ w.support, x ∈ s) (hw : w.IsPath) : w.length < s.card := by
  let f : Fin (w.length + 1) → {x // x ∈ s} := fun j =>
    ⟨w.getVert j.val, hs _ (w.getVert_mem_support _)⟩
  have hf : Function.Injective f := by
    intro j k hjk
    have hval : w.getVert j.val = w.getVert k.val := congrArg Subtype.val hjk
    let jj : Fin w.support.length := ⟨j.val, by rw [w.length_support]; omega⟩
    let kk : Fin w.support.length := ⟨k.val, by rw [w.length_support]; omega⟩
    have hgetj : w.getVert j.val = w.support.get jj := by
      simpa only [List.get_eq_getElem] using w.getVert_eq_support_getElem (by omega)
    have hgetk : w.getVert k.val = w.support.get kk := by
      simpa only [List.get_eq_getElem] using w.getVert_eq_support_getElem (by omega)
    have hidx : jj = kk := (w.isPath_iff_injective_get_support.mp hw)
      (hgetj.symm.trans (hval.trans hgetk))
    apply Fin.ext
    simpa [jj, kk] using congrArg Fin.val hidx
  have hcard := Fintype.card_le_of_injective f hf
  have hcard' : w.length + 1 ≤ s.card := by simpa using hcard
  omega

/-- The indexed vertices of a simple walk are pairwise distinct. -/
theorem walk_getVert_injective_of_isPath {V : Type} {H : SimpleGraph V}
    {u v : V} (w : H.Walk u v) (hw : w.IsPath) :
    Function.Injective (fun j : Fin (w.length + 1) => w.getVert j.val) := by
  intro j k h
  let jj : Fin w.support.length := ⟨j.val, by rw [w.length_support]; omega⟩
  let kk : Fin w.support.length := ⟨k.val, by rw [w.length_support]; omega⟩
  have hjle : j.val ≤ w.length := Nat.le_of_lt_succ j.isLt
  have hkle : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
  have hgetj : w.getVert j.val = w.support.get jj := by
    simpa only [List.get_eq_getElem] using w.getVert_eq_support_getElem hjle
  have hgetk : w.getVert k.val = w.support.get kk := by
    simpa only [List.get_eq_getElem] using w.getVert_eq_support_getElem hkle
  have hidx : jj = kk := (w.isPath_iff_injective_get_support.mp hw)
    (hgetj.symm.trans (h.trans hgetk))
  apply Fin.ext
  simpa [jj, kk] using congrArg Fin.val hidx

/-- The endpoint stored by a continuation tuple is its list's final vertex. -/
theorem contourContinuationLast_eq_getLast {ι : Type} :
    ∀ (n : ℕ) (i : ι) (p : TiltedIsing.Impl.Ising.ContourContinuation ι n),
      TiltedIsing.Impl.Ising.contourContinuationLast n i p =
        (i :: TiltedIsing.Impl.Ising.contourContinuationList n p).getLast (by simp)
  | 0, i, _ => rfl
  | n + 1, i, p => by
      cases p with
      | mk x tail => exact contourContinuationLast_eq_getLast n x tail

/-- The lifted support retains the consecutive incompatibility edges of a
walk in the incompatibility graph. -/
theorem walkSupportLifted_isChain {V : Type} {s : Finset V} {H : SimpleGraph V}
    {u v : V} (w : H.Walk u v) (hs : ∀ x ∈ w.support, x ∈ s)
    (R : V → V → Prop) (hAdj : ∀ {x y : V}, H.Adj x y → R x y) :
    (walkSupportLifted w hs).IsChain
      (fun x y : {x // x ∈ s} => R x.1 y.1) := by
  unfold walkSupportLifted
  let lift : {x // x ∈ w.support} → {x // x ∈ s} :=
    fun x => ⟨x.1, hs x.1 x.2⟩
  have hsource : (w.support.attach).IsChain
      (fun x y : {x // x ∈ w.support} => H.Adj x.1 y.1) := by
    have hbase : List.IsChain H.Adj (List.map Subtype.val w.support.attach) := by
      simpa [List.attach_map_subtype_val] using w.isChain_adj_support
    exact (List.isChain_map Subtype.val).1 hbase
  exact List.isChain_map_of_isChain lift (fun x y hxy => hAdj hxy) hsource

/-- Along a path in the incompatibility graph, the two hard-core samples alternate.
The Boolean records the color of the first vertex: `true` means the first gas.
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
private theorem walk_alternates_of_start
    {F H : Finset G.Carrier} {α γ : G.Carrier}
    (hF : (F : Set G.Carrier).Pairwise (Compatible G))
    (hH : (H : Set G.Carrier).Pairwise (Compatible G))
    (w : (gasUnionGraph (G := G) (F ∪ H)).Walk α γ)
    (hsupport : ∀ x ∈ w.support, x ∈ F ∪ H) (first : Bool)
    (hzero : if first then w.getVert 0 ∈ F else w.getVert 0 ∈ H) :
    ∀ j : Fin (w.length + 1),
      if contourPathColor first j.val then w.getVert j.val ∈ F
      else w.getVert j.val ∈ H := by
  have hvertex (k : ℕ) : w.getVert k ∈ F ∪ H :=
    hsupport (w.getVert k) (w.getVert_mem_support k)
  have hstep : ∀ k ≤ w.length,
      (if contourPathColor first k then w.getVert k ∈ F else w.getVert k ∈ H) := by
    intro k
    induction k with
    | zero => intro _; simpa [contourPathColor] using hzero
    | succ k ih =>
        intro hle
        have hk : k < w.length := by omega
        have hnextUnion : w.getVert (k + 1) ∈ F ∪ H := hvertex (k + 1)
        have hadj : (gasUnionGraph (G := G) (F ∪ H)).Adj
            (w.getVert k) (w.getVert (k + 1)) := w.adj_getVert_succ hk
        have hnot : ¬ Compatible G (w.getVert k) (w.getVert (k + 1)) := hadj.2.2.2
        by_cases hc : contourPathColor first k
        · have hcur : w.getVert k ∈ F := by simpa [hc] using ih (by omega)
          have hnextF : w.getVert (k + 1) ∉ F := by
            intro hnext
            exact hnot (hF hcur hnext hadj.1)
          have hnextH : w.getVert (k + 1) ∈ H :=
            (Finset.mem_union.mp hnextUnion).resolve_left hnextF
          simpa [contourPathColor, hc] using hnextH
        · have hcur : w.getVert k ∈ H := by simpa [hc] using ih (by omega)
          have hnextH : w.getVert (k + 1) ∉ H := by
            intro hnext
            exact hnot (hH hcur hnext hadj.1)
          have hnextF : w.getVert (k + 1) ∈ F :=
            (Finset.mem_union.mp hnextUnion).resolve_right hnextH
          simpa [contourPathColor, hc] using hnextF
  intro j
  exact hstep j.val (by omega)

/-- A path in a sampled incompatibility union alternates between its two samples.
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem walk_alternates_between_samples
    {F H : Finset G.Carrier} {α γ : G.Carrier}
    (hF : (F : Set G.Carrier).Pairwise (Compatible G))
    (hH : (H : Set G.Carrier).Pairwise (Compatible G))
    (w : (gasUnionGraph (G := G) (F ∪ H)).Walk α γ)
    (hsupport : ∀ x ∈ w.support, x ∈ F ∪ H) :
    ∃ first : Bool, ∀ j : Fin (w.length + 1),
      if contourPathColor first j.val then w.getVert j.val ∈ F
      else w.getVert j.val ∈ H := by
  have hvertex (k : ℕ) : w.getVert k ∈ F ∪ H :=
    hsupport (w.getVert k) (w.getVert_mem_support k)
  by_cases hFα : w.getVert 0 ∈ F
  · refine ⟨true, walk_alternates_of_start hF hH w hsupport true ?_⟩
    simpa using hFα
  · have hHα : w.getVert 0 ∈ H :=
      (Finset.mem_union.mp (hvertex 0)).resolve_left hFα
    refine ⟨false, walk_alternates_of_start hF hH w hsupport false ?_⟩
    simpa using hHα

/-- A removed-component witness yields a simple alternating colored path from a window type
to a type removed from the second gas. Thus the path ends in the first sample
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_exists_coloredIsPath
    {L M A : Set G.Carrier}
    (p : GasAllowedPair (G := G) L M)
    (he : removedComponentEvent (G := G) L M A p) :
    ∃ α γ, ∃ w : (gasUnionGraph (G := G)
        (p.1.val.val ∪ p.2.val.val)).Walk α γ, ∃ first : Bool,
      α ∈ A ∧ γ ∈ L \ M ∧ w.IsPath ∧
        (∀ x ∈ w.support, x ∈ p.1.val.val ∪ p.2.val.val) ∧
        (∀ j : Fin (w.length + 1),
          if contourPathColor first j.val then
            w.getVert j.val ∈ p.1.val.val
          else w.getVert j.val ∈ p.2.val.val) ∧
        contourPathColor first w.length = true := by
  obtain ⟨α, γ, w, hα, hγU, hγrem, hw, hsupport⟩ :=
    removedComponentEvent_exists_isPath p he
  obtain ⟨first, hcolor⟩ := walk_alternates_between_samples
    p.1.val.property p.2.val.property w hsupport
  have hγ₂ : γ ∉ p.2.val.val := by
    intro hγ₂
    exact hγrem.2 (p.2.property hγ₂)
  have hlast : contourPathColor first w.length = true := by
    cases hvalue : contourPathColor first w.length with
    | false =>
        have hmem := hcolor ⟨w.length, by omega⟩
        simp only [hvalue, SimpleGraph.Walk.getVert_length] at hmem
        exact (hγ₂ hmem).elim
    | true => rfl
  exact ⟨α, γ, w, first, hα, hγrem, hw, hsupport, hcolor, hlast⟩

/-- A removed-component witness gives one of the exact simple alternating path
records counted by the transfer sum (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_exists_simpleContourPath
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) (hS' : S' ⊆ S)
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))
    (he : removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (TiltedIsing.Impl.Ising.contourWindowTypes A) p) :
    ∃ (n : ℕ) (first : Bool) (i : {γ // γ ∈ S})
      (q : TiltedIsing.Impl.Ising.ContourContinuation {γ // γ ∈ S} n),
      TiltedIsing.Impl.Ising.IsSimpleContourPath S A {γ : S | γ.val ∉ S'}
        n (contourPathStartingColor first) i q ∧
      (∀ j : Fin (n + 1),
        if ((contourPathStartingColor first).val + j.val) % 2 = 0 then
          (TiltedIsing.Impl.Ising.contourPathVertex n i q j).val ∈ p.1.val.val else
          (TiltedIsing.Impl.Ising.contourPathVertex n i q j).val ∈ p.2.val.val) := by
  let G := TiltedIsing.Impl.Ising.cylinderContourGas L height
  obtain ⟨α, γ, w, first, hα, hγrem, hw, hsupport, hcolor, hlast⟩ :=
    removedComponentEvent_exists_coloredIsPath p he
  have hSupportS : ∀ x ∈ w.support, x ∈ S := by
    intro x hx
    rcases Finset.mem_union.mp (hsupport x hx) with hxF | hxH
    · exact p.1.property hxF
    · exact hS' (p.2.property hxH)
  have hαS : α ∈ S := hSupportS α w.start_mem_support
  have hγS : γ ∈ S := hSupportS γ w.end_mem_support
  let i : {x // x ∈ S} := ⟨α, hαS⟩
  let q := walkToContourContinuation (gasUnionGraph (G := G)
      (p.1.val.val ∪ p.2.val.val)) w hSupportS
  have hlist : (i :: TiltedIsing.Impl.Ising.contourContinuationList w.length q) =
      walkSupportLifted w hSupportS := by
    have hstart : i = ⟨α, hSupportS α w.start_mem_support⟩ := Subtype.ext rfl
    rw [hstart]
    exact walkToContourContinuation_support
      (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS
  have hnd : (i :: TiltedIsing.Impl.Ising.contourContinuationList w.length q).Nodup := by
    rw [hlist]
    exact walkSupportLifted_nodup w hSupportS hw
  have hchain : (i :: TiltedIsing.Impl.Ising.contourContinuationList w.length q).IsChain
      (fun a b : {γ // γ ∈ S} =>
        TiltedIsing.Impl.Ising.MatchingCylinder.Incompatible a.val b.val) := by
    rw [hlist]
    apply walkSupportLifted_isChain w hSupportS
      (fun x y => TiltedIsing.Impl.Ising.MatchingCylinder.Incompatible x y)
    intro x y hadj
    have hnot : ¬ TiltedIsing.Impl.Ising.ContourGas.Compatible G x y := hadj.2.2.2
    exact Classical.not_not.mp (by simpa [G, TiltedIsing.Impl.Ising.cylinderContourGas,
      TiltedIsing.Impl.Ising.ContourGas.Compatible] using hnot)
  have hroot : ∃ v ∈ A,
      TiltedIsing.Impl.Ising.MatchingCylinder.filling i.val v = true := by
    rcases hα with ⟨v, hv, hfill⟩
    exact ⟨v, hv, hfill⟩
  have hremoved : TiltedIsing.Impl.Ising.contourContinuationLast w.length i q ∈
      {γ : S | γ.val ∉ S'} := by
    have hlast' : TiltedIsing.Impl.Ising.contourContinuationLast w.length i q =
        (⟨γ, hγS⟩ : {x // x ∈ S}) := by
      change TiltedIsing.Impl.Ising.contourContinuationLast w.length
          ⟨α, hSupportS α w.start_mem_support⟩
          (walkToContourContinuation (gasUnionGraph (G := G)
            (p.1.val.val ∪ p.2.val.val)) w hSupportS) = _
      exact walkToContourContinuation_last
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS
    change (TiltedIsing.Impl.Ising.contourContinuationLast w.length i q).val ∉ S'
    rw [hlast']
    exact hγrem.2
  have hsame : ∀ j k : Fin (w.length + 1), j ≠ k →
      ((contourPathStartingColor first).val + j.val) % 2 =
        ((contourPathStartingColor first).val + k.val) % 2 →
      ¬ TiltedIsing.Impl.Ising.MatchingCylinder.Incompatible
        (TiltedIsing.Impl.Ising.contourPathVertex w.length i q j).val
        (TiltedIsing.Impl.Ising.contourPathVertex w.length i q k).val := by
    intro j k hjk hpar
    have hpar' : j.val % 2 = k.val % 2 := by
      cases first <;> simp [contourPathStartingColor] at hpar ⊢ <;> omega
    have hcolorEq := contourPathColor_eq_of_mod_two_eq first hpar'
    have hmemj := hcolor j
    have hmemk := hcolor k
    have hpathj :
        (TiltedIsing.Impl.Ising.contourPathVertex w.length i q j).val = w.getVert j.val := by
      change (TiltedIsing.Impl.Ising.contourPathVertex w.length
        ⟨α, hSupportS α w.start_mem_support⟩
        (walkToContourContinuation (gasUnionGraph (G := G)
          (p.1.val.val ∪ p.2.val.val)) w hSupportS) j).1 = w.getVert j.val
      exact walkToContourContinuation_getVert
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS j
    have hpathk :
        (TiltedIsing.Impl.Ising.contourPathVertex w.length i q k).val = w.getVert k.val := by
      change (TiltedIsing.Impl.Ising.contourPathVertex w.length
        ⟨α, hSupportS α w.start_mem_support⟩
        (walkToContourContinuation (gasUnionGraph (G := G)
          (p.1.val.val ∪ p.2.val.val)) w hSupportS) k).1 = w.getVert k.val
      exact walkToContourContinuation_getVert
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS k
    have hne : w.getVert j.val ≠ w.getVert k.val := by
      intro heq
      exact hjk (walk_getVert_injective_of_isPath w hw heq)
    cases hcol : contourPathColor first j.val with
    | false =>
        have hcol' : contourPathColor first k.val = false := by simpa [hcol] using hcolorEq.symm
        simp only [hcol, hcol'] at hmemj hmemk
        have hp := p.2.val.property hmemj hmemk hne
        rw [hpathj, hpathk]
        simpa [G, TiltedIsing.Impl.Ising.cylinderContourGas,
          TiltedIsing.Impl.Ising.ContourGas.Compatible] using hp
    | true =>
        have hcol' : contourPathColor first k.val = true := by simpa [hcol] using hcolorEq.symm
        simp only [hcol, hcol'] at hmemj hmemk
        have hp := p.1.val.property hmemj hmemk hne
        rw [hpathj, hpathk]
        simpa [G, TiltedIsing.Impl.Ising.cylinderContourGas,
          TiltedIsing.Impl.Ising.ContourGas.Compatible] using hp
  have hcolorParity : ∀ j : Fin (w.length + 1),
      (((contourPathStartingColor first).val + j.val) % 2 = 0) ↔
        contourPathColor first j.val = true := by
    intro j
    have hformula : contourPathColor first j.val =
        if j.val % 2 = 0 then first else !first := by
      by_cases hj : j.val % 2 = 0
      · have heq : j.val % 2 = 0 % 2 := by simpa using hj
        have h := contourPathColor_eq_of_mod_two_eq first heq
        simpa [hj, contourPathColor] using h
      · have hj' : j.val % 2 = 1 := by omega
        have heq : j.val % 2 = 1 % 2 := by simpa using hj'
        have h := contourPathColor_eq_of_mod_two_eq first heq
        simpa [hj', contourPathColor] using h
    rw [hformula]
    cases first <;> simp [contourPathStartingColor] <;> omega
  have hocc : ∀ j : Fin (w.length + 1),
      if ((contourPathStartingColor first).val + j.val) % 2 = 0 then
        w.getVert j.val ∈ p.1.val.val else w.getVert j.val ∈ p.2.val.val := by
    intro j
    have hmem := hcolor j
    by_cases hpar : ((contourPathStartingColor first).val + j.val) % 2 = 0
    · have hc : contourPathColor first j.val = true := (hcolorParity j).mp hpar
      simpa [hpar, hc] using hmem
    · have hc : contourPathColor first j.val = false := by
        cases hcolorj : contourPathColor first j.val with
        | false => rfl
        | true => exact (hpar ((hcolorParity j).mpr hcolorj)).elim
      simpa [hpar, hc] using hmem
  refine ⟨w.length, first, i, q, ?_⟩
  refine ⟨⟨walk_length_lt_card_of_support_subset w hSupportS hw, hnd, hchain,
    hroot, hremoved, hsame⟩, ?_⟩
  intro j
  have hocc' := hocc j
  have hpathj : w.getVert j.val = (TiltedIsing.Impl.Ising.contourPathVertex
      w.length i q j).val := by
    symm
    change (TiltedIsing.Impl.Ising.contourPathVertex w.length
      ⟨α, hSupportS α w.start_mem_support⟩
      (walkToContourContinuation (gasUnionGraph (G := G)
        (p.1.val.val ∪ p.2.val.val)) w hSupportS) j).val = w.getVert j.val
    exact walkToContourContinuation_getVert
      (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS j
  rw [← hpathj]
  exact hocc'

/-- A same-color pair on the alternating path is compatible because both
vertices belong to the same hard-core sample (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_exists_coloredPath_pairwiseCompatible
    {L M A : Set G.Carrier} (p : GasAllowedPair (G := G) L M)
    (he : removedComponentEvent (G := G) L M A p) :
    ∃ α γ, ∃ w : (gasUnionGraph (G := G)
        (p.1.val.val ∪ p.2.val.val)).Walk α γ, ∃ first : Bool,
      α ∈ A ∧ γ ∈ L \ M ∧ w.IsPath ∧
        (∀ x ∈ w.support, x ∈ p.1.val.val ∪ p.2.val.val) ∧
        (∀ j : Fin (w.length + 1),
          if contourPathColor first j.val then w.getVert j.val ∈ p.1.val.val
          else w.getVert j.val ∈ p.2.val.val) ∧
        contourPathColor first w.length = true ∧
        (∀ j k : Fin (w.length + 1), j ≠ k → j.val % 2 = k.val % 2 →
          Compatible G (w.getVert j.val) (w.getVert k.val)) := by
  obtain ⟨α, γ, w, first, hα, hγrem, hw, hsupport, hcolor, hlast⟩ :=
    removedComponentEvent_exists_coloredIsPath p he
  have hsame : ∀ j k : Fin (w.length + 1), j ≠ k → j.val % 2 = k.val % 2 →
      Compatible G (w.getVert j.val) (w.getVert k.val) := by
    intro j k hjk hpar
    have hcolorEq := contourPathColor_eq_of_mod_two_eq first hpar
    have hmemj := hcolor j
    have hmemk := hcolor k
    have hne : w.getVert j.val ≠ w.getVert k.val := by
      intro heq
      exact hjk (walk_getVert_injective_of_isPath w hw heq)
    cases hcol : contourPathColor first j.val with
    | false =>
        have hcol' : contourPathColor first k.val = false := by
          rw [← hcolorEq]
          exact hcol
        simp only [hcol, hcol'] at hmemj hmemk
        exact p.2.val.property hmemj hmemk hne
    | true =>
        have hcol' : contourPathColor first k.val = true := by
          rw [← hcolorEq]
          exact hcol
        simp only [hcol, hcol'] at hmemj hmemk
        exact p.1.val.property hmemj hmemk hne
  exact ⟨α, γ, w, first, hα, hγrem, hw, hsupport, hcolor, hlast, hsame⟩

/-- The first color class of a continuation path, in its exact source order.
The path index `j` belongs to the first gas when `(color + j)` is even. -/
def simpleContourPathFirstTypes {ι : Type}
    (n : ℕ) (color : Fin 2) (i : ι)
    (q : TiltedIsing.Impl.Ising.ContourContinuation ι n) : Finset ι :=
  ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun j => (color.val + j.val) % 2 = 0)).image
      (fun j => TiltedIsing.Impl.Ising.contourPathVertex n i q j)

/-- The second color class of a continuation path, in its exact source order. -/
def simpleContourPathSecondTypes {ι : Type}
    (n : ℕ) (color : Fin 2) (i : ι)
    (q : TiltedIsing.Impl.Ising.ContourContinuation ι n) : Finset ι :=
  ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun j => (color.val + j.val) % 2 = 1)).image
      (fun j => TiltedIsing.Impl.Ising.contourPathVertex n i q j)

/-- The first color class, mapped to the actual contour carrier. -/
def simpleContourPathFirstCarrierTypes {ι : Type}
    (toCarrier : ι → G.Carrier) (n : ℕ) (color : Fin 2) (i : ι)
    (q : TiltedIsing.Impl.Ising.ContourContinuation ι n) : Finset G.Carrier :=
  ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun j => (color.val + j.val) % 2 = 0)).image
      (fun j => toCarrier (TiltedIsing.Impl.Ising.contourPathVertex n i q j))

/-- The second color class, mapped to the actual contour carrier. -/
def simpleContourPathSecondCarrierTypes {ι : Type}
    (toCarrier : ι → G.Carrier) (n : ℕ) (color : Fin 2) (i : ι)
    (q : TiltedIsing.Impl.Ising.ContourContinuation ι n) : Finset G.Carrier :=
  ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun j => (color.val + j.val) % 2 = 1)).image
      (fun j => toCarrier (TiltedIsing.Impl.Ising.contourPathVertex n i q j))

/-- A prescribed colored collection occurs when all its first-color contours are in the first
sample and all its second-color contours are in the second sample. -/
def gasPairContainsColoredCollections {L M : Set G.Carrier}
    (J K : Finset G.Carrier) (p : GasAllowedPair (G := G) L M) : Prop :=
  J ⊆ p.1.val.val ∧ K ⊆ p.2.val.val

/-- The exact independent occurrence mass of two prescribed contour collections.  This product
sample subtype is the source event that a colored path prescribes in the two independent gases. -/
def gasPairColoredCollectionOccurrenceMass {z : G.Carrier → NNReal}
    {L M : Set G.Carrier} (π : Law z L) (ρ : Law z M)
    (J K : Finset G.Carrier) : ENNReal :=
  ∑' F : CollectionOccurrence (G := G) (L := L) J,
    ∑' H : CollectionOccurrence (G := G) (L := M) K,
      lawPMF π F.val * lawPMF ρ H.val

/-- Probability mass of pairs of sampled gases in which every member of each prescribed
colored collection occurs. The product is the independent pair law on full samples. -/
def gasPairColoredCollectionsEventMass {z : G.Carrier → NNReal}
    {L M : Set G.Carrier} (π : Law z L) (ρ : Law z M)
    (J K : Finset G.Carrier) : ENNReal :=
  ∑' p : GasAllowedPair (G := G) L M,
    if gasPairContainsColoredCollections J K p then
      lawPMF π p.1 * lawPMF ρ p.2 else 0

/-- The full-sample colored occurrence event is exactly the product of the two occurrence
subtypes, so collection deletion applies without any independence premise beyond the product
sampling law. -/
theorem gasPairColoredCollectionsEventMass_eq_occurrenceMass
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (J K : Finset G.Carrier) :
    gasPairColoredCollectionsEventMass π ρ J K =
      gasPairColoredCollectionOccurrenceMass π ρ J K := by
  classical
  let E : Set (GasAllowedPair (G := G) L M) :=
    {p | gasPairContainsColoredCollections J K p}
  let Jocc := CollectionOccurrence (G := G) (L := L) J
  let Kocc := CollectionOccurrence (G := G) (L := M) K
  let e : E ≃ Jocc × Kocc :=
    { toFun := fun p =>
        (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro p; cases p with | mk a b => cases a; cases b; rfl }
  calc
    gasPairColoredCollectionsEventMass π ρ J K =
        ∑' p : GasAllowedPair (G := G) L M,
          E.indicator (fun p => lawPMF π p.1 * lawPMF ρ p.2) p := by
      unfold gasPairColoredCollectionsEventMass
      apply tsum_congr
      intro p
      by_cases hp : gasPairContainsColoredCollections J K p
      · simp [Set.indicator, E, hp]
      · simp [Set.indicator, E, hp]
    _ = ∑' p : E, lawPMF π p.1.1 * lawPMF ρ p.1.2 :=
      (tsum_subtype E (fun p => lawPMF π p.1 * lawPMF ρ p.2)).symm
    _ = ∑' p : Jocc × Kocc, lawPMF π p.1.1 * lawPMF ρ p.2.1 :=
      e.tsum_eq (fun p => lawPMF π p.1.1 * lawPMF ρ p.2.1)
    _ = gasPairColoredCollectionOccurrenceMass π ρ J K := by
      simp only [gasPairColoredCollectionOccurrenceMass]
      rw [ENNReal.tsum_prod']

/-- Deletion in each independent color bounds a specified colored path by the product of all
prescribed activities (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). No independence assumption is
hidden: the two samples are the product law and the two deletion estimates are multiplied. -/
theorem gasPairColoredCollectionOccurrenceMass_le_activityProduct
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (J K : Finset G.Carrier) :
    gasPairColoredCollectionOccurrenceMass π ρ J K ≤
      (∏ γ ∈ J, (z γ : ENNReal)) * (∏ γ ∈ K, (z γ : ENNReal)) := by
  exact coloredCollectionDeletion π ρ J K

/-- Finite index of all simple alternating continuation paths in a finite allowed family.
The path length is bounded by the number of contour types because the vertex list is nodup. -/
abbrev SimpleContourPathData {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (S : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (removed : Set {γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height // γ ∈ S}) :=
  Σ n : Fin S.card, Σ color : Fin 2, Σ i : {γ // γ ∈ S},
    {q : TiltedIsing.Impl.Ising.ContourContinuation {γ // γ ∈ S} n.val //
      TiltedIsing.Impl.Ising.IsSimpleContourPath S A removed n.val color i q}

/-- A gas restricted to a finite contour set has finitely many compatible samples. -/
@[instance_reducible] noncomputable instance gasAllowedFamilyFintype (S : Finset G.Carrier) :
    Fintype (GasAllowedFamily (G := G) (S : Set G.Carrier)) := by
  classical
  let encode : GasAllowedFamily (G := G) (S : Set G.Carrier) → S.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr (fun _ h => F.property h)⟩
  have hencode : Function.Injective encode := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : S.powerset => X.val) h
  exact Fintype.ofInjective encode hencode

/-- Every simple path type is finite because it has fewer vertices than `S`. -/
@[instance_reducible] noncomputable def simpleContourPathDataFintype
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (S : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (removed : Set {γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height // γ ∈ S}) :
    Fintype (SimpleContourPathData S A removed) := by
  classical
  letI : Fintype {γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height // γ ∈ S} :=
    Fintype.ofFinite _
  exact Fintype.ofFinite _

/-- The first and second sample contour sets attached to a simple path record. -/
def simpleContourPathDataFirstTypes
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    {S : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)}
    {A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L)}
    {removed : Set {γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height // γ ∈ S}}
    (d : SimpleContourPathData S A removed) :
    Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height) :=
  simpleContourPathFirstCarrierTypes (G :=
    TiltedIsing.Impl.Ising.cylinderContourGas L height) Subtype.val
      d.1.val d.2.1 d.2.2.1 d.2.2.2.1

def simpleContourPathDataSecondTypes
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    {S : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)}
    {A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L)}
    {removed : Set {γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height // γ ∈ S}}
    (d : SimpleContourPathData S A removed) :
    Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height) :=
  simpleContourPathSecondCarrierTypes (G :=
    TiltedIsing.Impl.Ising.cylinderContourGas L height) Subtype.val
      d.1.val d.2.1 d.2.2.1 d.2.2.2.1

/-- A sample pair contains a simple colored path if every contour in its two color classes is
present in the corresponding gas. -/
def simpleContourPathOccurs
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    {S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)}
    {A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L)}
    (d : SimpleContourPathData S A {γ : S | γ.val ∉ S'})
    (p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))) : Prop :=
  simpleContourPathDataFirstTypes d ⊆ p.1.val.val ∧
    simpleContourPathDataSecondTypes d ⊆ p.2.val.val

/-- A removed-component event is covered by a simple continuation path whose prescribed color
classes occur in the two sampled gases (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_exists_occurringSimplePath
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) (hS' : S' ⊆ S)
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))
    (he : removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (TiltedIsing.Impl.Ising.contourWindowTypes A) p) :
    ∃ d : SimpleContourPathData S A {γ : S | γ.val ∉ S'}, simpleContourPathOccurs d p := by
  classical
  letI : DecidableEq (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height) :=
    fun a b => Classical.propDecidable (a = b)
  obtain ⟨n, first, i, q, hs, hc⟩ := removedComponentEvent_exists_simpleContourPath S S' hS' A p he
  let c := contourPathStartingColor first
  let jn : Fin S.card := ⟨n, hs.1⟩
  let q' : {q : TiltedIsing.Impl.Ising.ContourContinuation {γ // γ ∈ S} n //
      TiltedIsing.Impl.Ising.IsSimpleContourPath S A {γ : S | γ.val ∉ S'} n c i q} :=
    ⟨q, by simpa [c] using hs⟩
  let d : SimpleContourPathData S A {γ : S | γ.val ∉ S'} := ⟨jn, c, i, q'⟩
  refine ⟨d, ?_⟩
  constructor
  · intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨j, hj, hval⟩
    have hpar : (c.val + j.val) % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hm := hc j
    rw [if_pos hpar] at hm
    exact hval ▸ hm
  · intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨j, hj, hval⟩
    have hpar : (c.val + j.val) % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hnot : ¬ (c.val + j.val) % 2 = 0 := by omega
    have hm := hc j
    rw [if_neg hnot] at hm
    exact hval ▸ hm

/-- Union bound over every simple alternating path in the finite cutoff gas. The event is the
removed-component connection event; each path cost is the product of the activities of the two
prescribed color classes (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_mass_le_sumSimplePathActivityProducts
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    {z : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height → NNReal}
    (S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
    (hS' : S' ⊆ S)
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (π : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) z
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))
    (ρ : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) z
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))) :
    (∑' p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
      if removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
          (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
          (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
          (TiltedIsing.Impl.Ising.contourWindowTypes A) p then
        lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
    ∑' d : SimpleContourPathData S A {γ : S | γ.val ∉ S'},
      (∏ γ ∈ simpleContourPathDataFirstTypes d, (z γ : ENNReal)) *
        (∏ γ ∈ simpleContourPathDataSecondTypes d, (z γ : ENNReal)) := by
  classical
  letI := gasAllowedFamilyFintype
    (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S
  letI := gasAllowedFamilyFintype
    (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S'
  letI : Fintype (GasAllowedPair
      (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))) :=
    @instFintypeProd _ _
      (gasAllowedFamilyFintype (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S)
      (gasAllowedFamilyFintype (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S')
  letI : Fintype (SimpleContourPathData S A {γ : S | γ.val ∉ S'}) :=
    simpleContourPathDataFintype S A _
  let event : GasAllowedPair
      (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) → Prop :=
    fun p => removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (TiltedIsing.Impl.Ising.contourWindowTypes A) p
  let occurs : SimpleContourPathData S A {γ : S | γ.val ∉ S'} →
      GasAllowedPair
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) → Prop :=
    fun d p => simpleContourPathOccurs d p
  let pairMass : GasAllowedPair
      (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) → ENNReal :=
    fun p => lawPMF π p.1 * lawPMF ρ p.2
  let pathMass : SimpleContourPathData S A {γ : S | γ.val ∉ S'} → ENNReal := fun d =>
    gasPairColoredCollectionsEventMass π ρ
      (simpleContourPathDataFirstTypes d) (simpleContourPathDataSecondTypes d)
  have hcover : ∀ p ∈ (Finset.univ : Finset (GasAllowedPair
      (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))), event p →
        ∃ d ∈ (Finset.univ : Finset (SimpleContourPathData S A {γ : S | γ.val ∉ S'})),
          occurs d p := by
    intro p hp he
    obtain ⟨d, hd⟩ := removedComponentEvent_exists_occurringSimplePath S S' hS' A p he
    exact ⟨d, Finset.mem_univ _, hd⟩
  have hpath : ∀ d ∈ (Finset.univ : Finset (SimpleContourPathData S A
      {γ : S | γ.val ∉ S'})),
      (∑ p ∈ (Finset.univ : Finset (GasAllowedPair
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))),
        if occurs d p then pairMass p else 0) ≤ pathMass d := by
    intro d hd
    change (∑ p : GasAllowedPair
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
        if simpleContourPathOccurs d p then lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      gasPairColoredCollectionsEventMass π ρ
        (simpleContourPathDataFirstTypes d) (simpleContourPathDataSecondTypes d)
    change (∑ p : GasAllowedPair
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
        if simpleContourPathOccurs d p then lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      (∑' p : GasAllowedPair
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
        if gasPairContainsColoredCollections
          (simpleContourPathDataFirstTypes d) (simpleContourPathDataSecondTypes d) p then
          lawPMF π p.1 * lawPMF ρ p.2 else 0)
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro p hp
    exact le_rfl
  have h := finiteEventMass_le_sumPathOccurrenceMass
    (samples := (Finset.univ : Finset (GasAllowedPair
      (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))))
    (paths := (Finset.univ : Finset (SimpleContourPathData S A
      {γ : S | γ.val ∉ S'}))) (mass := pairMass) (event := event) (occurs := occurs)
    (pathMass := pathMass) hcover hpath
  calc
    (∑' p : GasAllowedPair
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
      if event p then pairMass p else 0) ≤
        ∑' d : SimpleContourPathData S A {γ : S | γ.val ∉ S'}, pathMass d := by
      simp only [tsum_fintype]
      simpa [event, pairMass, pathMass] using h
    _ ≤ ∑' d : SimpleContourPathData S A {γ : S | γ.val ∉ S'},
        (∏ γ ∈ simpleContourPathDataFirstTypes d, (z γ : ENNReal)) *
          (∏ γ ∈ simpleContourPathDataSecondTypes d, (z γ : ENNReal)) := by
      simp only [tsum_fintype]
      apply Finset.sum_le_sum
      intro d hd
      change gasPairColoredCollectionsEventMass π ρ
        (simpleContourPathDataFirstTypes d) (simpleContourPathDataSecondTypes d) ≤ _
      calc
        gasPairColoredCollectionsEventMass π ρ
            (simpleContourPathDataFirstTypes d) (simpleContourPathDataSecondTypes d) =
          gasPairColoredCollectionOccurrenceMass π ρ
            (simpleContourPathDataFirstTypes d) (simpleContourPathDataSecondTypes d) :=
          gasPairColoredCollectionsEventMass_eq_occurrenceMass π ρ _ _
        _ ≤ _ := gasPairColoredCollectionOccurrenceMass_le_activityProduct π ρ _ _

/-- A specified alternating path has occurrence probability at most the product of its
activities. This is stated on the original pair of independent samples, not merely on occurrence
subtypes (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem gasPairColoredCollectionsEventMass_le_activityProduct
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (J K : Finset G.Carrier) :
    gasPairColoredCollectionsEventMass π ρ J K ≤
      (∏ γ ∈ J, (z γ : ENNReal)) * (∏ γ ∈ K, (z γ : ENNReal)) := by
  rw [gasPairColoredCollectionsEventMass_eq_occurrenceMass]
  exact gasPairColoredCollectionOccurrenceMass_le_activityProduct π ρ J K

/-- The mass-weighted source path activity as a nonnegative gas weight
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourPathActivityNNReal {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (β : ℝ) (γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height) : NNReal :=
  ⟨TiltedIsing.Impl.Ising.contourPathActivity β γ, by
    dsimp [TiltedIsing.Impl.Ising.contourPathActivity,
      TiltedIsing.Impl.Ising.MatchingCylinder.activity]
    positivity⟩

/-- For nonnegative inverse temperature, the source path activity dominates the
Boltzmann activity at each contour (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem contourBoltzmannActivity_le_pathActivityNNReal
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (β : ℝ) (hβ : 0 ≤ β)
    (γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height) :
    TiltedIsing.Impl.Ising.contourBoltzmannActivity β γ ≤ contourPathActivityNNReal β γ := by
  apply NNReal.coe_le_coe.mpr
  change TiltedIsing.Impl.Ising.MatchingCylinder.activity β γ ≤
    TiltedIsing.Impl.Ising.contourPathActivity β γ
  rw [TiltedIsing.Impl.Ising.contourPathActivity]
  have hm : 0 ≤ (TiltedIsing.Impl.Ising.MatchingCylinder.mass γ : ℝ) := by positivity
  have harg : 0 ≤ β / 8 * (TiltedIsing.Impl.Ising.MatchingCylinder.mass γ : ℝ) := by
    positivity
  have hexp : 1 ≤ Real.exp (β / 8 * (TiltedIsing.Impl.Ising.MatchingCylinder.mass γ : ℝ)) :=
    Real.one_le_exp_iff.mpr harg
  have hact : 0 ≤ TiltedIsing.Impl.Ising.MatchingCylinder.activity β γ := Real.exp_nonneg _
  calc
    _ = TiltedIsing.Impl.Ising.MatchingCylinder.activity β γ * 1 := by ring
    _ ≤ TiltedIsing.Impl.Ising.MatchingCylinder.activity β γ *
        Real.exp (β / 8 * (TiltedIsing.Impl.Ising.MatchingCylinder.mass γ : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp hact

/-- A prescribed simple alternating path is bounded by the source's weighted path product. -/
theorem gasPairColoredCollectionsEventMass_le_sourceWeightedActivityProduct
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    {L₁ L₂ : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)}
    (β : ℝ) (hβ : 0 ≤ β)
    (π : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β)
      L₁)
    (ρ : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β)
      L₂)
    (J K : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) :
    gasPairColoredCollectionsEventMass
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) π ρ J K ≤
      (∏ γ ∈ J, (contourPathActivityNNReal β γ : ENNReal)) *
        (∏ γ ∈ K, (contourPathActivityNNReal β γ : ENNReal)) := by
  have hraw := gasPairColoredCollectionsEventMass_le_activityProduct π ρ J K
  have hpoint (γ : TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height) :
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β γ : ENNReal) ≤
        (contourPathActivityNNReal β γ : ENNReal) := by
    exact_mod_cast contourBoltzmannActivity_le_pathActivityNNReal β hβ γ
  have hJ : (∏ γ ∈ J,
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β γ : ENNReal)) ≤
      (∏ γ ∈ J, (contourPathActivityNNReal β γ : ENNReal)) := by
    apply Finset.prod_le_prod
    exact fun γ hγ => hpoint γ
  have hK : (∏ γ ∈ K,
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β γ : ENNReal)) ≤
      (∏ γ ∈ K, (contourPathActivityNNReal β γ : ENNReal)) := by
    apply Finset.prod_le_prod
    exact fun γ hγ => hpoint γ
  exact hraw.trans (mul_le_mul hJ hK (by positivity) (by positivity))

/-- The removed-component probability is bounded by the finite sum of the source-weighted
simple alternating path products (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_mass_le_sumWeightedSimplePathProducts
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (β : ℝ) (hβ : 0 ≤ β)
    (S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
    (hS' : S' ⊆ S)
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (π : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))
    (ρ : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β)
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))) :
    (∑' p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
      if removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
          (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
          (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
          (TiltedIsing.Impl.Ising.contourWindowTypes A) p then
        lawPMF (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) π p.1 *
          lawPMF (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) ρ p.2 else 0) ≤
    ∑' d : SimpleContourPathData S A {γ : S | γ.val ∉ S'},
      (∏ γ ∈ simpleContourPathDataFirstTypes d,
        (contourPathActivityNNReal β γ : ENNReal)) *
        (∏ γ ∈ simpleContourPathDataSecondTypes d,
          (contourPathActivityNNReal β γ : ENNReal)) := by
  classical
  letI := gasAllowedFamilyFintype
    (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S
  letI := gasAllowedFamilyFintype
    (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S'
  letI : Fintype (GasAllowedPair
      (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))) :=
    @instFintypeProd _ _
      (gasAllowedFamilyFintype (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S)
      (gasAllowedFamilyFintype (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) S')
  letI : Fintype (SimpleContourPathData S A {γ : S | γ.val ∉ S'}) :=
    simpleContourPathDataFintype S A _
  have hraw := removedComponentEvent_mass_le_sumSimplePathActivityProducts
    (z := TiltedIsing.Impl.Ising.contourBoltzmannActivity β) S S' hS' A π ρ
  simp only [tsum_fintype] at hraw ⊢
  refine hraw.trans ?_
  apply Finset.sum_le_sum
  intro d hd
  have hJ : (∏ γ ∈ simpleContourPathDataFirstTypes d,
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β γ : ENNReal)) ≤
      (∏ γ ∈ simpleContourPathDataFirstTypes d,
        (contourPathActivityNNReal β γ : ENNReal)) := by
    apply Finset.prod_le_prod
    exact fun γ hγ => by
      exact_mod_cast contourBoltzmannActivity_le_pathActivityNNReal β hβ γ
  have hK : (∏ γ ∈ simpleContourPathDataSecondTypes d,
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β γ : ENNReal)) ≤
      (∏ γ ∈ simpleContourPathDataSecondTypes d,
        (contourPathActivityNNReal β γ : ENNReal)) := by
    apply Finset.prod_le_prod
    exact fun γ hγ => by
      exact_mod_cast contourBoltzmannActivity_le_pathActivityNNReal β hβ γ
  calc
    _ ≤ _ := mul_le_mul hJ hK (by positivity) (by positivity)

/-- Probability mass of a specific colored-path occurrence event on the original sample-pair
space, bounded by the product of its activities (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem simpleContourPathPairOccurrenceMass_le_activityProduct
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (ι : Type) (toCarrier : ι → G.Carrier)
    (n : ℕ) (color : Fin 2) (i : ι)
    (q : TiltedIsing.Impl.Ising.ContourContinuation ι n) :
    gasPairColoredCollectionsEventMass π ρ
      (simpleContourPathFirstCarrierTypes toCarrier n color i q)
      (simpleContourPathSecondCarrierTypes toCarrier n color i q) ≤
        (∏ γ ∈ simpleContourPathFirstCarrierTypes toCarrier n color i q, (z γ : ENNReal)) *
          (∏ γ ∈ simpleContourPathSecondCarrierTypes toCarrier n color i q, (z γ : ENNReal)) := by
  exact gasPairColoredCollectionsEventMass_le_activityProduct π ρ _ _

/-- The path form of the two-color occurrence estimate used by the transfer sum. -/
theorem simpleContourPathOccurrenceMass_le_activityProduct
    {L M : Set G.Carrier} {z : G.Carrier → NNReal}
    (π : Law z L) (ρ : Law z M) (n : ℕ) (color : Fin 2)
    (i : G.Carrier) (q : TiltedIsing.Impl.Ising.ContourContinuation G.Carrier n) :
    gasPairColoredCollectionOccurrenceMass π ρ
      (simpleContourPathFirstTypes n color i q)
      (simpleContourPathSecondTypes n color i q) ≤
        (∏ γ ∈ simpleContourPathFirstTypes n color i q, (z γ : ENNReal)) *
          (∏ γ ∈ simpleContourPathSecondTypes n color i q, (z γ : ENNReal)) := by
  exact gasPairColoredCollectionOccurrenceMass_le_activityProduct π ρ _ _

end TiltedIsing.Impl.Ising.ContourGas

end

/-!
## Finite removed-component path witness

```lean
theorem removedComponentEvent_exists_simpleContourPath
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) (hS' : S' ⊆ S)
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))
    (he : removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
      (TiltedIsing.Impl.Ising.contourWindowTypes A) p) :
    ∃ (n : ℕ) (first : Bool) (i : {γ // γ ∈ S})
      (q : TiltedIsing.Impl.Ising.ContourContinuation {γ // γ ∈ S} n),
      TiltedIsing.Impl.Ising.IsSimpleContourPath S A {γ : S | γ.val ∉ S'}
        n (contourPathStartingColor first) i q ∧
      (∀ j : Fin (n + 1),
        if ((contourPathStartingColor first).val + j.val) % 2 = 0 then
          (TiltedIsing.Impl.Ising.contourPathVertex n i q j).val ∈ p.1.val.val else
          (TiltedIsing.Impl.Ising.contourPathVertex n i q j).val ∈ p.2.val.val)
```

- The nested cutoffs are `S' ⊆ S`; the two sampled compatible families have allowed types `S` and `S'`.
- `A` is the finite window; `contourWindowTypes A` is the set of contours whose fillings meet it.
- `he` is the removed-component event joining that set to a contour in `S \\ S'`.
- The conclusion constructs the source's exact simple alternating continuation path with a window root and removed endpoint (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
- This witness supplies the path cover used by the weighted union bound below.
-/

/-!
## Probability of one prescribed colored collection

```lean
theorem gasPairColoredCollectionsEventMass_le_sourceWeightedActivityProduct
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    {L₁ L₂ : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)}
    (β : ℝ) (hβ : 0 ≤ β)
    (π : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β) L₁)
    (ρ : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β) L₂)
    (J K : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)) :
    gasPairColoredCollectionsEventMass
        (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) π ρ J K ≤
      (∏ γ ∈ J, (contourPathActivityNNReal β γ : ENNReal)) *
        (∏ γ ∈ K, (contourPathActivityNNReal β γ : ENNReal))
```

- `L₁,L₂` are the two allowed contour classes and `π,ρ` their independent normalized gas laws.
- `J,K` prescribe which contours from the first and second colors all occur.
- The bound is the product of the corresponding source path activities. Collection deletion
  bounds each raw Boltzmann factor; `contourBoltzmannActivity_le_pathActivityNNReal` supplies
  the mass factor for `β ≥ 0`.
-/

/-!
## Weighted event-to-path union bound

```lean
theorem removedComponentEvent_mass_le_sumWeightedSimplePathProducts
    {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L → ℝ}
    (β : ℝ) (hβ : 0 ≤ β)
    (S S' : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
    (hS' : S' ⊆ S)
    (A : Finset (TiltedIsing.Impl.Ising.MatchingCylinder.CubeClass L))
    (π : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β)
      (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)))
    (ρ : Law (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
      (TiltedIsing.Impl.Ising.contourBoltzmannActivity β)
      (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))) :
    (∑' p : GasAllowedPair (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
        (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
        (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height)),
      if removedComponentEvent (G := TiltedIsing.Impl.Ising.cylinderContourGas L height)
          (S : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
          (S' : Set (TiltedIsing.Impl.Ising.MatchingCylinder.Contour L height))
          (TiltedIsing.Impl.Ising.contourWindowTypes A) p then
        lawPMF (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) π p.1 *
          lawPMF (G := TiltedIsing.Impl.Ising.cylinderContourGas L height) ρ p.2 else 0) ≤
    ∑' d : SimpleContourPathData S A {γ : S | γ.val ∉ S'},
      (∏ γ ∈ simpleContourPathDataFirstTypes d,
        (contourPathActivityNNReal β γ : ENNReal)) *
        (∏ γ ∈ simpleContourPathDataSecondTypes d,
          (contourPathActivityNNReal β γ : ENNReal))
```

- `β` and its nonnegativity are the source inverse-temperature regime used to increase each
  Boltzmann activity to its mass-weighted path activity.
- `S' ⊆ S` are the nested allowed contour families; `π` and `ρ` are their normalized gas laws.
- `A` selects contours whose fillings meet the observation window.
- The left side is the product-law mass of the removed-component event joining those contours to
  a contour removed from the smaller family.
- `SimpleContourPathData` indexes the source's finite set of simple alternating continuation
  paths, including both starting colors and the endpoint restriction.
- The two finite products are the mass-weighted contour activities of the alternating colors.
- Each path event is bounded by collection deletion on the two independent gas samples; the
  finite union bound then gives the conclusion.
-/
