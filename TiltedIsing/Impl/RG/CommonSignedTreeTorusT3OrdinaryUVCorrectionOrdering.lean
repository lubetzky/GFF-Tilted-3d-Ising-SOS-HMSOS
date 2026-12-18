-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVTaggedReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionMoment
import TiltedIsing.Impl.RG.FirstTreesWickRelabel
import Mathlib.Tactic

/-! # The binary correction datum of a labelled quartic ordering -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The two contracted labels precede the four receiving labels. -/
@[expose] def quarticCorrectionRole (i : Fin 6) : FirstTreeFieldRole :=
  if i = 0 then .fastBlack else if i = 1 then .fastWhite else .external

/-- Label zero is the contracted black occurrence. -/
theorem quarticCorrectionRole_black (i : Fin 6) :
    quarticCorrectionRole i = .fastBlack ↔ i = 0 := by
  by_cases h : i = 0 <;> by_cases h' : i = 1 <;> simp [quarticCorrectionRole, h, h']

/-- Label one is the contracted white occurrence. -/
theorem quarticCorrectionRole_white (i : Fin 6) :
    quarticCorrectionRole i = .fastWhite ↔ i = 1 := by
  by_cases h : i = 0 <;> by_cases h' : i = 1 <;> simp_all [quarticCorrectionRole]

/-- The canonical selection divides the same six labelled occurrences into roles. -/
theorem quarticCorrectionRole_eq_at_order
    (f r : Fin 2 → ℕ) (select : JetKernelOneStepSelections f r)
    (color : (i : Fin 2) → Fin (f i) → Bool)
    (order : (Σ i : Fin 2, Fin (f i)) ≃ Fin 6) (leg : Fin 6 → JetLeg)
    (hB : (leg 0).1.val % 2 = 0) (hW : (leg 1).1.val % 2 ≠ 0)
    (hkeep : ∀ i j, j ∈ (select i).val ↔ 2 ≤ (order ⟨i,j⟩).val)
    (hcolor : ∀ i j, color i j = decide ((leg (order ⟨i,j⟩)).1.val % 2 = 0))
    (a : Fin (Fintype.card (JetKernelOneStepInputSlots f))) :
    jetKernelOneStepInputRole select (fun i j => jetKernelOneStepColorRepresentative (color i j)) a =
      quarticCorrectionRole (order ((jetKernelOneStepInputEnum f).symm a)) := by
  let z := (jetKernelOneStepInputEnum f).symm a
  have hcol : (jetKernelOneStepColorRepresentative (color z.1 z.2)).1.val % 2 = 0 ↔
      (leg (order z)).1.val % 2 = 0 := by
    rw [hcolor]
    by_cases hc : (leg (order z)).1.val % 2 = 0 <;>
      simp [hc, jetKernelOneStepColorRepresentative]
  change (if z.2 ∈ (select z.1).val then .external
      else if (jetKernelOneStepColorRepresentative (color z.1 z.2)).1.val % 2 = 0
        then .fastBlack else .fastWhite) = quarticCorrectionRole (order z)
  rw [if_congr (hkeep z.1 z.2) rfl (if_congr hcol rfl rfl)]
  unfold quarticCorrectionRole
  rcases (show (order z) = 0 ∨ (order z) = 1 ∨ 2 ≤ (order z).val by
    rcases lt_or_ge (order z).val 2 with hz | hz
    · have ht : (order z).val = 0 ∨ (order z).val = 1 := by omega
      exact ht.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr hz)) with hz | hz | hz
  · simp [hz, hB]
  · simp [hz, hW]
  · have h0 : order z ≠ 0 := fun h => by simp [h] at hz
    have h1 : order z ≠ 1 := fun h => by simp [h] at hz
    simp [hz, h0, h1]

/-- Given an ordering of the six original occurrences, the actual
correction datum retains the last four labels and takes its colour
mask from the assigned legs. Labels zero and one identify the unique
contracted black and white occurrences. -/
@[expose] noncomputable def physicalT3BinaryQuarticCorrectionDatum
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (leg : Fin 6 → JetLeg)
    (hB : (leg 0).1.val % 2 = 0) (hW : (leg 1).1.val % 2 ≠ 0) :
    {d : JetKernelOneStepColorDatum 2 // d.pairs = 1 ∧ d.external = 4} := by
  let f (i : Fin 2) := degree i + 2
  let keep (i : Fin 2) := Finset.univ.filter fun j : Fin (f i) => 2 ≤ (order ⟨i,j⟩).val
  let select (i : Fin 2) : {s : Finset (Fin (f i)) // s.card = (keep i).card} :=
    ⟨keep i, rfl⟩
  let color (i : Fin 2) (j : Fin (f i)) := decide ((leg (order ⟨i,j⟩)).1.val % 2 = 0)
  let E := (jetKernelOneStepInputEnum f).symm.trans order
  let role := jetKernelOneStepInputRole select
    (fun i j => jetKernelOneStepColorRepresentative (color i j))
  have hrole (a : Fin (Fintype.card (JetKernelOneStepInputSlots f))) :
      role a = quarticCorrectionRole (E a) :=
    quarticCorrectionRole_eq_at_order f _ select color order leg hB hW
      (fun i j => by simp [select, keep]) (fun _ _ => rfl) a
  have hcount (r : FirstTreeFieldRole) :
      firstTreeRoleCount role r = firstTreeRoleCount quarticCorrectionRole r :=
    Fintype.card_congr (Equiv.subtypeEquiv E (fun a => by rw [hrole]))
  have hb : firstTreeRoleCount role .fastBlack = 1 := by
    rw [hcount]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight quarticCorrectionRole_black)).trans
      (Fintype.card_subtype_eq (0 : Fin 6))
  have hw : firstTreeRoleCount role .fastWhite = 1 := by
    rw [hcount]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight quarticCorrectionRole_white)).trans
      (Fintype.card_subtype_eq (1 : Fin 6))
  have hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack :=
    hw.trans hb.symm
  have hext : firstTreeRoleCount role .external = 4 := by
    have h := Fintype.card_congr ((firstTreeBalancedRoleEnum role hbal).trans E)
    simp only [Fintype.card_fin, hb] at h
    omega
  let datum : JetKernelOneStepColorDatum 2 :=
    { arity_pos := by decide
      degree := degree
      retained := fun i => (keep i).card
      selection := select
      color := color
      balanced := hbal
      nonconstant := hext.symm ▸ (by decide : 2 ≤ 4)
      even := even }
  exact ⟨datum, hb, hext⟩

/-- The native mask is satisfied on the whole original child word,
including the contracted occurrence. -/
theorem physicalT3_binaryQuarticCorrectionDatum_mask
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (leg : Fin 6 → JetLeg)
    (hB : (leg 0).1.val % 2 = 0) (hW : (leg 1).1.val % 2 ≠ 0)
    (i : Fin 2) :
    let d := (physicalT3BinaryQuarticCorrectionDatum degree even order leg hB hW).val
    let word (j : Fin (d.family.words i).length) :=
      leg (order ⟨i, Fin.cast (d.length i) j⟩)
    d.mask i word := by
  intro d word j
  change (word j).1.val % 2 = 0 ↔ decide ((word j).1.val % 2 = 0) = true
  simp

/-- The actual canonical family on the binary datum reads each
labelled slot in its ordered child. Its two contracted labels are
independent of the ordering of the four surviving slots. -/
theorem physicalT3_binaryQuarticCorrectionDatum_occurrenceEquiv
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (leg : Fin 6 → JetLeg)
    (hB : (leg 0).1.val % 2 = 0) (hW : (leg 1).1.val % 2 ≠ 0) :
    let d := (physicalT3BinaryQuarticCorrectionDatum degree even order leg hB hW).val
    ∃ e : Fin (d.pairs + d.pairs + d.external) ≃ Fin 6,
      (∀ i (j : Fin (d.family.words i).length),
        e ((d.family.words i).get j) = order ⟨i, Fin.cast (d.length i) j⟩) ∧
      (∀ k, d.family.owner k = (order.symm (e k)).1) ∧
      (∀ i : Fin d.pairs, e (Fin.castAdd d.external (Fin.castAdd d.pairs i)) = 0) ∧
      (∀ i : Fin d.pairs, e (Fin.castAdd d.external (Fin.natAdd d.pairs i)) = 1) := by
  intro d
  let f (i : Fin 2) := d.degree i + 2
  let orderD : (Σ i : Fin 2, Fin (f i)) ≃ Fin 6 := order
  let enum := jetKernelOneStepInputEnum f
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let A := firstTreeBalancedRoleEnum role d.balanced
  let E := enum.symm.trans orderD
  have hrole a : role a = quarticCorrectionRole (E a) := by
    apply quarticCorrectionRole_eq_at_order f _ d.selection d.color orderD leg hB hW
    · intro i j
      change j ∈ Finset.univ.filter (fun j : Fin (f i) => 2 ≤ (orderD ⟨i,j⟩).val) ↔ _
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩⟩
    · exact fun _ _ => rfl
  refine ⟨A.trans E, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hj : (d.family.words i).get j = A.symm (enum ⟨i, Fin.cast (d.length i) j⟩) := by
      let labels (k : Fin (f i)) := A.symm (enum ⟨i,k⟩)
      have hl : d.family.words i = List.ofFn labels :=
        List.map_ofFn (f := fun k : Fin (f i) => enum ⟨i,k⟩) (g := A.symm)
      have hget {l₁ l₂ : List (Fin (d.pairs + d.pairs + d.external))}
          (he : l₁ = l₂) (k : Fin l₁.length) :
          l₁.get k = l₂.get (Fin.cast (congrArg List.length he) k) := by
        subst l₂
        rfl
      exact (hget hl j).trans (List.get_ofFn labels _)
    rw [hj]
    let k : JetKernelOneStepInputSlots f := ⟨i, Fin.cast (d.length i) j⟩
    calc
      _ = orderD (enum.symm (enum k)) :=
        congrArg (fun u => orderD (enum.symm u)) (A.apply_symm_apply (enum k))
      _ = _ := congrArg orderD (enum.symm_apply_apply k)
  · intro k
    exact congrArg Sigma.fst (orderD.symm_apply_apply (enum.symm (A k))).symm
  · intro i
    apply (quarticCorrectionRole_black _).mp
    change quarticCorrectionRole (E (A (Fin.castAdd d.external (Fin.castAdd d.pairs i)))) = _
    rw [← hrole]
    exact firstTreeBalancedRoleEnum_black role d.balanced i
  · intro i
    apply (quarticCorrectionRole_white _).mp
    change quarticCorrectionRole (E (A (Fin.castAdd d.external (Fin.natAdd d.pairs i)))) = _
    rw [← hrole]
    exact firstTreeBalancedRoleEnum_white role d.balanced i

private theorem binaryQuarticWickHistory_nonempty
    {q : ℕ} (hq : q = 1) (b w : Fin q → Fin 2)
    (hb : b ⟨0, by omega⟩ ≠ w ⟨0, by omega⟩) :
    Nonempty (JetKernelOneStepWickHistories b w) := by
  subst q
  let edge : ForestPair (Fin 2) := ⟨(0,1), by decide⟩
  have htree : ({edge} : Finset (ForestPair (Fin 2))) ∈ wickSpanningTrees := by
    apply (firstTree_mem_wickSpanningTrees_iff _).mpr
    have he : forestEdgeSetGraph (fun e : ForestPair (Fin 2) => e.1.1)
        (fun e : ForestPair (Fin 2) => e.1.2) {edge} = ⊤ := by
      ext i j
      rw [SimpleGraph.top_adj]
      simp only [forestEdgeSetGraph, Finset.toList_singleton, forestHistoryGraph, forestJoinEdge,
        bot_sup_eq, SimpleGraph.edge_adj]
      fin_cases i <;> fin_cases j <;> decide
    rw [he, SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card]
    decide
  refine ⟨⟨⟨{edge}, htree⟩, ?_⟩⟩
  change {h : ContractionHistory 1 ({edge} : Finset _).toList.length //
    h ∈ compatibleContractionHistories _ b w}
  rw [Finset.toList_singleton]
  refine ⟨⟨0, 0, ()⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hpair : s(b 0, w 0) = s((0 : Fin 2), 1) := by
    change b 0 ≠ w 0 at hb
    have two (i : Fin 2) : i = 0 ∨ i = 1 := by
      have hh : i.val = 0 ∨ i.val = 1 := by omega
      exact hh.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rcases two (b 0) with h₁ | h₁ <;> rcases two (w 0) with h₂ | h₂
    · exact (hb (h₁.trans h₂.symm)).elim
    · rw [h₁, h₂]
    · rw [h₁, h₂, Sym2.eq_swap]
    · exact (hb (h₁.trans h₂.symm)).elim
  exact ⟨hpair, trivial⟩

/-- The unique lower pair at a binary primitive-compensator address
has its two actual child owners. The resulting Wick history lives on
the canonical colour datum, for either ordering of its children. -/
theorem physicalT3_binaryQuarticCorrectionDatum_hasWickHistory
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (leg : Fin 6 → JetLeg)
    (hB : (leg 0).1.val % 2 = 0) (hW : (leg 1).1.val % 2 ≠ 0)
    (hjoin : (order.symm 0).1 ≠ (order.symm 1).1) :
    let d := (physicalT3BinaryQuarticCorrectionDatum degree even order leg hB hW).val
    Nonempty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) := by
  intro d
  have hq : d.pairs = 1 :=
    (physicalT3BinaryQuarticCorrectionDatum degree even order leg hB hW).property.1
  obtain ⟨e, _, howner, hblack, hwhite⟩ :=
    physicalT3_binaryQuarticCorrectionDatum_occurrenceEquiv degree even order leg hB hW
  apply binaryQuarticWickHistory_nonempty hq
  intro h
  let i : Fin d.pairs := ⟨0, by omega⟩
  change d.family.owner (Fin.castAdd d.external (Fin.castAdd d.pairs i)) =
    d.family.owner (Fin.castAdd d.external (Fin.natAdd d.pairs i)) at h
  apply hjoin
  calc
    (order.symm 0).1 =
        d.family.owner (Fin.castAdd d.external (Fin.castAdd d.pairs i)) := by
      exact ((howner _).trans (congrArg (fun a => (order.symm a).1) (hblack i))).symm
    _ = _ := h
    _ = (order.symm 1).1 :=
      (howner _).trans (congrArg (fun a => (order.symm a).1) (hwhite i))

/-- An ordered primitive-compensator word produces an actual binary
address once its two-site internal tuple is retained. The receiving
word is fixed in the order of labels two through five. The output
permutation restores that same word at every ordering of the children. -/
theorem physicalT3_binaryQuarticCorrectionAddress_of_order
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (hjoin : (order.symm 0).1 ≠ (order.symm 1).1) :
    let d := (physicalT3BinaryQuarticCorrectionDatum degree even order (Prod.fst ∘ full) hB hW).val
    let hq := (physicalT3BinaryQuarticCorrectionDatum degree even order
      (Prod.fst ∘ full) hB hW).property.1
    let hn := (physicalT3BinaryQuarticCorrectionDatum degree even order
      (Prod.fst ∘ full) hB hW).property.2
    let z (j : Fin (d.pairs + d.pairs)) :=
      full ⟨j.val, by have h : d.pairs = 1 := hq; have := j.isLt; omega⟩
    let ext (j : Fin d.external) :=
      full ⟨2 + j.val, by have h : d.external = 4 := hn; have := j.isLt; omega⟩
    ∀ (F : PhysicalT3PlaneShellCutoff), z ∈ F.internal d.pairs →
      ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
        v.2.2.1.val = z ∧
        ∀ i (j : Fin (d.family.words i).length),
          physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
            full (order ⟨i, Fin.cast (d.length i) j⟩) := by
  intro d hq hn z ext F hz
  obtain ⟨e, hword, _, hblack, hwhite⟩ :=
    physicalT3_binaryQuarticCorrectionDatum_occurrenceEquiv degree even order
      (Prod.fst ∘ full) hB hW
  obtain ⟨hist⟩ := physicalT3_binaryQuarticCorrectionDatum_hasWickHistory degree even order
    (Prod.fst ∘ full) hB hW hjoin
  have hpairs : d.pairs = 1 := hq
  have hexternal : d.external = 4 := hn
  have hp : 0 < d.pairs := hpairs.symm ▸ Nat.zero_lt_one
  let j₀ : Fin d.pairs := ⟨0, hp⟩
  let lift (j : Fin d.external) := Fin.natAdd (d.pairs + d.pairs) j
  have htail (j : Fin d.external) : 2 ≤ (e (lift j)).val := by
    have hB' : (e (lift j)).val ≠ 0 := by
      intro he
      have h := e.injective ((Fin.ext he : e (lift j) = 0).trans (hblack j₀).symm)
      have hv := congrArg Fin.val h
      change d.pairs + d.pairs + j.val = 0 at hv
      omega
    have hW' : (e (lift j)).val ≠ 1 := by
      intro he
      have h := e.injective ((Fin.ext he : e (lift j) = 1).trans (hwhite j₀).symm)
      have hv := congrArg Fin.val h
      change d.pairs + d.pairs + j.val = d.pairs at hv
      omega
    omega
  let σ (j : Fin d.external) : Fin d.external :=
    ⟨(e (lift j)).val - 2, by
      have h : (e (lift j)).val - 2 < 4 := by have := (e (lift j)).isLt; omega
      exact h.trans_le hexternal.symm.le⟩
  have hinj : Function.Injective σ := by
    intro j k h
    have hv := congrArg Fin.val h
    change (e (lift j)).val - 2 = (e (lift k)).val - 2 at hv
    have he : e (lift j) = e (lift k) := Fin.ext (by have := htail j; have := htail k; omega)
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective he)))
  let π := Equiv.ofBijective σ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs) :=
    ⟨Fin.elim0, π, ⟨z,hz⟩, hist⟩
  refine ⟨v, rfl, ?_⟩
  intro i j
  rw [← hword i j]
  change jetKernelOneStepOccurrences z ((Prod.fst ∘ ext) ∘ π) ((Prod.snd ∘ ext) ∘ π)
    ((d.family.words i).get j) = full (e ((d.family.words i).get j))
  generalize (d.family.words i).get j = k
  refine Fin.addCases (m := d.pairs + d.pairs) (n := d.external) ?_ ?_ k
  · intro j
    refine (Fin.append_left z (fun l : Fin d.external => ext (π l)) j).trans ?_
    apply congrArg full
    refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_ j
    · intro l
      refine (Fin.ext ?_).trans (hblack l).symm
      change l.val = 0
      have := l.isLt
      omega
    · intro l
      refine (Fin.ext ?_).trans (hwhite l).symm
      change d.pairs + l.val = 1
      have := l.isLt
      omega
  · intro l
    refine (Fin.append_right z (fun l : Fin d.external => ext (π l)) l).trans ?_
    change ext (π l) = full (e (lift l))
    apply congrArg full
    apply Fin.ext
    change 2 + ((e (lift l)).val - 2) = (e (lift l)).val
    have := htail l
    omega

end TiltedIsing.Impl.RG.Packet3
