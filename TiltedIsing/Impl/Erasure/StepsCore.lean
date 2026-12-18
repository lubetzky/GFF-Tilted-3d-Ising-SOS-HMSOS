-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Erasure.IsingErasureSpec
public import TiltedIsing.Impl.Tetris.PhaseTreeNodes
import TiltedIsing.Impl.PhaseTree.PeriodicConfiguration
import TiltedIsing.Impl.PhaseTree.Tree
import Mathlib.Tactic

/-!
# Elementary proof steps for surface erasure

The statements here formalize the tree-cut, bubble-free, and symmetry steps in
§6.6.1 [`sec:ising-bubbles`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Erasure

/-- Central inversion of cube indices, which exchanges the two tilted ends
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def endSpinReversalCoordinate (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-c.1 - 1, -c.2.1 - 1, -c.2.2 - 1)

/-- Reverse the two ends and flip spins, using central inversion of cube indices
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def endSpinReversal (σ : ℤ × ℤ × ℤ → Bool) : ℤ × ℤ × ℤ → Bool :=
  fun c => !(σ (endSpinReversalCoordinate c))

theorem endSpinReversalCoordinate_invol (c : ℤ × ℤ × ℤ) :
    endSpinReversalCoordinate (endSpinReversalCoordinate c) = c := by
  simp [endSpinReversalCoordinate]

theorem inPeriodLattice_neg (n Θ₁ Θ₂ : ℕ+) {γ : ℤ × ℤ × ℤ}
    (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (-γ) := by
  rcases hγ with ⟨a, b, rfl⟩
  refine ⟨-a, -b, ?_⟩
  ext <;> simp <;> ring

theorem starAdj_endSpinReversal {a b : ℤ × ℤ × ℤ}
    (h : TiltedIsing.StarAdj a b) :
    TiltedIsing.StarAdj (endSpinReversalCoordinate a)
      (endSpinReversalCoordinate b) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro heq
    apply hne
    have h := congrArg endSpinReversalCoordinate heq
    simpa only [endSpinReversalCoordinate_invol] using h
  · change
      ((endSpinReversalCoordinate a).1 - (endSpinReversalCoordinate b).1) ^ 2 +
        ((endSpinReversalCoordinate a).2.1 - (endSpinReversalCoordinate b).2.1) ^ 2 +
        ((endSpinReversalCoordinate a).2.2 - (endSpinReversalCoordinate b).2.2) ^ 2 ≤ 2
    have h₁ : (endSpinReversalCoordinate a).1 - (endSpinReversalCoordinate b).1 =
        b.1 - a.1 := by simp [endSpinReversalCoordinate]; ring
    have h₂ : (endSpinReversalCoordinate a).2.1 - (endSpinReversalCoordinate b).2.1 =
        b.2.1 - a.2.1 := by simp [endSpinReversalCoordinate]; ring
    have h₃ : (endSpinReversalCoordinate a).2.2 - (endSpinReversalCoordinate b).2.2 =
        b.2.2 - a.2.2 := by simp [endSpinReversalCoordinate]; ring
    rw [h₁, h₂, h₃]
    have hs₁ : (b.1 - a.1) ^ 2 = (a.1 - b.1) ^ 2 := by
      rw [show b.1 - a.1 = -(a.1 - b.1) by abel, neg_sq]
    have hs₂ : (b.2.1 - a.2.1) ^ 2 = (a.2.1 - b.2.1) ^ 2 := by
      rw [show b.2.1 - a.2.1 = -(a.2.1 - b.2.1) by abel, neg_sq]
    have hs₃ : (b.2.2 - a.2.2) ^ 2 = (a.2.2 - b.2.2) ^ 2 := by
      rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by abel, neg_sq]
    rw [hs₁, hs₂, hs₃]
    exact hdist

theorem endSpinReversal_unit (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    endSpinReversalCoordinate (c + TiltedIsing.unitVec i) +
        TiltedIsing.unitVec i = endSpinReversalCoordinate c := by
  fin_cases i <;> simp [endSpinReversalCoordinate, TiltedIsing.unitVec] <;> abel

theorem sameSpinComponent_endSpinReversal (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) {c d : ℤ × ℤ × ℤ}
    (h : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ (endSpinReversal σ)
      (endSpinReversalCoordinate c) (endSpinReversalCoordinate d) := by
  induction h with
  | refl => exact .refl
  | @tail a b hprev hstep ih =>
      have hspin : endSpinReversal σ (endSpinReversalCoordinate a) =
          endSpinReversal σ (endSpinReversalCoordinate b) := by
        simp only [endSpinReversal, endSpinReversalCoordinate_invol, hstep.1]
      rcases hstep.2 with hadj | hperiod
      · exact Relation.ReflTransGen.tail ih ⟨hspin, Or.inl (starAdj_endSpinReversal hadj)⟩
      · have hdelta : endSpinReversalCoordinate b - endSpinReversalCoordinate a =
            -(b - a) := by
          ext <;> simp [endSpinReversalCoordinate] <;> abel
        exact Relation.ReflTransGen.tail ih ⟨hspin, Or.inr
          (hdelta ▸ inPeriodLattice_neg n Θ₁ Θ₂ hperiod)⟩

theorem endSpinReversal_double (σ : ℤ × ℤ × ℤ → Bool) :
    endSpinReversal (endSpinReversal σ) = σ := by
  funext c
  simp [endSpinReversal, endSpinReversalCoordinate_invol]

def endSpinReversalVertexMap (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) :
    Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) →
      Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ (endSpinReversal σ)) :=
  Quot.lift (fun c => Quot.mk _ (endSpinReversalCoordinate c))
    (fun _ _ h => Quot.sound (sameSpinComponent_endSpinReversal n Θ₁ Θ₂ σ h))

theorem endSpinReversalVertexMap_injective (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) :
    Function.Injective (endSpinReversalVertexMap n Θ₁ Θ₂ σ) := by
  intro C D h
  revert h
  refine Quot.inductionOn C ?_
  intro c
  refine Quot.inductionOn D ?_
  intro d h
  apply Quot.sound
  simp [endSpinReversalVertexMap] at h
  letI : Setoid (ℤ × ℤ × ℤ) := {
    r := TiltedIsing.SameSpinComponent n Θ₁ Θ₂ (endSpinReversal σ)
    iseqv := {
      refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a b hab
        exact TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ (endSpinReversal σ) hab
      trans := by
        intro a b c hab hbc
        exact Relation.ReflTransGen.trans hab hbc
    }
  }
  change Quotient.mk _ (endSpinReversalCoordinate c) =
    Quotient.mk _ (endSpinReversalCoordinate d) at h
  have hrev := Quotient.exact h
  have hback := sameSpinComponent_endSpinReversal n Θ₁ Θ₂ (endSpinReversal σ) hrev
  simpa only [endSpinReversal_double, endSpinReversalCoordinate_invol] using hback

noncomputable def endSpinReversal_phaseGraph_hom (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) :
    TiltedIsing.phaseGraph n Θ₁ Θ₂ σ →g
      TiltedIsing.phaseGraph n Θ₁ Θ₂ (endSpinReversal σ) := by
  let f := endSpinReversalVertexMap n Θ₁ Θ₂ σ
  refine ⟨f, ?_⟩
  intro C D hAdj
  have hne : f C ≠ f D := by
    intro heq
    apply hAdj.1
    exact endSpinReversalVertexMap_injective n Θ₁ Θ₂ σ heq
  apply (SimpleGraph.fromRel_adj _ _ _).2
  refine ⟨hne, ?_⟩
  rcases hAdj.2 with hforward | hbackward
  · obtain ⟨c, i, hbond, hC, hD⟩ := hforward
    let c' := endSpinReversalCoordinate (c + TiltedIsing.unitVec i)
    have hrevBond : endSpinReversal σ c' ≠
        endSpinReversal σ (c' + TiltedIsing.unitVec i) := by
      rw [show c' + TiltedIsing.unitVec i = endSpinReversalCoordinate c from
        by simp [c', endSpinReversal_unit]]
      simpa [c', endSpinReversal, endSpinReversalCoordinate_invol] using hbond.symm
    have hfC : f C = Quot.mk _ (endSpinReversalCoordinate c) := by
      rw [← hC]
      rfl
    have hfD : f D = Quot.mk _ (endSpinReversalCoordinate (c + TiltedIsing.unitVec i)) := by
      rw [← hD]
      rfl
    right
    refine ⟨c', i, hrevBond, ?_, ?_⟩
    · simpa [c'] using hfD.symm
    · simpa [c', endSpinReversal_unit] using hfC.symm
  · obtain ⟨c, i, hbond, hC, hD⟩ := hbackward
    let c' := endSpinReversalCoordinate (c + TiltedIsing.unitVec i)
    have hrevBond : endSpinReversal σ c' ≠
        endSpinReversal σ (c' + TiltedIsing.unitVec i) := by
      rw [show c' + TiltedIsing.unitVec i = endSpinReversalCoordinate c from
        by simp [c', endSpinReversal_unit]]
      simpa [c', endSpinReversal, endSpinReversalCoordinate_invol] using hbond.symm
    have hfC : f C = Quot.mk _ (endSpinReversalCoordinate (c + TiltedIsing.unitVec i)) := by
      rw [← hD]
      rfl
    have hfD : f D = Quot.mk _ (endSpinReversalCoordinate c) := by
      rw [← hC]
      rfl
    left
    refine ⟨c', i, hrevBond, ?_, ?_⟩
    · simpa [c'] using hfC.symm
    · simpa [c', endSpinReversal_unit] using hfD.symm

/-- The middle phase-tree edge is a bridge, and its lower-end-oriented cochain is the
surface erasure (§6.6.1 [`sec:ising-bubbles`]). The stronger source-facing statement
below also records separation of the two end vertices and the upper-end value. -/
private theorem tree_cut_cochain_core (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).IsBridge
        s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) ∧
      (∀ c : ℤ × ℤ × ℤ,
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
            (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
            TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c ∧
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
            (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
              TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c) ∧
      (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ b'.1 ≠
            TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
              (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b') ∧
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true := by
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let htree :=
    (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hodd :=
    (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.2.2.2.2.1 p hp
  have hlen : 0 < p.length := hodd.pos
  have hidx : (p.length - 1) / 2 + 1 = (p.length + 1) / 2 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hadj := p.adj_getVert_succ (i := (p.length - 1) / 2) (by omega)
  rw [hidx] at hadj
  have hmid : TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ =
      (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2)) := rfl
  have hbridge : G.IsBridge
      s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := by
    rw [hmid]
    exact TiltedIsing.Impl.phaseTree_isBridge n Θ₁ Θ₂ M σ.1 σ.2 hadj
  obtain ⟨hperiod, hdisagreement, hlower⟩ :=
    (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1
  exact ⟨hbridge, hperiod, hdisagreement, hlower⟩

theorem erasureMiddleEdge_has_disagreement_bond (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    ∃ b : (ℤ × ℤ × ℤ) × Fin 3,
      σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2) ∧
      ((Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ ∨
        (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2), Quot.mk _ b.1) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ) := by
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let htree :=
    (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hodd :=
    (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.2.2.2.2.1 p hp
  have hlen : 0 < p.length := hodd.pos
  have hidx : (p.length - 1) / 2 + 1 = (p.length + 1) / 2 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hadj := p.adj_getVert_succ (i := (p.length - 1) / 2) (by omega)
  rw [hidx] at hadj
  have hmid : TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ =
      (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2)) := rfl
  obtain ⟨_, hr⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
  obtain ⟨c, i, hci, horient⟩ :
      ∃ c i, σ.1 c ≠ σ.1 (c + TiltedIsing.unitVec i) ∧
        ((Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) =
            TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ ∨
          (Quot.mk _ (c + TiltedIsing.unitVec i), Quot.mk _ c) =
            TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ) := by
    rcases hr with ⟨c, i, hci, h₁, h₂⟩ | ⟨c, i, hci, h₁, h₂⟩
    · exact ⟨c, i, hci, Or.inl (Prod.ext h₁ h₂)⟩
    · exact ⟨c, i, hci, Or.inr (Prod.ext h₂ h₁)⟩
  exact ⟨(c, i), hci, horient⟩

private theorem walk_labels_eq_of_avoiding_edge {V : Type*} {G : SimpleGraph V}
    {f : V → Bool} {e : Sym2 V} {u v : V} (p : G.Walk u v)
    (hstep : ∀ {a b}, G.Adj a b → (f a ≠ f b ↔ s(a, b) = e))
    (havoid : e ∉ p.edges) : f u = f v := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
      have hhead : s(a, b) ≠ e := by
        intro he
        exact havoid (by simp [SimpleGraph.Walk.edges_cons, he])
      have htail : e ∉ q.edges := by
        intro he
        exact havoid (by simp [SimpleGraph.Walk.edges_cons, he])
      have hEq : f a = f b := by
        by_contra hne
        exact hhead ((hstep hab).mp hne)
      exact hEq.trans (ih htail)

private theorem walk_labels_ne_of_path_through_edge {V : Type*} {G : SimpleGraph V}
    {f : V → Bool} {e : Sym2 V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (he : e ∈ p.edges)
    (hstep : ∀ {a b}, G.Adj a b → (f a ≠ f b ↔ s(a, b) = e)) : f u ≠ f v := by
  induction p with
  | nil => simp at he
  | @cons a b c hab q ih =>
      have hnodup := hp.edges_nodup
      rcases List.nodup_cons.mp hnodup with ⟨hhead, htail⟩
      have hheadNotTail : s(a, b) ∉ q.edges := by
        change s(a, b) ∉ q.edges at hhead
        exact hhead
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have htailEq : f b = f c := walk_labels_eq_of_avoiding_edge q hstep (by
          intro hmem
          exact hheadNotTail (he ▸ hmem))
        have hheadNe : f a ≠ f b := (hstep hab).2 he.symm
        intro hEq
        exact hheadNe (hEq.trans htailEq.symm)
      · have hheadNotEdge : s(a, b) ≠ e := by
          intro heq
          exact hheadNotTail (heq ▸ he)
        have hheadEq : f a = f b := by
          by_contra hne
          exact hheadNotEdge ((hstep hab).mp hne)
        have hqPath : q.IsPath := by simpa using hp.tail
        have htailNe := ih hqPath he
        intro hEq
        exact htailNe (hheadEq.symm.trans hEq)

private theorem sameSpinComponent_of_quot_eq (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) {c d : ℤ × ℤ × ℤ}
    (h : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c = Quot.mk _ d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d := by
  letI : Setoid (ℤ × ℤ × ℤ) := {
    r := TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
    iseqv := {
      refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a b h
        exact TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ h
      trans := by
        intro a b c h₁ h₂
        exact Relation.ReflTransGen.trans h₁ h₂
    }
  }
  change Quotient.mk _ c = Quotient.mk _ d at h
  exact Quotient.exact h

/-- For disagreement plaquettes on a tilted cylinder, belonging to the same plaquette component
is equivalent to having the same incident phase-graph edge. This is the edge/component
bijection used in the definition of `endSeparatingCount` (§6.6.1 [`sec:ising-bubbles`]). -/
theorem plaquette_component_iff_phase_edge_eq
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2)) :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' ↔
      s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
        Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
        s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b'.1,
          Quot.mk _ (b'.1 + TiltedIsing.unitVec b'.2)) := by
  constructor
  · intro hcomp
    have hinc := TiltedIsing.Impl.phaseTree_incidence
      n Θ₁ Θ₂ M σ hσ b b' hb hb' hcomp
    by_cases hspin : σ b.1 = σ b'.1
    · obtain ⟨hstart, hend⟩ := hinc.1 hspin
      simp only [Sym2.eq_iff]
      left
      exact ⟨Quot.sound hstart, Quot.sound hend⟩
    · obtain ⟨hstart, hend⟩ := hinc.2 hspin
      simp only [Sym2.eq_iff]
      right
      exact ⟨Quot.sound hstart, Quot.sound hend⟩
  · intro hedge
    rcases Sym2.eq_iff.mp hedge with ⟨hstart, hend⟩ | ⟨hstart, hend⟩
    · exact TiltedIsing.Impl.phaseTree_noMulti n Θ₁ Θ₂ M σ hσ b b' hb hb'
        (Or.inl ⟨sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ hstart,
          sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ hend⟩)
    · exact TiltedIsing.Impl.phaseTree_noMulti n Θ₁ Θ₂ M σ hσ b b' hb hb'
        (Or.inr ⟨sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ hstart,
          sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ hend⟩)

theorem isErasureBond_iff_selectedComponent
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2))
    (hbMid : ((Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
        TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ ∨
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2), Quot.mk _ b.1) =
        TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ))
    (b' : (ℤ × ℤ × ℤ) × Fin 3) :
    TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' ↔
      TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b b' := by
  constructor
  · rintro ⟨b₀, hb₀, hb₀Mid, hb₀Comp⟩
    have hBEdge : s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
        s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := by
      rcases hbMid with h | h
      · simpa using congrArg (fun p => s(p.1, p.2)) h
      ·
        calc
          s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
              s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2,
                (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1) := by
            simpa using congrArg (fun p => s(p.2, p.1)) h
          _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
              (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := Sym2.eq_swap
    have h₀Edge : s(Quot.mk _ b₀.1,
        Quot.mk _ (b₀.1 + TiltedIsing.unitVec b₀.2)) =
        s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := by
      rcases hb₀Mid with h | h
      · simpa using congrArg (fun p => s(p.1, p.2)) h
      ·
        calc
          s(Quot.mk _ b₀.1, Quot.mk _ (b₀.1 + TiltedIsing.unitVec b₀.2)) =
              s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2,
                (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1) := by
            simpa using congrArg (fun p => s(p.2, p.1)) h
          _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
              (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := Sym2.eq_swap
    have hpair := hBEdge.trans h₀Edge.symm
    exact ((plaquette_component_iff_phase_edge_eq n Θ₁ Θ₂ M σ.1 σ.2 b b₀ hb hb₀).mpr
      hpair).trans hb₀Comp
  · intro hcomp
    exact ⟨b, hb, hbMid, hcomp⟩

private theorem phaseGraph_componentLabel_step
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hbMid : ((Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
        TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨σ, hσ⟩ ∨
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2), Quot.mk _ b.1) =
        TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨σ, hσ⟩))
    (τ : ℤ × ℤ × ℤ → Bool)
    (hmarked : ∀ b', τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
      TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b')
    (hspin : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d) :
    let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ
    let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
      Quot.lift τ (fun _ _ h => hspin _ _ h)
    ∀ {C D}, G.Adj C D →
      (f C ≠ f D ↔ s(C, D) =
        s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨σ, hσ⟩).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨σ, hσ⟩).2)) := by
  dsimp
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
    Quot.lift τ (fun _ _ h => hspin _ _ h)
  let mid := TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨σ, hσ⟩
  have hBEdge : s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
      Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
      s(mid.1, mid.2) := by
    rcases hbMid with h | h
    · simpa using congrArg (fun p => s(p.1, p.2)) h
    ·
      calc
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
            s(mid.2, mid.1) := by simpa using congrArg (fun p => s(p.2, p.1)) h
        _ = s(mid.1, mid.2) := Sym2.eq_swap
  intro C D hAdj
  have hrel : C ≠ D ∧
      ((∃ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) ∧
          Quot.mk _ c = C ∧ Quot.mk _ (c + TiltedIsing.unitVec i) = D) ∨
        (∃ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) ∧
          Quot.mk _ c = D ∧ Quot.mk _ (c + TiltedIsing.unitVec i) = C)) := by
    simpa [G, TiltedIsing.phaseGraph] using hAdj
  rcases hrel.2 with hforward | hbackward
  · obtain ⟨c, i, hbond, hC, hD⟩ := hforward
    let b' : (ℤ × ℤ × ℤ) × Fin 3 := (c, i)
    have hCD : s(C, D) = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := by
      rw [← hC, ← hD]
    have hlabels : f C ≠ f D ↔
        τ c ≠ τ (c + TiltedIsing.unitVec i) := by
      rw [← hC, ← hD]
    have hcomponent : τ c ≠ τ (c + TiltedIsing.unitVec i) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
      exact hmarked b'
    have hedge : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' ↔
        s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
          Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
          s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
            Quot.mk _ (c + TiltedIsing.unitVec i)) :=
      plaquette_component_iff_phase_edge_eq n Θ₁ Θ₂ M σ hσ b b' hb hbond
    have hmidEdge : s(C, D) = s(mid.1, mid.2) ↔
        s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
          Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
          s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
            Quot.mk _ (c + TiltedIsing.unitVec i)) := by
      constructor
      · intro h
        calc
          s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
              Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) = s(mid.1, mid.2) := hBEdge
          _ = s(C, D) := h.symm
          _ = s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
              Quot.mk _ (c + TiltedIsing.unitVec i)) := hCD
      · intro h
        calc
          s(C, D) = s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
              Quot.mk _ (c + TiltedIsing.unitVec i)) := hCD
          _ = s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
              Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) := h.symm
          _ = s(mid.1, mid.2) := hBEdge
    exact hlabels.trans (hcomponent.trans (hedge.trans hmidEdge.symm))
  · obtain ⟨c, i, hbond, hC, hD⟩ := hbackward
    let b' : (ℤ × ℤ × ℤ) × Fin 3 := (c, i)
    have hCD : s(C, D) = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := by
      rw [← hD, ← hC]
      exact Sym2.eq_swap
    have hlabels : f C ≠ f D ↔
        τ c ≠ τ (c + TiltedIsing.unitVec i) := by
      rw [← hD, ← hC]
      exact ne_comm
    have hcomponent : τ c ≠ τ (c + TiltedIsing.unitVec i) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := hmarked b'
    have hedge : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' ↔
        s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
          Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
          s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
            Quot.mk _ (c + TiltedIsing.unitVec i)) :=
      plaquette_component_iff_phase_edge_eq n Θ₁ Θ₂ M σ hσ b b' hb hbond
    have hmidEdge : s(C, D) = s(mid.1, mid.2) ↔
        s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
          Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
          s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
            Quot.mk _ (c + TiltedIsing.unitVec i)) := by
      constructor
      · intro h
        calc
          s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
              Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) = s(mid.1, mid.2) := hBEdge
          _ = s(C, D) := h.symm
          _ = s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
              Quot.mk _ (c + TiltedIsing.unitVec i)) := hCD
      · intro h
        calc
          s(C, D) = s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c,
              Quot.mk _ (c + TiltedIsing.unitVec i)) := hCD
          _ = s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
              Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) := h.symm
          _ = s(mid.1, mid.2) := hBEdge
    exact hlabels.trans (hcomponent.trans (hedge.trans hmidEdge.symm))

/-- The middle phase-tree edge separates the occupied lower end from the vacant upper end, and
the associated cochain is `true` at the lower end and `false` at the upper end
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem tree_cut_cochain (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
    let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
      Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
    let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
      Quot.mk _ (0, 0, (M : ℤ) + 1)
    G.IsBridge s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) ∧
    ¬ (G.deleteEdges {s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2)}).Reachable lo hi ∧
    TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true ∧
    TiltedIsing.isingErasure n Θ₁ Θ₂ M σ (0, 0, (M : ℤ) + 1) = false ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = false) ∧
    (∀ c : ℤ × ℤ × ℤ,
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
          TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c ∧
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
            TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c) ∧
    (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ b'.1 ≠
          TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
            (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b') := by
  classical
  dsimp
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  have hcore := tree_cut_cochain_core n Θ₁ Θ₂ M σ
  obtain ⟨hbridge, hperiod, hdisagreement, hlower⟩ := hcore
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hodd :=
    (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.2.2.2.2.1 p hp
  have hlen : 0 < p.length := hodd.pos
  have hidx : (p.length - 1) / 2 + 1 = (p.length + 1) / 2 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hmid : TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ =
      (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2)) := rfl
  let middleEdge := s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
    (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2)
  have hmemPath : s(p.getVert ((p.length - 1) / 2),
      p.getVert ((p.length - 1) / 2 + 1)) ∈ p.edges := by
    apply (SimpleGraph.Walk.mk_mem_edges_iff_exists p).2
    exact ⟨(p.length - 1) / 2, by omega, rfl⟩
  have hmem : middleEdge ∈ p.edges := by
    have heq : middleEdge = s(p.getVert ((p.length - 1) / 2),
        p.getVert ((p.length - 1) / 2 + 1)) := by
      simp [middleEdge, hmid, hidx]
    rw [heq]
    exact hmemPath
  have hsep : ¬ (G.deleteEdges {middleEdge}).Reachable lo hi := by
    intro hreach
    obtain ⟨q, havoid⟩ :=
      (SimpleGraph.reachable_deleteEdges_iff_exists_walk).mp hreach
    have hqp : (q.toPath : G.Walk lo hi) = p :=
      (htree.existsUnique_path lo hi).unique q.toPath.property hp
    have hmemQ : middleEdge ∈ (q.toPath : G.Walk lo hi).edges := by
      rw [hqp]
      exact hmem
    exact havoid (q.edges_toPath_subset_edges hmemQ)
  obtain ⟨b, hb, horient⟩ := erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M σ
  obtain ⟨τ, hτ, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_spin_and_incidence
      n Θ₁ Θ₂ M σ.1 σ.2 b hb
  have hmarkedErasure : ∀ b', τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
      TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' := by
    intro b'
    exact (hτ.2.1 b').trans
      (isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M σ b hb horient b').symm
  have hτSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).2 τ
    ⟨hτ.1, hmarkedErasure, hτ.2.2.1⟩
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) → Bool :=
    Quot.lift τ (fun _ _ h => hτ.2.2.2.1 _ _ h)
  have hstep : ∀ {C D}, G.Adj C D →
      (f C ≠ f D ↔ s(C, D) = middleEdge) := by
    exact phaseGraph_componentLabel_step n Θ₁ Θ₂ M σ.1 σ.2 b hb horient τ
      hτ.2.1 hτ.2.2.2.1
  have hlabelsNe := walk_labels_ne_of_path_through_edge p hp hmem hstep
  have hlo : f lo = true := by
    simp [f, lo, hτ.2.2.1]
  have hhi : f hi = false := by
    cases hv : f hi with
    | false => rfl
    | true => exact False.elim (hlabelsNe (hlo.trans hv.symm))
  have hupper : TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
      (0, 0, (M : ℤ) + 1) = false := by
    rw [← hτSpec]
    simpa [f, hi] using hhi
  have hbottomConst : ∀ c d,
      TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ c = τ d := by
    intro c d hc hd
    exact hτ.2.2.2.1 c d
      ((TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ.1 σ.2 c hc).trans
        (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ.1
          (TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ.1 σ.2 d hd)))
  have htopConst : ∀ c d,
      TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d := by
    intro c d hc hd
    exact hτ.2.2.2.1 c d
      ((TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ.1 σ.2 c hc).trans
        (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ.1
          (TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ.1 σ.2 d hd)))
  have hlowerSlab : ∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = true := by
    intro c hc
    rw [← hτSpec]
    exact (hbottomConst _ c
      (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M) hc).symm.trans hτ.2.2.1
  have hupperSlab : ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = false := by
    intro c hc
    rw [← hτSpec]
    exact (htopConst _ c
      (TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M) hc).symm.trans (by
        rw [hτSpec]
        exact hupper)
  exact ⟨hbridge, hsep, hlower, hupper, hlowerSlab, hupperSlab,
    hperiod, hdisagreement⟩

private theorem period_add (n Θ₁ Θ₂ : ℕ+) {γ δ : ℤ × ℤ × ℤ}
    (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ)
    (hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (γ + δ) := by
  rcases hγ with ⟨a, b, rfl⟩
  rcases hδ with ⟨c, d, rfl⟩
  refine ⟨a + c, b + d, ?_⟩
  ext <;> simp <;> ring

private theorem period_sub (n Θ₁ Θ₂ : ℕ+) {γ δ : ℤ × ℤ × ℤ}
    (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ)
    (hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (γ - δ) := by
  rcases hγ with ⟨a, b, rfl⟩
  rcases hδ with ⟨c, d, rfl⟩
  refine ⟨a - c, b - d, ?_⟩
  ext <;> simp <;> ring

private theorem starAdj_translate (a b γ : ℤ × ℤ × ℤ)
    (h : TiltedIsing.StarAdj a b) : TiltedIsing.StarAdj (a + γ) (b + γ) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    apply hne
    exact add_right_cancel he
  · simpa [TiltedIsing.StarAdj, add_sub_add_right_eq_sub] using hdist

private theorem starAdj_unitVec (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    TiltedIsing.StarAdj c (c + TiltedIsing.unitVec i) := by
  fin_cases i <;> norm_num [TiltedIsing.StarAdj, TiltedIsing.unitVec]

private theorem starAdj_symm {a b : ℤ × ℤ × ℤ}
    (h : TiltedIsing.StarAdj a b) : TiltedIsing.StarAdj b a := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨hne.symm, ?_⟩
  change (b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2 +
    (b.2.2 - a.2.2) ^ 2 ≤ 2
  have h₁ : (b.1 - a.1) ^ 2 = (a.1 - b.1) ^ 2 := by
    rw [show b.1 - a.1 = -(a.1 - b.1) by abel, neg_sq]
  have h₂ : (b.2.1 - a.2.1) ^ 2 = (a.2.1 - b.2.1) ^ 2 := by
    rw [show b.2.1 - a.2.1 = -(a.2.1 - b.2.1) by abel, neg_sq]
  have h₃ : (b.2.2 - a.2.2) ^ 2 = (a.2.2 - b.2.2) ^ 2 := by
    rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by abel, neg_sq]
  rw [h₁, h₂, h₃]
  exact hdist

private theorem sameSpinComponent_map (n Θ₁ Θ₂ : ℕ+)
    (σ τ : ℤ × ℤ × ℤ → Bool)
    (hconstant : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d)
    {c d : ℤ × ℤ × ℤ}
    (h : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ c d := by
  induction h with
  | refl => exact .refl
  | @tail a b hprev hstep ih =>
      have hτ := hconstant a b (.single hstep)
      exact Relation.ReflTransGen.tail ih ⟨hτ, hstep.2⟩

private theorem cochain_periodic_all (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2))
    (τ : ℤ × ℤ × ℤ → Bool)
    (hτperiod : ∀ c : ℤ × ℤ × ℤ,
      τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
      τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c)
    (hτmarked : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b b')
    (horient : ((Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
        TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ ∨
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2), Quot.mk _ b.1) =
        TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ))
    (hτerasure : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b')
    (hτspin : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1 c d → τ c = τ d)
    (hlower : τ
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true)
    (γ : ℤ × ℤ × ℤ) (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ) :
    ∀ c, τ (c + γ) = τ c := by
  let u : ℤ × ℤ × ℤ → Bool := fun c => τ (c + γ)
  have huperiod : ∀ c : ℤ × ℤ × ℤ,
      u (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = u c ∧
      u (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = u c := by
    intro c
    constructor
    · have hcoord :
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) + γ =
          ((c + γ).1 + ((n : ℕ) : ℤ), (c + γ).2.1,
            (c + γ).2.2 - ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> simp [sub_eq_add_neg] <;> ring
      change τ ((c.1 + ((n : ℕ) : ℤ), c.2.1,
        c.2.2 - ((Θ₁ : ℕ) : ℤ)) + γ) = τ (c + γ)
      rw [hcoord]
      exact (hτperiod (c + γ)).1
    · have hcoord :
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) + γ =
          ((c + γ).1, (c + γ).2.1 + ((n : ℕ) : ℤ),
            (c + γ).2.2 - ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> simp [sub_eq_add_neg] <;> ring
      change τ ((c.1, c.2.1 + ((n : ℕ) : ℤ),
        c.2.2 - ((Θ₂ : ℕ) : ℤ)) + γ) = τ (c + γ)
      rw [hcoord]
      exact (hτperiod (c + γ)).2
  have humarked : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      u b'.1 ≠ u (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' := by
    intro b'
    have hcoord : b'.1 + TiltedIsing.unitVec b'.2 + γ =
        (b'.1 + γ) + TiltedIsing.unitVec b'.2 := by abel
    change τ (b'.1 + γ) ≠ τ (b'.1 + TiltedIsing.unitVec b'.2 + γ) ↔ _
    rw [hcoord]
    have hτshift := hτerasure (b'.1 + γ, b'.2)
    have hmarkedShift : τ (b'.1 + γ) ≠
        τ ((b'.1 + γ) + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b (b'.1 + γ, b'.2) := by
      exact hτmarked (b'.1 + γ, b'.2)
    have hbondShift : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ
        (b'.1 + γ, b'.2) ↔ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b
          (b'.1 + γ, b'.2) :=
      isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M σ b hb horient
        (b'.1 + γ, b'.2)
    have hbond : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b b' :=
      isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M σ b hb horient b'
    exact hτshift.trans (hbondShift.trans
      ((TiltedIsing.Impl.component_period_iff n Θ₁ Θ₂ M σ.1 σ.2 b hb b' γ hγ).symm.trans
        hbond.symm))
  let lo : ℤ × ℤ × ℤ :=
    (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  have hlowerShift : u lo = true := by
    dsimp [u, lo]
    have hp : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((lo + γ) - lo) := by
      simpa only [add_sub_cancel_left] using hγ
    have hcomp := TiltedIsing.Impl.sameSpinComponent_period n Θ₁ Θ₂ M σ.1 σ.2
      (c := lo) (d := lo + γ) hp
    exact (hτspin lo (lo + γ) hcomp).symm.trans hlower
  have hτSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).2 τ
    ⟨hτperiod, hτerasure, hlower⟩
  have huSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).2 u
    ⟨huperiod, humarked, hlowerShift⟩
  have hEq : u = τ := huSpec.trans hτSpec.symm
  intro c
  simpa [u] using congrFun hEq c

private theorem phaseGraph_adj_filledComponent
    (n Θ₁ Θ₂ : ℕ+) (σ τ : ℤ × ℤ × ℤ → Bool)
    (hconstant : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d)
    (f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool)
    (middleEdge : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)))
    (hstep : ∀ {C D}, (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Adj C D →
      (f C ≠ f D ↔ s(C, D) = middleEdge))
    (hf : ∀ c, f (Quot.mk _ c) = τ c)
    (c : ℤ × ℤ × ℤ)
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (hAdj : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Adj C D)
    (hc : Quot.mk _ c = C)
    (havoid : s(C, D) ≠ middleEdge) :
    ∃ d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ c d ∧ Quot.mk _ d = D := by
  have hlabels : f C = f D := by
    by_contra hne
    exact havoid ((hstep hAdj).mp hne)
  rcases hAdj.2 with ⟨a, i, hab, haC, hbD⟩ | ⟨a, i, hab, haD, hbC⟩
  · have hca : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c a :=
      sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ (hc.trans haC.symm)
    have htauStart := sameSpinComponent_map n Θ₁ Θ₂ σ τ hconstant hca
    have hfC : f C = τ a := haC ▸ hf a
    have hfD : f D = τ (a + TiltedIsing.unitVec i) := hbD ▸ hf (a + TiltedIsing.unitVec i)
    have hτbond : τ a = τ (a + TiltedIsing.unitVec i) := hfC.symm.trans (hlabels.trans hfD)
    have hstepTau : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ a
        (a + TiltedIsing.unitVec i) :=
      .single ⟨hτbond, Or.inl (starAdj_unitVec a i)⟩
    refine ⟨a + TiltedIsing.unitVec i, ?_, hbD⟩
    exact htauStart.trans hstepTau
  · have hca : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c
        (a + TiltedIsing.unitVec i) :=
      sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ (hc.trans hbC.symm)
    have hfC : f C = τ (a + TiltedIsing.unitVec i) := hbC ▸ hf (a + TiltedIsing.unitVec i)
    have hfD : f D = τ a := haD ▸ hf a
    have hτbond : τ (a + TiltedIsing.unitVec i) = τ a := hfC.symm.trans (hlabels.trans hfD)
    have htauStart := sameSpinComponent_map n Θ₁ Θ₂ σ τ hconstant hca
    have hstepTau : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ
        (a + TiltedIsing.unitVec i) a :=
      .single ⟨hτbond, Or.inl (starAdj_symm (starAdj_unitVec a i))⟩
    refine ⟨a, ?_, haD⟩
    exact htauStart.trans hstepTau

private theorem phaseGraph_walk_filledComponent
    (n Θ₁ Θ₂ : ℕ+) (σ τ : ℤ × ℤ × ℤ → Bool)
    (hconstant : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d)
    (f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool)
    (middleEdge : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)))
    (hstep : ∀ {C D}, (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Adj C D →
      (f C ≠ f D ↔ s(C, D) = middleEdge))
    (hf : ∀ c, f (Quot.mk _ c) = τ c)
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk C D)
    (havoid : middleEdge ∉ p.edges) :
    ∀ c d, Quot.mk _ c = C → Quot.mk _ d = D →
      TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ c d := by
  induction p with
  | nil =>
      intro c d hc hd
      exact sameSpinComponent_map n Θ₁ Θ₂ σ τ hconstant
        (sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ (hc.trans hd.symm))
  | @cons C E D hAdj p ih =>
      intro c d hc hd
      have hhead : s(C, E) ≠ middleEdge := by
        intro he
        exact havoid (by simp [SimpleGraph.Walk.edges_cons, he])
      have htail : middleEdge ∉ p.edges := by
        intro he
        exact havoid (by simp [SimpleGraph.Walk.edges_cons, he])
      obtain ⟨e, hce, heE⟩ := phaseGraph_adj_filledComponent n Θ₁ Θ₂ σ τ
        hconstant f middleEdge hstep hf c hAdj hc hhead
      exact hce.trans (ih htail e d heE hd)

private theorem sameSpinComponent_to_starPath (n Θ₁ Θ₂ : ℕ+)
    (τ : ℤ × ℤ × ℤ → Bool)
    (hperiod : ∀ γ, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ →
      ∀ c, τ (c + γ) = τ c)
    {c d : ℤ × ℤ × ℤ}
    (h : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ c d) :
    ∃ d', Relation.ReflTransGen (fun a b =>
      TiltedIsing.StarAdj a b ∧ τ b = τ c) c d' ∧
      τ d' = τ c ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (d' - d) := by
  induction h with
  | refl =>
      refine ⟨c, Relation.ReflTransGen.refl, rfl, ?_⟩
      refine ⟨0, 0, ?_⟩
      ext <;> simp
  | @tail a b hprev hstep ih =>
      rcases ih with ⟨d', hpath, hvalue, hshift⟩
      rcases hstep.2 with hadj | hperiodStep
      · let γ := d' - a
        have hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ := by
          simpa [γ] using hshift
        have hda : d' = a + γ := by
          dsimp [γ]
          abel
        have hlast : TiltedIsing.StarAdj d' (b + γ) := by
          rw [hda]
          exact starAdj_translate a b γ hadj
        have hτd : τ d' = τ a := by
          rw [hda]
          exact hperiod γ hγ a
        have hvalue' : τ (b + γ) = τ c := by
          calc
            τ (b + γ) = τ b := hperiod γ hγ b
            _ = τ a := hstep.1.symm
            _ = τ d' := hτd.symm
            _ = τ c := hvalue
        refine ⟨b + γ, hpath.tail ⟨hlast, hvalue'⟩, hvalue', ?_⟩
        simpa [γ] using hγ
      · have hshift' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (d' - b) := by
          have heq : d' - b = (d' - a) - (b - a) := by abel
          rw [heq]
          exact period_sub n Θ₁ Θ₂ hshift hperiodStep
        exact ⟨d', hpath, hvalue, hshift'⟩

private theorem inTopSlab_add_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (c γ : ℤ × ℤ × ℤ) (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ)
    (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ M c) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (c + γ) := by
  obtain ⟨a, b, rfl⟩ := hγ
  unfold TiltedIsing.InTopSlab at hc ⊢
  have he : (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * (((c + (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
        -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))).1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * (((c + (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
        -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))).2.1 : ℝ) + 1 / 2)) /
        ((n : ℕ) : ℝ)) =
      (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) -
        (a : ℝ) * ((Θ₁ : ℕ) : ℝ) - (b : ℝ) * ((Θ₂ : ℕ) : ℝ) := by
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    field_simp
    ring
  have hz : (((c + (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
      -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ))).2.2 : ℝ) + 1 / 2) =
      (c.2.2 : ℝ) + 1 / 2 - (a : ℝ) * ((Θ₁ : ℕ) : ℝ) -
        (b : ℝ) * ((Θ₂ : ℕ) : ℝ) := by
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  linarith only [hc, he, hz]

private noncomputable def tiltSlope (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) : ℝ :=
  ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

theorem endSpinReversal_inTop_of_bottom (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {c : ℤ × ℤ × ℤ} (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) := by
  have hz : ((TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c).2.2 : ℝ) + 1 / 2 =
      -((c.2.2 : ℝ) + 1 / 2) := by
    simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate]
    push_cast
    ring
  have hs : tiltSlope n Θ₁ Θ₂ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) =
      -tiltSlope n Θ₁ Θ₂ c := by
    simp [tiltSlope, TiltedIsing.Impl.Erasure.endSpinReversalCoordinate]
    push_cast
    ring
  change (M : ℝ) - tiltSlope n Θ₁ Θ₂
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) <
    ((TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c).2.2 : ℝ) + 1 / 2
  rw [hz, hs]
  change (c.2.2 : ℝ) + 1 / 2 <
    -(M : ℝ) - tiltSlope n Θ₁ Θ₂ c at hc
  linarith

theorem endSpinReversal_inBottom_of_top (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {c : ℤ × ℤ × ℤ} (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ M c) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) := by
  have hz : ((TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c).2.2 : ℝ) + 1 / 2 =
      -((c.2.2 : ℝ) + 1 / 2) := by
    simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate]
    push_cast
    ring
  have hs : tiltSlope n Θ₁ Θ₂ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) =
      -tiltSlope n Θ₁ Θ₂ c := by
    simp [tiltSlope, TiltedIsing.Impl.Erasure.endSpinReversalCoordinate]
    push_cast
    ring
  change ((TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c).2.2 : ℝ) + 1 / 2 <
    -(M : ℝ) - tiltSlope n Θ₁ Θ₂
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c)
  rw [hz, hs]
  change (M : ℝ) - tiltSlope n Θ₁ Θ₂ c < (c.2.2 : ℝ) + 1 / 2 at hc
  linarith

theorem endSpinReversal_periodic (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.Impl.Erasure.endSpinReversal σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  constructor
  · intro c
    constructor
    · have hcoord : TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
          (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) := by
        ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate, sub_eq_add_neg] <;> ring
      have hback : σ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
          (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))) =
          σ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) := by
        let x := TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
          (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
        have h : σ (x + (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))) = σ x := by
          have hcoord : x + (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) =
              (x.1 + ((n : ℕ) : ℤ), x.2.1, x.2.2 - ((Θ₁ : ℕ) : ℤ)) := by
            ext <;> simp [sub_eq_add_neg] <;> ring
          rw [hcoord]
          exact (hσ.1 x).1
        have heq : x + (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) =
            TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c := by
          dsimp [x]
          abel
        rw [heq] at h
        exact h.symm
      simp only [TiltedIsing.Impl.Erasure.endSpinReversal, hcoord, hback]
    · have hcoord : TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
          (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
        ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate, sub_eq_add_neg] <;> ring
      have hback : σ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
          (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))) =
          σ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) := by
        let x := TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
          (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
        have h : σ (x + (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))) = σ x := by
          have hcoord : x + (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) =
              (x.1, x.2.1 + ((n : ℕ) : ℤ), x.2.2 - ((Θ₂ : ℕ) : ℤ)) := by
            ext <;> simp [sub_eq_add_neg] <;> ring
          rw [hcoord]
          exact (hσ.1 x).2
        have heq : x + (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) =
            TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c := by
          dsimp [x]
          abel
        rw [heq] at h
        exact h.symm
      simp only [TiltedIsing.Impl.Erasure.endSpinReversal, hcoord, hback]
  · constructor
    · intro c hc
      have htop := endSpinReversal_inTop_of_bottom n Θ₁ Θ₂ M hc
      simpa [TiltedIsing.Impl.Erasure.endSpinReversal] using hσ.2.2 _ htop
    · intro c hc
      have hbottom := endSpinReversal_inBottom_of_top n Θ₁ Θ₂ M hc
      simpa [TiltedIsing.Impl.Erasure.endSpinReversal] using hσ.2.1 _ hbottom

/-- The tree cut fills each of its two sides into a connected phase. Its unique disagreement
component is the selected middle component (§6.6.1 [`sec:ising-bubbles`]). -/
theorem bubble_free_cut (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ) ∧
    (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ b'.1 ≠
          TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
            (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b') ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = false) := by
  classical
  obtain ⟨b, hb, horient⟩ := erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M σ
  obtain ⟨τ, hτ, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_spin_and_incidence
      n Θ₁ Θ₂ M σ.1 σ.2 b hb
  have hmarkedErasure : ∀ b', τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
      TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' := by
    intro b'
    exact (hτ.2.1 b').trans
      (isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M σ b hb horient b').symm
  have hτSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).2 τ
    ⟨hτ.1, hmarkedErasure, hτ.2.2.1⟩
  have hτperiodAll := cochain_periodic_all n Θ₁ Θ₂ M σ b hb τ hτ.1
    hτ.2.1 horient hmarkedErasure hτ.2.2.2.1 hτ.2.2.1
  have htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) → Bool :=
    Quot.lift τ (fun _ _ h => hτ.2.2.2.1 _ _ h)
  let middleEdge := s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
    (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2)
  have hstep : ∀ {C D}, G.Adj C D →
      (f C ≠ f D ↔ s(C, D) = middleEdge) := by
    exact phaseGraph_componentLabel_step n Θ₁ Θ₂ M σ.1 σ.2 b hb horient τ
      hτ.2.1 hτ.2.2.2.1
  have hf : ∀ c, f (Quot.mk _ c) = τ c := by
    intro c
    rfl
  have hupperErasure : TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
      (0, 0, (M : ℤ) + 1) = false := by
    rcases tree_cut_cochain n Θ₁ Θ₂ M σ with ⟨_, _, _, hupper, _, _⟩
    exact hupper
  have hupper : τ (0, 0, (M : ℤ) + 1) = false := by
    rw [hτSpec]
    exact hupperErasure
  have hτspin := hτ.2.2.2.1
  have hτbubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M τ := by
    intro c
    let q : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) := Quot.mk _ c
    have htreePath : ∀ target,
        ∃ p : G.Walk q target, p.IsPath := by
      intro target
      obtain ⟨p, hp⟩ := htree.existsUnique_path q target
      exact ⟨p, hp.1⟩
    cases hc : τ c with
    | true =>
      obtain ⟨p, hp⟩ := htreePath lo
      have hstart : f q = f lo := by
        simp [q, f, lo, hc, hτ.2.2.1]
      have havoid : middleEdge ∉ p.edges := by
        intro he
        exact (walk_labels_ne_of_path_through_edge p hp he hstep) hstart
      have hcomp := phaseGraph_walk_filledComponent n Θ₁ Θ₂ σ.1 τ hτspin f
        middleEdge hstep hf p havoid c
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) rfl rfl
      obtain ⟨d, hpath, _hvalue, hperiod⟩ :=
        sameSpinComponent_to_starPath n Θ₁ Θ₂ τ hτperiodAll hcomp
      have hdEq : d =
          (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) +
            (d - (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)) := by
        abel
      have hdBottom := TiltedIsing.Impl.inBottomSlab_add_period n Θ₁ Θ₂ M _ _
        hperiod (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
      rw [← hdEq] at hdBottom
      exact ⟨d, by simpa [hc] using hpath, by simpa [hc] using hdBottom⟩
    | false =>
      obtain ⟨p, hp⟩ := htreePath hi
      have hstart : f q = f hi := by
        simp [q, f, hi, hc, hupper]
      have havoid : middleEdge ∉ p.edges := by
        intro he
        exact (walk_labels_ne_of_path_through_edge p hp he hstep) hstart
      have hcomp := phaseGraph_walk_filledComponent n Θ₁ Θ₂ σ.1 τ hτspin f
        middleEdge hstep hf p havoid c (0, 0, (M : ℤ) + 1) rfl rfl
      obtain ⟨d, hpath, _hvalue, hperiod⟩ :=
        sameSpinComponent_to_starPath n Θ₁ Θ₂ τ hτperiodAll hcomp
      have hdEq : d = (0, 0, (M : ℤ) + 1) +
          (d - (0, 0, (M : ℤ) + 1)) := by abel
      have hdTop := inTopSlab_add_period n Θ₁ Θ₂ M _ _ hperiod
        (TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M)
      rw [← hdEq] at hdTop
      exact ⟨d, by simpa [hc] using hpath, by simpa [hc] using hdTop⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hτSpec]
    exact hτbubble
  · exact (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1.2.1
  · rcases tree_cut_cochain n Θ₁ Θ₂ M σ with
      ⟨_, _, _, _, hbottom, _, _, _⟩
    exact hbottom
  · rcases tree_cut_cochain n Θ₁ Θ₂ M σ with
      ⟨_, _, _, _, _, htop, _, _⟩
    exact htop

private theorem bottomSlab_of_cutoff_le (n Θ₁ Θ₂ : ℕ+) {M M' : ℕ}
    (hMM' : M ≤ M') {c : ℤ × ℤ × ℤ}
    (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M' c) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c := by
  unfold TiltedIsing.InBottomSlab at hc ⊢
  have hM : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hMM'
  linarith

private theorem lowerEndAt_liesBottom (n Θ₁ Θ₂ : ℕ+) {M M' : ℕ}
    (hMM' : M ≤ M') :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M
      (0, 0, -(M' : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) := by
  apply bottomSlab_of_cutoff_le n Θ₁ Θ₂ hMM'
  exact TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M'

private theorem upperEndAt_liesTop (n Θ₁ Θ₂ : ℕ+) {M M' : ℕ}
    (hMM' : M ≤ M') :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (0, 0, (M' : ℤ) + 1) := by
  unfold TiltedIsing.InTopSlab
  have hM : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hMM'
  have hs : (0 : ℝ) ≤
      ((((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2)) /
        ((n : ℕ) : ℝ)) := by positivity
  push_cast
  linarith

private theorem erasureMiddleEdge_eq_of_endVertices
    (n Θ₁ Θ₂ : ℕ+) (M M' : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool)
    (hσM : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hσM' : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M')
    (hlo : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) =
      Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)
        (0, 0, -(M' : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
    (hhi : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)
        (0, 0, (M : ℤ) + 1) =
      Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)
        (0, 0, (M' : ℤ) + 1)) :
    TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨σ, hσM⟩ =
      TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M' ⟨σ, hσM'⟩ := by
  classical
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ
  let lo₁ : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi₁ : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let lo₂ : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) :=
    Quot.mk _ (0, 0, -(M' : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi₂ : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) :=
    Quot.mk _ (0, 0, (M' : ℤ) + 1)
  let T₁ := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσM).2.2.1
  let T₂ := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M' σ hσM').2.2.1
  let P₁ := Classical.choose (T₁.existsUnique_path lo₁ hi₁)
  let P₂ := Classical.choose (T₂.existsUnique_path lo₂ hi₂)
  have hP₁ : P₁.IsPath := (Classical.choose_spec (T₁.existsUnique_path lo₁ hi₁)).1
  have hP₂ : P₂.IsPath := (Classical.choose_spec (T₂.existsUnique_path lo₂ hi₂)).1
  let P₂cast : G.Walk lo₁ hi₁ := P₂.copy hlo.symm hhi.symm
  have hP₂castPath : P₂cast.IsPath := by
    exact (P₂.isPath_copy hlo.symm hhi.symm).2 hP₂
  have hT₁ := T₁.existsUnique_path lo₁ hi₁
  have hP₂eq : P₂cast = P₁ := hT₁.unique hP₂castPath hP₁
  change (P₁.getVert ((P₁.length - 1) / 2),
      P₁.getVert ((P₁.length + 1) / 2)) =
    (P₂.getVert ((P₂.length - 1) / 2), P₂.getVert ((P₂.length + 1) / 2))
  have hleft : P₁.getVert ((P₁.length - 1) / 2) =
      P₂.getVert ((P₂.length - 1) / 2) := by
    have h := congrArg (fun p : G.Walk lo₁ hi₁ => p.getVert ((p.length - 1) / 2)) hP₂eq
    simpa [P₂cast] using h.symm
  have hright : P₁.getVert ((P₁.length + 1) / 2) =
      P₂.getVert ((P₂.length + 1) / 2) := by
    have h := congrArg (fun p : G.Walk lo₁ hi₁ => p.getVert ((p.length + 1) / 2)) hP₂eq
    simpa [P₂cast] using h.symm
  exact Prod.ext hleft hright

theorem erasure_extension_invariant (n Θ₁ Θ₂ : ℕ+) {M M' : ℕ}
    (hMM' : M ≤ M') (σ : ℤ × ℤ × ℤ → Bool)
    (hσM : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hσM' : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M') :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M' ⟨σ, hσM'⟩ =
      TiltedIsing.isingErasure n Θ₁ Θ₂ M ⟨σ, hσM⟩ := by
  classical
  let loM : ℤ × ℤ × ℤ :=
    (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let loM' : ℤ × ℤ × ℤ :=
    (0, 0, -(M' : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hiM : ℤ × ℤ × ℤ := (0, 0, (M : ℤ) + 1)
  let hiM' : ℤ × ℤ × ℤ := (0, 0, (M' : ℤ) + 1)
  have hloComp := TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ hσM loM'
    (lowerEndAt_liesBottom n Θ₁ Θ₂ hMM')
  have hhiComp := TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ hσM hiM'
    (upperEndAt_liesTop n Θ₁ Θ₂ hMM')
  have hlo : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) loM =
      Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) loM' := by
    exact Quot.sound (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hloComp)
  have hhi : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) hiM =
      Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) hiM' := by
    exact Quot.sound (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hhiComp)
  have hmid := erasureMiddleEdge_eq_of_endVertices n Θ₁ Θ₂ M M' σ hσM hσM'
    (by simpa [loM, loM'] using hlo) (by simpa [hiM, hiM'] using hhi)
  have hbond : ∀ b', TiltedIsing.IsErasureBond n Θ₁ Θ₂ M ⟨σ, hσM⟩ b' ↔
      TiltedIsing.IsErasureBond n Θ₁ Θ₂ M' ⟨σ, hσM'⟩ b' := by
    intro b'
    simp only [TiltedIsing.IsErasureBond]
    rw [hmid]
  obtain ⟨b, hb, horient⟩ :=
    erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M ⟨σ, hσM⟩
  obtain ⟨τ, hτ, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_end_constancy
      n Θ₁ Θ₂ M σ hσM b hb
  have hτErasure : ∀ b', τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
      TiltedIsing.IsErasureBond n Θ₁ Θ₂ M ⟨σ, hσM⟩ b' := by
    intro b'
    exact (hτ.2.1 b').trans
      (isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M ⟨σ, hσM⟩ b hb horient b').symm
  have hτSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M ⟨σ, hσM⟩).2 τ
    ⟨hτ.1, hτErasure, hτ.2.2.1⟩
  have hbase : τ loM' = true := by
    have hconst := hτ.2.2.2.1 loM loM'
      (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
      (lowerEndAt_liesBottom n Θ₁ Θ₂ hMM')
    exact hconst.symm.trans hτ.2.2.1
  have hbaseM : TiltedIsing.isingErasure n Θ₁ Θ₂ M ⟨σ, hσM⟩ loM' = true := by
    rw [← hτSpec]
    exact hbase
  have hbaseM' : TiltedIsing.isingErasure n Θ₁ Θ₂ M' ⟨σ, hσM'⟩ loM' = true := by
    simpa [loM'] using (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M' ⟨σ, hσM'⟩).1.2.2
  apply TiltedIsing.Impl.binary_eq_of_same_disagreements _ _ (by
    intro c i
    exact ((TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M' ⟨σ, hσM'⟩).1.2.1 (c, i)).trans
      ((hbond (c, i)).symm.trans
        ((TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M ⟨σ, hσM⟩).1.2.1 (c, i)).symm))
    loM' ?_
  exact hbaseM'.trans hbaseM.symm

theorem isingErasure_periodic_all (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (γ : ℤ × ℤ × ℤ) (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ) :
    ∀ c, TiltedIsing.isingErasure n Θ₁ Θ₂ M σ (c + γ) =
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c := by
  classical
  obtain ⟨b, hb, horient⟩ := erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M σ
  obtain ⟨τ, hτ, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_spin_and_incidence
      n Θ₁ Θ₂ M σ.1 σ.2 b hb
  have hmarkedErasure : ∀ b', τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
      TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' := by
    intro b'
    exact (hτ.2.1 b').trans
      (isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M σ b hb horient b').symm
  have hτSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).2 τ
    ⟨hτ.1, hmarkedErasure, hτ.2.2.1⟩
  have hperiod := cochain_periodic_all n Θ₁ Θ₂ M σ b hb τ hτ.1 hτ.2.1
    horient hmarkedErasure hτ.2.2.2.1 hτ.2.2.1 γ hγ
  intro c
  rw [← hτSpec]
  exact hperiod c

/-- Erasure is the identity on bubble-free configurations (§6.6.1 [`sec:ising-bubbles`]).
This is the identity clause used by the symmetry step. -/
theorem identity_of_isBubbleFree (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ.1) :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M σ = σ.1 := by
  obtain ⟨b, hb, horient⟩ := erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M σ
  obtain ⟨_, _, _, hsingleComponent⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_noBubble n Θ₁ Θ₂ M σ.1 σ.2
  have hspec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1
  obtain ⟨hperiod, hselected, hlower⟩ := hspec
  have hdis : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ b'.1 ≠
          TiltedIsing.isingErasure n Θ₁ Θ₂ M σ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        σ.1 b'.1 ≠ σ.1 (b'.1 + TiltedIsing.unitVec b'.2) := by
    intro b'
    constructor
    · intro hout
      obtain ⟨b₀, hb₀, _, hcomp⟩ := (hselected b').mp hout
      exact TiltedIsing.Impl.samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ.1 hb₀ hcomp
    · intro hb'
      have hcomp := hsingleComponent hBubble b b' hb hb'
      exact (hselected b').mpr ⟨b, hb, horient, hcomp⟩
  apply TiltedIsing.Impl.binary_eq_of_same_disagreements _ _ (by
    intro c i
    exact hdis (c, i))
    (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) ?_
  rw [hlower]
  exact (σ.2.2.1 _ (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M)).symm

end TiltedIsing.Impl.Erasure

end
