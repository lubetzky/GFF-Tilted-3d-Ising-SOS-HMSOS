-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Erasure.StepsCore
import TiltedIsing.Impl.PhaseTree.Tree
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.Erasure

/-- `PlaquetteAdj` is symmetric. -/
theorem plaquetteAdj_symm (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

/-- Reversing a chain of disagreement plaquettes preserves plaquette-component membership. -/
theorem samePlaquetteComponent_symm (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) {b b' : (ℤ × ℤ × ℤ) × Fin 3}
    (h : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b' b := by
  have hstep_symm : ∀ {a a' : (ℤ × ℤ × ℤ) × Fin 3},
      (σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) ∧
        σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2) ∧
        (TiltedIsing.PlaquetteAdj a a' ∨
          (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))) →
      σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2) ∧
        σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) ∧
        (TiltedIsing.PlaquetteAdj a' a ∨
          (a.2 = a'.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a.1 - a'.1))) := by
    intro a a' hstep
    rcases hstep with ⟨ha, ha', hadj | ⟨hdir, hperiod⟩⟩
    · exact ⟨ha', ha, Or.inl (plaquetteAdj_symm a a' hadj)⟩
    · have hperiod' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a.1 - a'.1) := by
        simpa only [neg_sub] using inPeriodLattice_neg n Θ₁ Θ₂ hperiod
      exact ⟨ha', ha, Or.inr ⟨hdir.symm, hperiod'⟩⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a a' hpath hstep ih =>
    exact Relation.ReflTransGen.trans
      (.single (hstep_symm hstep)) ih

/-- Equality of plaquette-component quotient classes yields a connecting plaquette chain. -/
theorem samePlaquetteComponent_of_quot_eq (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) {b b' : (ℤ × ℤ × ℤ) × Fin 3}
    (h : Quot.mk (TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ) b =
      Quot.mk _ b') : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
  letI : Setoid ((ℤ × ℤ × ℤ) × Fin 3) := {
    r := TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ
    iseqv := {
      refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a a' h
        exact samePlaquetteComponent_symm n Θ₁ Θ₂ σ h
      trans := by
        intro a b c h₁ h₂
        exact Relation.ReflTransGen.trans h₁ h₂
    }
  }
  change Quotient.mk _ b = Quotient.mk _ b' at h
  exact Quotient.exact h

/-- Every phase-graph adjacency is represented by a disagreement bond. -/
theorem phaseGraph_adj_has_disagreementBond
    (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (hAdj : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Adj C D) :
    ∃ b : (ℤ × ℤ × ℤ) × Fin 3,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) ∧
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) = s(C, D) := by
  obtain ⟨_, hrel⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hAdj
  rcases hrel with ⟨c, i, hb, hC, hD⟩ | ⟨c, i, hb, hD, hC⟩
  · refine ⟨(c, i), hb, ?_⟩
    change s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) = s(C, D)
    rw [hC, hD]
  · refine ⟨(c, i), hb, ?_⟩
    change s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) = s(C, D)
    rw [hC, hD]
    exact Sym2.eq_swap

/-- Every edge used by a phase-graph walk is represented by a disagreement bond. -/
theorem phaseGraph_walk_edge_has_disagreementBond
    (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk C D)
    (e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)))
    (he : e ∈ p.edges) :
    ∃ b : (ℤ × ℤ × ℤ) × Fin 3,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) ∧
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) = e := by
  induction p with
  | nil => simp at he
  | @cons C E D hAdj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · obtain ⟨b, hb, hbe⟩ := phaseGraph_adj_has_disagreementBond n Θ₁ Θ₂ σ hAdj
      exact ⟨b, hb, hbe.trans he.symm⟩
    · exact ih he

/-- Select the plaquette-component quotient represented by an edge on a phase-graph walk. -/
noncomputable def pathPlaquetteComponent
    (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    [DecidableEq (Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)))]
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk C D)
    (e : {e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)) //
      e ∈ p.edges.toFinset}) :
    Quot (TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ) := by
  classical
  have he : e.1 ∈ p.edges := List.mem_toFinset.mp e.2
  exact Quot.mk _ (Classical.choose
    (phaseGraph_walk_edge_has_disagreementBond n Θ₁ Θ₂ σ p e.1 he))

/-- The finset of plaquette components represented by the edges of a phase-graph walk. -/
noncomputable def pathPlaquetteComponents
    (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    [DecidableEq (Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)))]
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk C D) :
    Finset (Quot (TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ)) := by
  classical
  exact p.edges.toFinset.attach.image (pathPlaquetteComponent n Θ₁ Θ₂ σ p)

private theorem pathPlaquetteComponents_card
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    [DecidableEq (Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)))]
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk C D) :
    (pathPlaquetteComponents n Θ₁ Θ₂ σ p).card = p.edges.toFinset.card := by
  classical
  have hinj : Set.InjOn (pathPlaquetteComponent n Θ₁ Θ₂ σ p)
      (p.edges.toFinset.attach : Set {e : Sym2 _ // e ∈ p.edges.toFinset}) := by
    intro e he f hf hEq
    have he' : e.1 ∈ p.edges := List.mem_toFinset.mp e.2
    have hf' : f.1 ∈ p.edges := List.mem_toFinset.mp f.2
    let be := Classical.choose
      (phaseGraph_walk_edge_has_disagreementBond n Θ₁ Θ₂ σ p e.1 he')
    let bf := Classical.choose
      (phaseGraph_walk_edge_has_disagreementBond n Θ₁ Θ₂ σ p f.1 hf')
    have hbe := Classical.choose_spec
      (phaseGraph_walk_edge_has_disagreementBond n Θ₁ Θ₂ σ p e.1 he')
    have hbf := Classical.choose_spec
      (phaseGraph_walk_edge_has_disagreementBond n Θ₁ Θ₂ σ p f.1 hf')
    have hquot : Quot.mk (TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ) be =
        Quot.mk _ bf := by
      unfold pathPlaquetteComponent at hEq
      change Quot.mk _ be = Quot.mk _ bf at hEq
      exact hEq
    have hcomp : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ be bf :=
      samePlaquetteComponent_of_quot_eq n Θ₁ Θ₂ σ hquot
    have hedge := (plaquette_component_iff_phase_edge_eq n Θ₁ Θ₂ M σ hσ
      be bf hbe.1 hbf.1).mp hcomp
    apply Subtype.ext
    calc
      e.1 = s(Quot.mk _ be.1, Quot.mk _ (be.1 + TiltedIsing.unitVec be.2)) := hbe.2.symm
      _ = s(Quot.mk _ bf.1, Quot.mk _ (bf.1 + TiltedIsing.unitVec bf.2)) := hedge
      _ = f.1 := hbf.2
  unfold pathPlaquetteComponents
  rw [Finset.card_image_iff.mpr hinj, Finset.card_attach]

/-- The number `K(σ)` of end-separating plaquette components: this finset contains exactly the
plaquette-component quotient classes represented by phase-tree edges on the occupied-to-vacant
end path. The edge/component bijection follows from the frozen no-multiple-component clause
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def endSeparatingCount (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) : ℕ := by
  classical
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let p := Classical.choose (htree.existsUnique_path
    (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
    (Quot.mk _ (0, 0, (M : ℤ) + 1)))
  exact (pathPlaquetteComponents n Θ₁ Θ₂ σ.1 p).card

/-- The number of end-separating plaquette components equals the length of the simple
end-to-end phase-tree path (§6.6.1 [`sec:ising-bubbles`]). -/
theorem endSeparatingCount_eq_path_length (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    endSeparatingCount n Θ₁ Θ₂ M σ =
      (Classical.choose
        ((TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1.existsUnique_path
          (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
          (Quot.mk _ (0, 0, (M : ℤ) + 1)))).length := by
  classical
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let p := Classical.choose (htree.existsUnique_path
    (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
    (Quot.mk _ (0, 0, (M : ℤ) + 1)))
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path _ _)).1
  change (pathPlaquetteComponents n Θ₁ Θ₂ σ.1 p).card = p.length
  calc
    (pathPlaquetteComponents n Θ₁ Θ₂ σ.1 p).card = p.edges.toFinset.card :=
      pathPlaquetteComponents_card n Θ₁ Θ₂ M σ.1 σ.2 p
    _ = p.edges.length := List.toFinset_card_of_nodup hp.edges_nodup
    _ = p.length := by simp

/-- The end-separating component count is odd because it is the length of the alternating-spin
path from the occupied to the vacant end (§6.6.1 [`sec:ising-bubbles`]). -/
theorem endSeparatingCount_odd (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    Odd (endSeparatingCount n Θ₁ Θ₂ M σ) := by
  rw [endSeparatingCount_eq_path_length]
  let hphase := TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2
  let htree := hphase.2.2.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  exact hphase.2.2.2.2.2.2.1 p hp

/-- The count is one exactly when the end-to-end path has one edge, hence one end-separating
plaquette component (§6.6.1 [`sec:ising-bubbles`]). -/
theorem endSeparatingCount_eq_one_iff_path_length_eq_one (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    endSeparatingCount n Θ₁ Θ₂ M σ = 1 ↔
      (Classical.choose
        ((TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1.existsUnique_path
          (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
          (Quot.mk _ (0, 0, (M : ℤ) + 1)))).length = 1 := by
  rw [endSeparatingCount_eq_path_length]


end TiltedIsing.Impl.Erasure

end
