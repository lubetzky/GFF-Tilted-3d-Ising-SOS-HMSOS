-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.GasRepresentation
public import TiltedIsing.Impl.Tetris.PhaseTreeNodes
import Mathlib.Tactic

/-!
# Reverse map and partition identity for the one-sheet contour gas

This module proves the converse configuration map and finite-volume weight identity in
§6.6.1 [`sec:ising-bubbles`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open scoped symmDiff

private theorem sameCylinderPlaquette_self (n Θ₁ Θ₂ : ℕ+) (b : Bond) :
    SameCylinderPlaquette n Θ₁ Θ₂ b b := by
  refine ⟨(0, 0, 0), ⟨0, 0, by simp⟩, ?_⟩
  rcases b with ⟨⟨x, y, z⟩, i⟩
  simp [translateBond]

private theorem compatible_family_interface_disjoint {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) (I : ErasureInterface n Θ₁ Θ₂ M)
    (havoid : ∀ γ ∈ F,
      ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) :
    ∀ γ ∈ F, Disjoint γ.1 (disagreementBonds I.1.1) := by
  intro γ hγ
  apply Set.disjoint_left.mpr
  intro b hbγ hbI
  exact havoid γ hγ ⟨b, hbγ, b, hbI,
    Or.inl (sameCylinderPlaquette_self n Θ₁ Θ₂ b)⟩

private theorem symmDiff_eq_union_of_disjoint {α : Type*} (S T : Set α)
    (h : Disjoint S T) : S ∆ T = S ∪ T := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_union]
  constructor
  · rintro (⟨hxS, _⟩ | ⟨hxT, _⟩)
    · exact Or.inl hxS
    · exact Or.inr hxT
  · rintro (hxS | hxT)
    · exact Or.inl ⟨hxS, fun hxT => (Set.disjoint_left.mp h) hxS hxT⟩
    · exact Or.inr ⟨hxT, fun hxS => (Set.disjoint_left.mp h) hxS hxT⟩

private theorem listUnion_mem_iff {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (L : List (IsingContour n Θ₁ Θ₂ M)) (b : Bond) :
    b ∈ L.foldr (fun γ S => γ.1 ∪ S) ∅ ↔ ∃ γ ∈ L, b ∈ γ.1 := by
  induction L with
  | nil => simp
  | cons γ L ih =>
      change (b ∈ γ.1 ∪ L.foldr (fun δ S => δ.1 ∪ S) ∅) ↔
        ∃ δ ∈ γ :: L, b ∈ δ.1
      rw [Set.mem_union, ih]
      constructor
      · rintro (hb | ⟨δ, hδ, hbδ⟩)
        · exact ⟨γ, by simp, hb⟩
        · exact ⟨δ, by simp [hδ], hbδ⟩
      · rintro ⟨δ, hδ, hbδ⟩
        simp only [List.mem_cons] at hδ
        rcases hδ with rfl | hδ
        · exact Or.inl hbδ
        · exact Or.inr ⟨δ, hδ, hbδ⟩

private theorem interface_disjoint_family_union {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) (I : ErasureInterface n Θ₁ Θ₂ M)
    (havoid : ∀ γ ∈ F,
      ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) :
    Disjoint (disagreementBonds I.1.1)
      (F.toList.foldr (fun γ S => γ.1 ∪ S) ∅) := by
  apply Set.disjoint_left.mpr
  intro b hbI hbF
  obtain ⟨γ, hγ, hbγ⟩ := (listUnion_mem_iff F.toList b).mp hbF
  exact havoid γ (Finset.mem_toList.mp hγ) ⟨b, hbγ, b, hbI,
    Or.inl (sameCylinderPlaquette_self n Θ₁ Θ₂ b)⟩

private theorem contourFamilyToggle_disagreement_union (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) :
    disagreementBonds (contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1) =
      disagreementBonds I.1.1 ∪
        F.1.toList.foldr (fun γ S => γ.1 ∪ S) ∅ := by
  have hxor : disagreementBonds
      (contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1) =
      disagreementBonds I.1.1 ∆ contourListSupport F.1.toList := by
    change disagreementBonds
      (fun c => I.1.1 c ^^ contourListFilling n Θ₁ Θ₂ M F.1.toList c) = _
    rw [disagreementBonds_xor, contourListFilling_disagreementBonds]
  rw [hxor, contourFamilySupport_eq_union F.1 F.2.1]
  exact symmDiff_eq_union_of_disjoint _ _
    (interface_disjoint_family_union F.1 I F.2.2)

private theorem samePlaquetteComponent_transfer_support
    (n Θ₁ Θ₂ : ℕ+) (σ τ : Cube → Bool) (S : Set Bond) (b b' : Bond)
    (hsource : disagreementBonds σ = S)
    (htarget : ∀ x ∈ S, τ x.1 ≠ τ (x.1 + TiltedIsing.unitVec x.2))
    (hcomp : SamePlaquetteComponent n Θ₁ Θ₂ σ b b')
    (hb : b ∈ S) : SamePlaquetteComponent n Θ₁ Θ₂ τ b b' := by
  induction hcomp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a a' hprev hstep ih =>
      have ha : a ∈ S := by rw [← hsource]; exact hstep.1
      have ha' : a' ∈ S := by rw [← hsource]; exact hstep.2.1
      exact Relation.ReflTransGen.tail ih
        ⟨htarget a ha, htarget a' ha', hstep.2.2⟩

private theorem samePlaquetteComponent_right_disagreement
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) {b b' : Bond}
    (hcomp : SamePlaquetteComponent n Θ₁ Θ₂ σ b b')
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) := by
  induction hcomp with
  | refl => exact hb
  | @tail a a' hprev hstep ih => exact hstep.2.1

private theorem contourFamilyToggle_disagreement_mem {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I)
    (τ : Cube → Bool)
    (hτ : τ = contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
    (b : Bond) (hb : b ∈ disagreementBonds τ) :
    b ∈ disagreementBonds I.1.1 ∨ ∃ γ ∈ F.1, b ∈ γ.1 := by
  rw [hτ, contourFamilyToggle_disagreement_union] at hb
  rw [Set.mem_union] at hb
  rcases hb with hbI | hbrest
  · exact Or.inl hbI
  · right
    obtain ⟨γ, hγ, hbγ⟩ := (listUnion_mem_iff F.1.toList b).mp hbrest
    exact ⟨γ, Finset.mem_toList.mp hγ, hbγ⟩

private theorem contourFamilyToggle_boundary_bonds_connected
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I)
    (τ : Cube → Bool) (hτ : τ = contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1) :
    (∀ b b', b ∈ disagreementBonds I.1.1 → b' ∈ disagreementBonds I.1.1 →
      SamePlaquetteComponent n Θ₁ Θ₂ τ b b') ∧
    (∀ γ ∈ F.1, ∀ b b', b ∈ γ.1 → b' ∈ γ.1 →
      SamePlaquetteComponent n Θ₁ Θ₂ τ b b') := by
  have htog : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    rw [hτ]
    exact contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1
  have hdis : ∀ b ∈ disagreementBonds τ,
      b ∈ disagreementBonds I.1.1 ∨ ∃ γ ∈ F.1, b ∈ γ.1 :=
    fun b hb => contourFamilyToggle_disagreement_mem I F τ hτ b hb
  constructor
  · intro b b' hb hb'
    have hconn := (TiltedIsing.Impl.Tetris.phaseTree_torus_noBubble
      n Θ₁ Θ₂ M I.1.1 I.1.2).2.2.2 I.2 b b'
      (by simpa [disagreementBonds] using hb)
      (by simpa [disagreementBonds] using hb')
    exact samePlaquetteComponent_transfer_support n Θ₁ Θ₂ I.1.1 τ
      (disagreementBonds I.1.1) b b' rfl
      (by
        intro x hx
        have hmem : x ∈ disagreementBonds τ := by
          rw [hτ, contourFamilyToggle_disagreement_union]
          simp only [Set.mem_union]
          exact Or.inl hx
        change τ x.1 ≠ τ (x.1 + TiltedIsing.unitVec x.2)
        exact hmem)
      hconn hb
  · intro γ hγ b b' hb hb'
    have hfill := contourFilling_spec n Θ₁ Θ₂ M γ
    exact samePlaquetteComponent_transfer_support n Θ₁ Θ₂
      (contourFilling n Θ₁ Θ₂ M γ) τ γ.1 b b' hfill.2.1
      (by
        intro x hx
        have hmem : x ∈ disagreementBonds τ := by
          rw [hτ, contourFamilyToggle_disagreement_union]
          right
          exact (listUnion_mem_iff F.1.toList x).2
            ⟨γ, Finset.mem_toList.mpr hγ, hx⟩
        change τ x.1 ≠ τ (x.1 + TiltedIsing.unitVec x.2)
        exact hmem)
      (hfill.2.2.2 b hb b' hb') hb

private theorem componentStep_cylinderIncompatibility {n Θ₁ Θ₂ : ℕ+}
    (a a' : Bond)
    (hgeom : TiltedIsing.PlaquetteAdj a a' ∨
      (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1))) :
    SameCylinderPlaquette n Θ₁ Θ₂ a a' ∨ CylinderPlaquetteAdj n Θ₁ Θ₂ a a' := by
  rcases hgeom with hadj | ⟨hdir, hperiod⟩
  · right
    refine ⟨(0, 0, 0), ⟨0, 0, by simp⟩, ?_⟩
    have hzero : translateBond (0, 0, 0) a' = a' := by
      rcases a' with ⟨c, i⟩
      change (c + (0, 0, 0), i) = (c, i)
      apply Prod.ext
      · ext <;> simp
      · rfl
    rw [hzero]
    exact hadj
  · left
    have hdelta : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a.1 - a'.1) := by
      rw [show a.1 - a'.1 = -(a'.1 - a.1) by abel]
      exact TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hperiod
    refine ⟨a.1 - a'.1, hdelta, ?_⟩
    · rcases a with ⟨c, i⟩
      rcases a' with ⟨d, j⟩
      cases hdir
      change (c, i) = (d + (c - d), i)
      congr 1 <;> ext <;> simp <;> abel

private theorem no_component_crossing_contours
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I)
    (τ : Cube → Bool) (hτ : τ = contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
    (γ : IsingContour n Θ₁ Θ₂ M) (hγ : γ ∈ F.1)
    {b b' : Bond} (hb : b ∈ γ.1)
    (hcomp : SamePlaquetteComponent n Θ₁ Θ₂ τ b b') : b' ∈ γ.1 := by
  have hdis : ∀ x ∈ disagreementBonds τ,
      x ∈ disagreementBonds I.1.1 ∨ ∃ δ ∈ F.1, x ∈ δ.1 :=
    fun x hx => contourFamilyToggle_disagreement_mem I F τ hτ x hx
  induction hcomp with
  | refl => exact hb
  | @tail a a' hprev hstep ih =>
      have ha : a ∈ γ.1 := ih
      have ha' : a' ∈ disagreementBonds τ := by simpa [disagreementBonds] using hstep.2.1
      rcases hdis a' ha' with ha'I | ⟨δ, hδ, ha'δ⟩
      · have hbad := componentStep_cylinderIncompatibility a a' hstep.2.2
        exact (F.2.2 γ hγ ⟨a, ha, a', ha'I, hbad⟩).elim
      · by_cases hδγ : δ = γ
        · simpa [hδγ] using ha'δ
        · have hbad := componentStep_cylinderIncompatibility a a' hstep.2.2
          exact (F.2.1 γ hγ δ hδ (fun heq => hδγ heq.symm)
            ⟨a, ha, a', ha'δ, hbad⟩).elim

private theorem no_component_crossing_interface
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I)
    (τ : Cube → Bool) (hτ : τ = contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
    (γ : IsingContour n Θ₁ Θ₂ M) (hγ : γ ∈ F.1)
    {b b' : Bond} (hb : b ∈ γ.1) (hb'I : b' ∈ disagreementBonds I.1.1)
    (hcomp : SamePlaquetteComponent n Θ₁ Θ₂ τ b b') : False := by
  have hstepCross := no_component_crossing_contours n Θ₁ Θ₂ M I F τ hτ γ hγ hb hcomp
  exact (Set.disjoint_left.mp
    (compatible_family_interface_disjoint F.1 I F.2.2 γ hγ)) hstepCross hb'I

private theorem no_component_crossing_interface_fromInterface
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I)
    (τ : Cube → Bool) (hτ : τ = contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
    (γ : IsingContour n Θ₁ Θ₂ M) (hγ : γ ∈ F.1)
    {b b' : Bond} (hbI : b ∈ disagreementBonds I.1.1) (hb' : b' ∈ γ.1)
    (hcomp : SamePlaquetteComponent n Θ₁ Θ₂ τ b b') : False := by
  exact no_component_crossing_interface n Θ₁ Θ₂ M I F τ hτ γ hγ hb'
    hbI (TiltedIsing.Impl.Erasure.samePlaquetteComponent_symm n Θ₁ Θ₂ τ hcomp)

private theorem gas_phaseGraph_label_step
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : Bond) (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (q : Cube → Bool)
    (hmarked : ∀ b', q b'.1 ≠ q (b'.1 + TiltedIsing.unitVec b'.2) ↔
      SamePlaquetteComponent n Θ₁ Θ₂ σ b b')
    (hspin : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → q c = q d) :
    let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ
    let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
      Quot.lift q (fun _ _ h => hspin _ _ h)
    ∀ {C D}, G.Adj C D →
      (f C ≠ f D ↔ s(C, D) =
        s((Quot.mk _ b.1), (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)))) := by
  dsimp
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
    Quot.lift q (fun _ _ h => hspin _ _ h)
  let edge := s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1,
    Quot.mk _ (b.1 + TiltedIsing.unitVec b.2))
  intro C D hAdj
  have hrel : C ≠ D ∧
      ((∃ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) ∧
          Quot.mk _ c = C ∧ Quot.mk _ (c + TiltedIsing.unitVec i) = D) ∨
        (∃ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) ∧
          Quot.mk _ c = D ∧ Quot.mk _ (c + TiltedIsing.unitVec i) = C)) := by
    simpa [G, TiltedIsing.phaseGraph] using hAdj
  rcases hrel.2 with hforward | hbackward
  · obtain ⟨c, i, hbond, hC, hD⟩ := hforward
    have hlabels : f C ≠ f D ↔ q c ≠ q (c + TiltedIsing.unitVec i) := by
      rw [← hC, ← hD]
    have hcomponent := hmarked (c, i)
    have hphase := TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ hσ b (c, i) hb hbond
    change (f C ≠ f D ↔ s(C, D) = edge)
    rw [hlabels, hcomponent]
    constructor
    · intro hc
      calc
        s(C, D) = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := by
          rw [← hC, ← hD]
        _ = edge := (hphase.mp hc).symm
    · intro he
      apply hphase.mpr
      calc
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) = edge := rfl
        _ = s(C, D) := he.symm
        _ = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := by
          rw [← hC, ← hD]
  · obtain ⟨c, i, hbond, hC, hD⟩ := hbackward
    have hlabels : f C ≠ f D ↔ q c ≠ q (c + TiltedIsing.unitVec i) := by
      rw [← hC, ← hD]
      exact ne_comm
    have hcomponent := hmarked (c, i)
    have hphase := TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ hσ b (c, i) hb hbond
    have hrepr : s(C, D) = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := by
      calc
        s(C, D) = s(Quot.mk _ (c + TiltedIsing.unitVec i), Quot.mk _ c) := by
          rw [← hC, ← hD]
        _ = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := Sym2.eq_swap
    change (f C ≠ f D ↔ s(C, D) = edge)
    rw [hlabels, hcomponent]
    constructor
    · intro hc
      calc
        s(C, D) = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := hrepr
        _ = edge := (hphase.mp hc).symm
    · intro he
      apply hphase.mpr
      calc
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) = edge := rfl
        _ = s(C, D) := he.symm
        _ = s(Quot.mk _ c, Quot.mk _ (c + TiltedIsing.unitVec i)) := hrepr

private theorem gas_walk_labels_eq_of_avoiding_edge {V : Type*} {G : SimpleGraph V}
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

private theorem gas_walk_labels_ne_of_path_through_edge {V : Type*} {G : SimpleGraph V}
    {f : V → Bool} {e : Sym2 V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (he : e ∈ p.edges)
    (hstep : ∀ {a b}, G.Adj a b → (f a ≠ f b ↔ s(a, b) = e)) : f u ≠ f v := by
  induction p with
  | nil => simp at he
  | @cons a b c hab q ih =>
      have hnodup := hp.edges_nodup
      rcases List.nodup_cons.mp hnodup with ⟨hhead, _⟩
      have hheadNotTail : s(a, b) ∉ q.edges := by
        change s(a, b) ∉ q.edges at hhead
        exact hhead
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have htailEq : f b = f c := gas_walk_labels_eq_of_avoiding_edge q hstep (by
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

private theorem list_length_le_one_of_nodup_all_eq {α : Type*} (e : α)
    (L : List α) (hnodup : L.Nodup) (heq : ∀ x ∈ L, x = e) : L.length ≤ 1 := by
  cases L with
  | nil => simp
  | cons x L =>
      cases L with
      | nil => simp
      | cons y L =>
          have hnot : x ∉ y :: L := (List.nodup_cons.mp hnodup).1
          have hxy : x = y := (heq x (by simp)).trans (heq y (by simp)).symm
          exact (hnot (by simp [hxy])).elim

private theorem walk_edge_eq_endpoint_pair_of_length_one
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hlen : p.length = 1) {e : Sym2 V}
    (he : e ∈ p.edges) : e = s(u, v) := by
  cases p with
  | nil => simp at hlen
  | @cons a b c hab q =>
      rw [SimpleGraph.Walk.length_cons] at hlen
      have hq : q.length = 0 := by omega
      cases q with
      | nil =>
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false] at he
          simpa using he
      | @cons b' c' d hbc r => simp at hq

private theorem walk_endpoint_pair_mem_edges_of_length_one
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hlen : p.length = 1) : s(u, v) ∈ p.edges := by
  cases hedge : p.edges with
  | nil =>
      have hpNil : p.Nil := (SimpleGraph.Walk.edges_eq_nil).mp hedge
      have hzero : p.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hpNil
      omega
  | cons e es =>
      have he : e ∈ p.edges := by simp [hedge]
      have heq := walk_edge_eq_endpoint_pair_of_length_one p hlen he
      rw [← heq]
      simp

private theorem contourFamilyToggle_contour_edge_not_on_path
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I)
    (γ : IsingContour n Θ₁ Θ₂ M) (hγ : γ ∈ F.1) (b : Bond) (hb : b ∈ γ.1)
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂
      (contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)).Walk
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
      (Quot.mk _ (0, 0, (M : ℤ) + 1)))
    (hp : p.IsPath) :
    s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∉ p.edges := by
  let τ := contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1
  let htog := contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1
  have hbτ : b ∈ disagreementBonds τ := by
    rw [contourFamilyToggle_disagreement_union]
    simp only [Set.mem_union]
    exact Or.inr ((listUnion_mem_iff F.1.toList b).2
      ⟨γ, Finset.mem_toList.mpr hγ, hb⟩)
  change s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∉ p.edges
  obtain ⟨q, hq, _⟩ := TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_spin_and_incidence
    n Θ₁ Θ₂ M τ htog b (by simpa [disagreementBonds] using hbτ)
  have hconn := (contourFamilyToggle_boundary_bonds_connected n Θ₁ Θ₂ M I F τ rfl).2
    γ hγ
  have hqSupport : disagreementBonds q = γ.1 := by
    ext x
    constructor
    · intro hx
      have hdiff : q x.1 ≠ q (x.1 + TiltedIsing.unitVec x.2) := by
        simpa [disagreementBonds] using hx
      have hcomp := (hq.2.1 x).mp hdiff
      exact no_component_crossing_contours n Θ₁ Θ₂ M I F τ rfl γ hγ hb hcomp
    · intro hx
      have hcomp := hconn b x hb hx
      have hdiff := (hq.2.1 x).mpr hcomp
      simpa [disagreementBonds] using hdiff
  let fill := contourFilling n Θ₁ Θ₂ M γ
  let lo : Cube := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Cube := (0, 0, (M : ℤ) + 1)
  have hsame : ∀ c i, q c ≠ q (c + TiltedIsing.unitVec i) ↔
      Bool.not (fill c) ≠ Bool.not (fill (c + TiltedIsing.unitVec i)) := by
    intro c i
    have hqmem := congrArg (fun S : Set Bond => (c, i) ∈ S) hqSupport
    have hfmem := congrArg (fun S : Set Bond => (c, i) ∈ S)
      (contourFilling_spec n Θ₁ Θ₂ M γ).2.1
    have hqiff : q c ≠ q (c + TiltedIsing.unitVec i) ↔ (c, i) ∈ γ.1 := by
      simpa [disagreementBonds] using hqmem
    have hfiff : fill c ≠ fill (c + TiltedIsing.unitVec i) ↔ (c, i) ∈ γ.1 := by
      simpa [disagreementBonds] using hfmem
    have hnot : (Bool.not (fill c) ≠ Bool.not (fill (c + TiltedIsing.unitVec i))) ↔
        fill c ≠ fill (c + TiltedIsing.unitVec i) := by
      constructor
      · intro h heq
        exact h (congrArg Bool.not heq)
      · intro h heq
        apply h
        have hnot := congrArg Bool.not heq
        simpa using hnot
    exact hqiff.trans (hfiff.symm.trans hnot.symm)
  have hlo : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M lo :=
    TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M
  have hhi : TiltedIsing.InTopSlab n Θ₁ Θ₂ M hi :=
    TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M
  have hfillLo : fill lo = false := (contourFilling_spec n Θ₁ Θ₂ M γ).1.2.1 lo hlo
  have hfillHi : fill hi = false := (contourFilling_spec n Θ₁ Θ₂ M γ).1.2.2.1 hi hhi
  have hqEq : q = fun c => !fill c := by
    apply TiltedIsing.Impl.binary_eq_of_same_disagreements q (fun c => Bool.not (fill c))
      hsame lo ?_
    rw [hq.2.2.1, hfillLo]
    rfl
  have hqEnds : q lo = q hi := by
    rw [hqEq]
    simp [hfillLo, hfillHi]
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) → Bool :=
    Quot.lift q (fun _ _ h => hq.2.2.2.1 _ _ h)
  have hstep' : ∀ {C D}, (TiltedIsing.phaseGraph n Θ₁ Θ₂ τ).Adj C D →
      (f C ≠ f D ↔ s(C, D) =
        s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2))) := by
    intro C D hAdj
    exact gas_phaseGraph_label_step n Θ₁ Θ₂ M τ htog b
      (by simpa [disagreementBonds] using hbτ) q hq.2.1 hq.2.2.2.1 hAdj
  have hlabels : f (Quot.mk _ lo) = f (Quot.mk _ hi) := by
    simpa [f] using hqEnds
  intro he
  have hne := gas_walk_labels_ne_of_path_through_edge p hp he hstep'
  exact hne hlabels

/-- A compatible family leaves exactly one component separating the two cylinder ends
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem contourFamilyToggle_endSeparatingCount_eq_one
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) :
    TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M
      ⟨contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1,
        contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1⟩ = 1 := by
  classical
  let τ := contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1
  let htog := contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M τ htog).2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hle : p.edges.length ≤ 1 := by
    cases hpEdges : p.edges with
    | nil => simp
    | cons e es =>
        have hnodup : (e :: es).Nodup := by simpa [hpEdges] using hp.edges_nodup
        apply list_length_le_one_of_nodup_all_eq e (e :: es) hnodup
        intro e' he'
        simp only [hpEdges, List.mem_cons] at he'
        rcases he' with rfl | he'
        · rfl
        · obtain ⟨b, hb, hbe⟩ :=
            TiltedIsing.Impl.Erasure.phaseGraph_walk_edge_has_disagreementBond
              n Θ₁ Θ₂ τ p e (by rw [hpEdges]; simp)
          obtain ⟨b', hb', hbe'⟩ :=
            TiltedIsing.Impl.Erasure.phaseGraph_walk_edge_has_disagreementBond
              n Θ₁ Θ₂ τ p e' (by rw [hpEdges]; simp [he'])
          have hdis := fun x hx => contourFamilyToggle_disagreement_mem I F τ rfl x hx
          rcases hdis b hb with hbI | ⟨γ, hγ, hbγ⟩
          · rcases hdis b' hb' with hb'I | ⟨γ', hγ', hbγ'⟩
            · have hcomp := (contourFamilyToggle_boundary_bonds_connected
                n Θ₁ Θ₂ M I F τ rfl).1 b b' hbI hb'I
              have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
                n Θ₁ Θ₂ M τ htog b b' (by simpa [disagreementBonds] using hb)
                (by simpa [disagreementBonds] using hb')).mp hcomp
              calc
                e' = s(Quot.mk _ b'.1, Quot.mk _ (b'.1 + TiltedIsing.unitVec b'.2)) := hbe'.symm
                _ = s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) := hedge.symm
                _ = e := hbe
            · have he'path : e' ∈ p.edges := by rw [hpEdges]; simp [he']
              have hnot := contourFamilyToggle_contour_edge_not_on_path n Θ₁ Θ₂ M I F
                γ' hγ' b' hbγ' p hp
              rw [← hbe'] at he'path
              exact (hnot he'path).elim
          · have hepath : e ∈ p.edges := by rw [hpEdges]; simp
            have hnot := contourFamilyToggle_contour_edge_not_on_path n Θ₁ Θ₂ M I F
              γ hγ b hbγ p hp
            rw [← hbe] at hepath
            exact (hnot hepath).elim
  have hle' : p.length ≤ 1 := by simpa using hle
  have hodd : Odd p.length := by
    have h := TiltedIsing.Impl.Erasure.endSeparatingCount_odd n Θ₁ Θ₂ M ⟨τ, htog⟩
    rw [TiltedIsing.Impl.Erasure.endSeparatingCount_eq_path_length] at h
    change Odd p.length at h
    exact h
  have hlen : p.length = 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  rw [TiltedIsing.Impl.Erasure.endSeparatingCount_eq_path_length]
  simpa [p, htree, lo, hi] using hlen

/-- For a compatible zero-end family, the distinguished phase-tree component after toggling is
exactly the original interface component (§6.6.1 [`sec:ising-bubbles`]). -/
theorem contourFamilyToggle_erasure_eq_interface
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M
      ⟨contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1,
        contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1⟩ = I.1.1 := by
  classical
  let τ := contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1
  let htog := contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1
  obtain ⟨b, hbI, _hbIedge⟩ :=
    TiltedIsing.Impl.Erasure.erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M I.1
  have hbτ : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := by
    have hmem : b ∈ disagreementBonds τ := by
      rw [show τ = contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1 from rfl,
        contourFamilyToggle_disagreement_union]
      exact Set.mem_union_left _ (by simpa [disagreementBonds] using hbI)
    simpa [disagreementBonds] using hmem
  obtain ⟨q, hq, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_spin_and_incidence
      n Θ₁ Θ₂ M τ htog b hbτ
  have hconn := (contourFamilyToggle_boundary_bonds_connected n Θ₁ Θ₂ M I F τ rfl).1
  have hqSupport : disagreementBonds q = disagreementBonds I.1.1 := by
    ext b'
    constructor
    · intro hq'
      have hcomp := (hq.2.1 b').mp (by simpa [disagreementBonds] using hq')
      have hb'τ : b' ∈ disagreementBonds τ := by
        have hdiff := samePlaquetteComponent_right_disagreement n Θ₁ Θ₂ τ hcomp hbτ
        simpa [disagreementBonds] using hdiff
      rcases contourFamilyToggle_disagreement_mem I F τ rfl b' hb'τ with hb'I | ⟨γ, hγ, hb'γ⟩
      · exact hb'I
      · exact (no_component_crossing_interface_fromInterface n Θ₁ Θ₂ M I F τ rfl
          γ hγ hbI hb'γ hcomp).elim
    · intro hb'I
      have hcomp := hconn b b' (by simpa [disagreementBonds] using hbI)
        (by simpa [disagreementBonds] using hb'I)
      have hq' := (hq.2.1 b').mpr hcomp
      simpa [disagreementBonds] using hq'
  let lo : Cube := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Cube := (0, 0, (M : ℤ) + 1)
  have hlo : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M lo :=
    TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M
  have hhi : TiltedIsing.InTopSlab n Θ₁ Θ₂ M hi :=
    TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M
  have hqlo : q lo = true := hq.2.2.1
  have hIlo : I.1.1 lo = true := I.1.2.2.1 lo hlo
  have hsame : ∀ c i, q c ≠ q (c + TiltedIsing.unitVec i) ↔
      I.1.1 c ≠ I.1.1 (c + TiltedIsing.unitVec i) := by
    intro c i
    have hset := congrArg (fun S : Set Bond => (c, i) ∈ S) hqSupport
    simpa [disagreementBonds] using hset
  have hqEqI : q = I.1.1 := by
    apply TiltedIsing.Impl.binary_eq_of_same_disagreements q I.1.1 hsame lo
    rw [hqlo, hIlo]
  have hqhi : q hi = false := by
    rw [hqEqI]
    exact I.1.2.2.2 hi hhi
  let eI := s(Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) b.1,
    Quot.mk _ (b.1 + TiltedIsing.unitVec b.2))
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M τ htog).2.2.1
  let p := Classical.choose (htree.existsUnique_path (Quot.mk _ lo) (Quot.mk _ hi))
  have hp : p.IsPath := (Classical.choose_spec
    (htree.existsUnique_path (Quot.mk _ lo) (Quot.mk _ hi))).1
  have hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M ⟨τ, htog⟩ = 1 :=
    contourFamilyToggle_endSeparatingCount_eq_one n Θ₁ Θ₂ M I F
  have hlen : p.length = 1 := by
    rw [TiltedIsing.Impl.Erasure.endSeparatingCount_eq_path_length] at hK
    simpa [p, htree, lo, hi] using hK
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) → Bool :=
    Quot.lift q (fun _ _ h => hq.2.2.2.1 _ _ h)
  have hstep : ∀ {C D}, (TiltedIsing.phaseGraph n Θ₁ Θ₂ τ).Adj C D →
      (f C ≠ f D ↔ s(C, D) = eI) := by
    intro C D hAdj
    exact gas_phaseGraph_label_step n Θ₁ Θ₂ M τ htog b hbτ q
      hq.2.1 hq.2.2.2.1 hAdj
  have heIpath : eI ∈ p.edges := by
    by_contra havoid
    have heq := gas_walk_labels_eq_of_avoiding_edge p hstep havoid
    have hne : f (Quot.mk _ lo) ≠ f (Quot.mk _ hi) := by
      change q lo ≠ q hi
      rw [hqlo, hqhi]
      decide
    exact hne heq
  have heIends : eI = s(Quot.mk _ lo, Quot.mk _ hi) :=
    walk_edge_eq_endpoint_pair_of_length_one p hlen heIpath
  have hmidEnds := TiltedIsing.Impl.Ising.gasMiddleEdge_eq_ends n Θ₁ Θ₂ M
    ⟨τ, htog⟩ hK
  have heImid : eI = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := by
    rw [hmidEnds]
    exact heIends
  have hbMid :
      ((Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩ ∨
        (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2), Quot.mk _ b.1) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩) := by
    rcases Sym2.eq_iff.mp heImid with h | h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Prod.ext h.2 h.1)
  have hselected : ∀ b' : Bond,
      I.1.1 b'.1 ≠ I.1.1 (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M ⟨τ, htog⟩ b' := by
    intro b'
    constructor
    · intro hb'I'
      have hcomp := hconn b b' (by simpa [disagreementBonds] using hbI)
        (by simpa [disagreementBonds] using hb'I')
      exact ⟨b, hbτ, hbMid, hcomp⟩
    · rintro ⟨bm, hbm, hbmMid, hcomp⟩
      have hbmEdge : gasPhaseEdge n Θ₁ Θ₂ τ bm =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := by
        rcases hbmMid with h | h
        · simpa [gasPhaseEdge] using congrArg (fun z => s(z.1, z.2)) h
        · calc
            gasPhaseEdge n Θ₁ Θ₂ τ bm =
                s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2,
                  (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1) := by
                    simpa [gasPhaseEdge] using congrArg (fun z => s(z.2, z.1)) h
            _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
                (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := Sym2.eq_swap
      have hbEdge : gasPhaseEdge n Θ₁ Θ₂ τ b = gasPhaseEdge n Θ₁ Θ₂ τ bm := by
        calc
          gasPhaseEdge n Θ₁ Θ₂ τ b = eI := rfl
          _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := heImid
          _ = gasPhaseEdge n Θ₁ Θ₂ τ bm := hbmEdge.symm
      have hsameComp := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
        n Θ₁ Θ₂ M τ htog b bm hbτ hbm).mpr hbEdge
      have hcomp' := Relation.ReflTransGen.trans hsameComp hcomp
      have hq' := (hq.2.1 b').mpr hcomp'
      have hI' : I.1.1 b'.1 ≠ I.1.1 (b'.1 + TiltedIsing.unitVec b'.2) := by
        rw [← hqEqI]
        simpa [disagreementBonds] using hq'
      exact hI'
  have hIperiod := I.1.2.1
  have hIlo' : I.1.1 lo = true := hIlo
  have hspec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M ⟨τ, htog⟩).2 I.1.1
  exact (hspec ⟨hIperiod, hselected, hIlo'⟩).symm

/-- Add a compatible zero-end contour family to its interface. The result belongs to the one-sheet
erasure fiber by the source construction (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def compatibleContourFamilyToOneSheetFiber
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) :
    OneSheetErasureFiber n Θ₁ Θ₂ M I := by
  let τ := contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1
  let htog := contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1
  have herasure := contourFamilyToggle_erasure_eq_interface n Θ₁ Θ₂ M I F
  have hinterface : erasureInterfaceOfConfig n Θ₁ Θ₂ M ⟨τ, htog⟩ = I := by
    apply Subtype.ext
    apply Subtype.ext
    exact herasure
  exact ⟨⟨τ, htog⟩, hinterface,
    contourFamilyToggle_endSeparatingCount_eq_one n Θ₁ Θ₂ M I F⟩

/-- Extracting the phase-tree contours of the toggled family recovers that family
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem oneSheetContourFamily_toggle_inverse
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) :
    oneSheetContourFamily n Θ₁ Θ₂ M I
      (compatibleContourFamilyToOneSheetFiber n Θ₁ Θ₂ M I F) = F.1 := by
  classical
  let σ := compatibleContourFamilyToOneSheetFiber n Θ₁ Θ₂ M I F
  let τ := contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1
  have htog : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1
  have hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M ⟨τ, htog⟩ = 1 :=
    contourFamilyToggle_endSeparatingCount_eq_one n Θ₁ Θ₂ M I F
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M τ htog).2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hlen : p.length = 1 := by
    rw [TiltedIsing.Impl.Erasure.endSeparatingCount_eq_path_length] at hK
    change p.length = 1 at hK
    exact hK
  have hmidEnds := TiltedIsing.Impl.Ising.gasMiddleEdge_eq_ends n Θ₁ Θ₂ M
    ⟨τ, htog⟩ hK
  apply Finset.ext
  intro γ
  apply Iff.symm
  constructor
  · intro hγ
    obtain ⟨fill, hfillSpec⟩ := γ.2
    obtain ⟨b, hb⟩ := hfillSpec.2.2.1
    have hbτ : b ∈ disagreementBonds τ := by
      rw [contourFamilyToggle_disagreement_union]
      exact Set.mem_union_right _ ((listUnion_mem_iff F.1.toList b).2
        ⟨γ, Finset.mem_toList.mpr hγ, hb⟩)
    have hbdiff : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := by
      simpa [disagreementBonds] using hbτ
    let e := gasPhaseEdge n Θ₁ Θ₂ τ b
    have he : e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1 :=
      gasPhaseEdge_mem n Θ₁ Θ₂ M σ.1 b hbdiff
    have heoff : e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
      intro heq
      have hmidPath : s(lo, hi) ∈ p.edges := by
        have h := walk_endpoint_pair_mem_edges_of_length_one p hlen
        simpa [lo, hi] using h
      have heq' : e = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := by
        simpa [σ, compatibleContourFamilyToOneSheetFiber] using heq
      have hePath : e ∈ p.edges := by
        rw [heq', hmidEnds]
        exact hmidPath
      have hnot := contourFamilyToggle_contour_edge_not_on_path n Θ₁ Θ₂ M I F
        γ hγ b hb p hp
      exact hnot (by simpa [e, gasPhaseEdge] using hePath)
    let ek : {e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ τ)) //
        e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1 ∧
          e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2)} := ⟨e, he, heoff⟩
    let δ := gasContourForOffEdge n Θ₁ Θ₂ M σ.1 hK ek
    have hδmember : δ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ :=
      oneSheetContourFamily_contains_offEdge n Θ₁ Θ₂ M I σ e he heoff
    have hδspec := gasContourForOffEdge_spec n Θ₁ Θ₂ M σ.1 hK ek
    have hγspec : γ.1 = {b' | τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ τ b' = e} := by
      ext b'
      constructor
      · intro hb'
        have hconn := (contourFamilyToggle_boundary_bonds_connected
          n Θ₁ Θ₂ M I F τ rfl).2 γ hγ b b' hb hb'
        have hτ' : b' ∈ disagreementBonds τ := by
          change b' ∈ disagreementBonds (contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
          rw [contourFamilyToggle_disagreement_union]
          exact Set.mem_union_right _ ((listUnion_mem_iff F.1.toList b').2
            ⟨γ, Finset.mem_toList.mpr hγ, hb'⟩)
        have hEdge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
          n Θ₁ Θ₂ M τ htog b b' hbdiff (by simpa [disagreementBonds] using hτ')).mp hconn
        exact ⟨by simpa [disagreementBonds] using hτ', by
          dsimp [e, gasPhaseEdge] at hEdge ⊢
          exact hEdge.symm⟩
      · rintro ⟨hτ', hEdge⟩
        have hcomp := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
          n Θ₁ Θ₂ M τ htog b b' hbdiff hτ').mpr (by
            dsimp [e, gasPhaseEdge] at hEdge ⊢
            exact hEdge.symm)
        exact no_component_crossing_contours n Θ₁ Θ₂ M I F τ rfl γ hγ hb hcomp
    have hδspec' : δ.1 = {b' | τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ τ b' = e} := by
      simpa [σ, δ, ek, τ, compatibleContourFamilyToOneSheetFiber] using hδspec
    have hδeq : δ = γ := by
      apply Subtype.ext
      rw [hδspec', hγspec]
    simpa [σ, δ, hδeq] using hδmember
  · intro hγ
    obtain ⟨e, he, heoff, hγsupport⟩ :=
      oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ hγ
    obtain ⟨fill, hfillSpec⟩ := γ.2
    obtain ⟨b, hb⟩ := hfillSpec.2.2.1
    have hbInExtracted : b ∈ γ.1 := hb
    have hγsupportB := congrArg (fun S : Set Bond => b ∈ S) hγsupport
    have hbSpec : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ τ b = e := by
      simpa [σ, compatibleContourFamilyToOneSheetFiber, Set.mem_setOf_eq,
        disagreementBonds] using hγsupportB.mp hbInExtracted
    let eτ := gasPhaseEdge n Θ₁ Θ₂ τ b
    rcases contourFamilyToggle_disagreement_mem I F τ rfl b
      (by simpa [disagreementBonds] using hbSpec.1) with hbI | ⟨δ, hδ, hbδ⟩
    · have hIselected : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ.1 b := by
        have herase : TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 = I.1.1 := by
          simpa [σ, compatibleContourFamilyToOneSheetFiber] using
            contourFamilyToggle_erasure_eq_interface n Θ₁ Θ₂ M I F
        have hspec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ.1).1.2.1 b
        rw [herase] at hspec
        exact (hspec.mp hbI)
      obtain ⟨bm, hbm, hbmMid, hcomp⟩ := hIselected
      have hbmMid' :
          ((Quot.mk _ bm.1, Quot.mk _ (bm.1 + TiltedIsing.unitVec bm.2)) =
              TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩ ∨
            (Quot.mk _ (bm.1 + TiltedIsing.unitVec bm.2), Quot.mk _ bm.1) =
              TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩) := by
        simpa [σ, compatibleContourFamilyToOneSheetFiber] using hbmMid
      have hbmEdgeτ : gasPhaseEdge n Θ₁ Θ₂ τ bm =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := by
        change s(Quot.mk _ bm.1, Quot.mk _ (bm.1 + TiltedIsing.unitVec bm.2)) =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2)
        apply Sym2.eq_iff.mpr
        rcases hbmMid' with h | h
        · rcases Prod.mk.inj h with ⟨h₁, h₂⟩
          exact Or.inl ⟨h₁, h₂⟩
        · rcases Prod.mk.inj h with ⟨h₁, h₂⟩
          exact Or.inr ⟨h₂, h₁⟩
      have hcomp' : SamePlaquetteComponent n Θ₁ Θ₂ τ bm b := by
        simpa [σ, compatibleContourFamilyToOneSheetFiber] using hcomp
      have hbmτ : τ bm.1 ≠ τ (bm.1 + TiltedIsing.unitVec bm.2) := by
        simpa [σ, compatibleContourFamilyToOneSheetFiber] using hbm
      have hphase : gasPhaseEdge n Θ₁ Θ₂ τ b = gasPhaseEdge n Θ₁ Θ₂ τ bm :=
        (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
          n Θ₁ Θ₂ M τ htog b bm hbSpec.1 hbmτ).mp
          (TiltedIsing.Impl.Erasure.samePlaquetteComponent_symm n Θ₁ Θ₂ τ hcomp')
      have hbeqτ : eτ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M ⟨τ, htog⟩).2) := by
        calc
          eτ = gasPhaseEdge n Θ₁ Θ₂ τ b := rfl
          _ = gasPhaseEdge n Θ₁ Θ₂ τ bm := hphase
          _ = _ := hbmEdgeτ
      have heqσ : e = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
        simpa [σ, compatibleContourFamilyToOneSheetFiber, eτ, hbSpec.2] using hbeqτ
      exact (heoff heqσ).elim
    · have hτb : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := hbSpec.1
      have hfamilyConn := (contourFamilyToggle_boundary_bonds_connected
        n Θ₁ Θ₂ M I F τ rfl).2 δ hδ
      have hγsupportRaw : ∀ b', b' ∈ γ.1 ↔
          τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ∧
            gasPhaseEdge n Θ₁ Θ₂ τ b' = e := by
        intro b'
        have h := congrArg (fun S : Set Bond => b' ∈ S) hγsupport
        simpa [σ, compatibleContourFamilyToOneSheetFiber, Set.mem_setOf_eq,
          disagreementBonds] using h
      have hγsupport' : ∀ b', b' ∈ γ.1 ↔
          τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ∧
            gasPhaseEdge n Θ₁ Θ₂ τ b' = eτ := by
        intro b'
        rw [hγsupportRaw b']
        constructor
        · rintro ⟨hτ', hEdge⟩
          exact ⟨hτ', hEdge.trans hbSpec.2.symm⟩
        · rintro ⟨hτ', hEdge⟩
          exact ⟨hτ', hEdge.trans hbSpec.2⟩
      have hδγ : δ = γ := by
        apply Subtype.ext
        apply Set.ext
        intro b'
        constructor
        · intro hb'
          have hcomp := hfamilyConn b b' hbδ hb'
          have hmem : b' ∈ disagreementBonds τ := by
            rw [contourFamilyToggle_disagreement_union]
            exact Set.mem_union_right _ ((listUnion_mem_iff F.1.toList b').2
              ⟨δ, Finset.mem_toList.mpr hδ, hb'⟩)
          have hτ' : τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) := by
            simpa [disagreementBonds] using hmem
          have hphase := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
            n Θ₁ Θ₂ M τ htog b b' hτb hτ').mp hcomp
          exact (hγsupport' b').mpr ⟨hτ', by
            calc
              gasPhaseEdge n Θ₁ Θ₂ τ b' = gasPhaseEdge n Θ₁ Θ₂ τ b := hphase.symm
              _ = eτ := rfl⟩
        · intro hb'
          have hx := (hγsupport' b').mp hb'
          have hEdge : gasPhaseEdge n Θ₁ Θ₂ τ b = gasPhaseEdge n Θ₁ Θ₂ τ b' :=
            rfl.trans hx.2.symm
          have hcomp := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
            n Θ₁ Θ₂ M τ htog b b' hτb hx.1).mpr hEdge
          exact no_component_crossing_contours n Θ₁ Θ₂ M I F τ rfl δ hδ hbδ hcomp
      simpa [hδγ] using hδ

/-- Extract the compatible contour family from a one-sheet configuration. -/
@[expose] noncomputable def oneSheetFiberToCompatibleContourFamily
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I :=
  ⟨oneSheetContourFamily n Θ₁ Θ₂ M I σ,
    ⟨oneSheetContourFamily_compatible n Θ₁ Θ₂ M I σ,
      oneSheetContourFamily_avoidsInterface n Θ₁ Θ₂ M I σ⟩⟩

/-- The source's two contour maps are inverse, including the interface avoidance condition
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def oneSheetFiberContourEquiv
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) :
    OneSheetErasureFiber n Θ₁ Θ₂ M I ≃ InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I where
  toFun := oneSheetFiberToCompatibleContourFamily n Θ₁ Θ₂ M I
  invFun := compatibleContourFamilyToOneSheetFiber n Θ₁ Θ₂ M I
  left_inv := by
    intro σ
    apply Subtype.ext
    apply Subtype.ext
    exact oneSheetContourFamily_reconstruct n Θ₁ Θ₂ M I σ
  right_inv := by
    intro F
    apply Subtype.ext
    exact oneSheetContourFamily_toggle_inverse n Θ₁ Θ₂ M I F

private theorem oneSheet_relativeWeight_eq_contourActivity
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n I.1.1 : ℝ))) =
      ∏ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
        contourActivity n Θ₁ Θ₂ M β γ := by
  have henergy := oneSheetContourFamily_energy_decomposition n Θ₁ Θ₂ M I σ
  have henergyReal :
      (TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
        ∑ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
          (contourArea n Θ₁ Θ₂ M γ : ℝ) := by
    rw [henergy]
    push_cast
    ring
  rw [henergyReal, Finset.mul_sum, Real.exp_sum]
  simp [contourActivity]

/-- The one-sheet fiber sum equals the partition function of compatible contours avoiding the
interface, which is `eq:ising-one-sheet-gas` (Proposition 6.23 [`prop:ising-one-sheet-contours`]). -/
theorem oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) :
    oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I =
      interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I := by
  classical
  letI : Finite (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M)
  letI : Finite (OneSheetErasureFiber n Θ₁ Θ₂ M I) := Finite.of_injective
    (fun σ : OneSheetErasureFiber n Θ₁ Θ₂ M I => σ.1) Subtype.val_injective
  letI : Fintype (OneSheetErasureFiber n Θ₁ Θ₂ M I) := Fintype.ofFinite _
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  let E := oneSheetFiberContourEquiv n Θ₁ Θ₂ M I
  have hsum :
      (∑ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
        Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n I.1.1 : ℝ)))) =
      ∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I,
        ∏ γ ∈ F.1, contourActivity n Θ₁ Θ₂ M β γ := by
    apply Fintype.sum_equiv E
    intro σ
    exact oneSheet_relativeWeight_eq_contourActivity β n Θ₁ Θ₂ M I σ
  let pF : Finset (IsingContour n Θ₁ Θ₂ M) → Prop := fun F =>
    IsCompatibleContourFamily F ∧
      ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)
  let w : Finset (IsingContour n Θ₁ Θ₂ M) → ℝ := fun F =>
    ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ
  have hsub :
      (∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I, w F.1) =
        ∑ F : Finset (IsingContour n Θ₁ Θ₂ M), if pF F then w F else 0 := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype pF
      (fun F => if pF F then w F else 0)
    have hpos :
        (∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I,
          if pF F.1 then w F.1 else 0) =
          ∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I, w F.1 := by
      apply Fintype.sum_congr
      intro F
      rw [if_pos (show pF F.1 from F.2)]
    have hzero :
        (∑ F : {F : Finset (IsingContour n Θ₁ Θ₂ M) // ¬ pF F},
          if pF F.1 then w F.1 else 0) = 0 := by
      apply Fintype.sum_eq_zero
      intro F
      rw [if_neg F.2]
    have hsplit' :
        (∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I,
          if pF F.1 then w F.1 else 0) +
          (∑ F : {F : Finset (IsingContour n Θ₁ Θ₂ M) // ¬ pF F},
            if pF F.1 then w F.1 else 0) =
          ∑ F : Finset (IsingContour n Θ₁ Θ₂ M), if pF F then w F else 0 := by
      simpa [pF, InterfaceCompatibleContourFamily] using hsplit
    calc
      ∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I, w F.1 =
          (∑ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I,
            if pF F.1 then w F.1 else 0) +
            (∑ F : {F : Finset (IsingContour n Θ₁ Θ₂ M) // ¬ pF F},
              if pF F.1 then w F.1 else 0) := by rw [hpos, hzero]; simp
      _ = ∑ F : Finset (IsingContour n Θ₁ Θ₂ M), if pF F then w F else 0 := hsplit'
  change
    (∑ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n I.1.1 : ℝ)))) =
      ∑ F : Finset (IsingContour n Θ₁ Θ₂ M),
        if IsCompatibleContourFamily F ∧
            ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) then
          ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ else 0
  rw [hsum]
  simpa [pF, w, InterfaceCompatibleContourFamily] using hsub

/-- The normalized logarithmic correction in the one-sheet representation, as defined in
Proposition 6.23 [`prop:ising-one-sheet-contours`]. -/
@[expose] noncomputable def oneSheetNormalizedLogCorrection (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) : ℝ :=
  Real.log (oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I) -
    Real.log (closedContourPartitionFunction n Θ₁ Θ₂ M β)

/-- The one-sheet partition function is positive because the empty contour family reverses to a
configuration in its fiber (§6.6.1 [`sec:ising-bubbles`]). -/
theorem oneSheetErasurePartitionFunction_pos (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :
    0 < oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I := by
  classical
  let F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I :=
    ⟨∅, by simp [IsCompatibleContourFamily]⟩
  let σ := compatibleContourFamilyToOneSheetFiber n Θ₁ Θ₂ M I F
  letI : Finite (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M)
  letI : Finite (OneSheetErasureFiber n Θ₁ Θ₂ M I) := Finite.of_injective
    (fun τ : OneSheetErasureFiber n Θ₁ Θ₂ M I => τ.1) Subtype.val_injective
  letI : Fintype (OneSheetErasureFiber n Θ₁ Θ₂ M I) := Fintype.ofFinite _
  unfold oneSheetErasurePartitionFunction
  have hterm : 0 < Real.exp (-β *
      ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n I.1.1 : ℝ))) := Real.exp_pos _
  have hle : Real.exp (-β *
      ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n I.1.1 : ℝ))) ≤
      ∑ τ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
        Real.exp (-β * ((TiltedIsing.isingEnergy n τ.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n I.1.1 : ℝ))) := by
    exact Finset.single_le_sum
      (f := fun τ : OneSheetErasureFiber n Θ₁ Θ₂ M I =>
        Real.exp (-β * ((TiltedIsing.isingEnergy n τ.1.1 : ℝ) -
          (TiltedIsing.isingEnergy n I.1.1 : ℝ))))
      (s := Finset.univ) (a := σ)
      (by intro τ hτ; exact Real.exp_nonneg _)
      (Finset.mem_univ σ)
  exact lt_of_lt_of_le (by simpa using hterm) (by simpa using hle)

/-- The unrestricted contour partition function is positive because its empty family has weight
one (§6.6.1 [`sec:ising-bubbles`]). -/
theorem closedContourPartitionFunction_pos (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    0 < closedContourPartitionFunction n Θ₁ Θ₂ M β := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  unfold closedContourPartitionFunction
  have hempty :
      (if IsCompatibleContourFamily (∅ : Finset (IsingContour n Θ₁ Θ₂ M)) then
        ∏ γ ∈ (∅ : Finset (IsingContour n Θ₁ Θ₂ M)),
          contourActivity n Θ₁ Θ₂ M β γ else 0) = 1 := by
    simp [IsCompatibleContourFamily]
  have hle : 1 ≤ ∑ F : Finset (IsingContour n Θ₁ Θ₂ M),
      if IsCompatibleContourFamily F then
        ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ else 0 := by
    calc
      1 = (if IsCompatibleContourFamily (∅ : Finset (IsingContour n Θ₁ Θ₂ M)) then
          ∏ γ ∈ (∅ : Finset (IsingContour n Θ₁ Θ₂ M)),
            contourActivity n Θ₁ Θ₂ M β γ else 0) := hempty.symm
      _ ≤ ∑ F : Finset (IsingContour n Θ₁ Θ₂ M),
          if IsCompatibleContourFamily F then
            ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ else 0 := by
        exact Finset.single_le_sum
          (f := fun F : Finset (IsingContour n Θ₁ Θ₂ M) =>
            if IsCompatibleContourFamily F then
              ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ else 0)
          (s := Finset.univ) (a := ∅)
          (by
            intro F hF
            by_cases hcompat : IsCompatibleContourFamily F
            · rw [if_pos hcompat]
              apply Finset.prod_nonneg
              intro γ hγ
              exact Real.exp_nonneg _
            · simp [hcompat])
          (Finset.mem_univ ∅)
  linarith

/-- Positivity and the gas restriction bound imply the source sign of the logarithmic
correction (§6.6.1 [`sec:ising-bubbles`]). -/
theorem oneSheetNormalizedLogCorrection_nonpos (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (hXi : 0 < oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I)
    (hZ : 0 < closedContourPartitionFunction n Θ₁ Θ₂ M β) :
    oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I ≤ 0 := by
  unfold oneSheetNormalizedLogCorrection
  apply sub_nonpos.mpr
  apply (Real.log_le_log_iff hXi hZ).2
  exact (oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction
      β n Θ₁ Θ₂ M I).le.trans
    (interfaceCompatibleContourPartitionFunction_le_closedContourPartitionFunction
      β n Θ₁ Θ₂ M I)

/-- The gas representation step: the extracted off-interface phase-tree edges are zero-end
contours compatible with one another and with the interface; the two cochain-toggle maps invert
one another, the energy splits into interface area plus contour areas, the finite partition
identity holds, and the restricted gas gives the nonpositive normalized logarithm
(§6.6.1 [`sec:ising-bubbles`]).

Statement
* Context parameters `β`, `n`, `Θ₁`, `Θ₂`, `M`, and fitting bubble-free interface `I` are the
  explicit binders immediately below.
* Off-interface phase-tree edge and zero-end contour clause is the first conjunct: it records the
  edge, its inequality with the interface edge, its component support, and a filling satisfying
  `IsClosedContourConfig`.
* Pairwise compatibility and compatibility with `I` are the second and third conjuncts.
* Adding contour cochains recovers the fiber configuration in the fourth conjunct.
* Reversing extraction recovers every compatible family in the fifth conjunct.
* The energy formula is the sixth conjunct.
* `eq:ising-one-sheet-gas` is the seventh conjunct.
* `Ξ^(1) ≤ Z⁰` is the eighth conjunct.
* The ninth conjunct is `U ≤ 0`; its two positivity premises are the explicit log-domain
  conditions.
-/
theorem ising_gas_representation (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :
    (∀ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      (∀ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
        ∃ e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1.1)),
          e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1 ∧
            e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
              (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) ∧
            γ.1 = {b | σ.1.1 b.1 ≠
              σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
              gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b = e} ∧
            ∃ τ : Cube → Bool, IsClosedContourConfig n Θ₁ Θ₂ M τ ∧
              disagreementBonds τ = γ.1) ∧
      ∀ (e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1.1)))
        (he : e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1)
        (heoff : e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2)),
          gasContourForOffEdge n Θ₁ Θ₂ M σ.1 σ.2.2
            ⟨e, he, heoff⟩ ∈
            oneSheetContourFamily n Θ₁ Θ₂ M I σ) ∧
    (∀ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      IsCompatibleContourFamily (oneSheetContourFamily n Θ₁ Θ₂ M I σ)) ∧
    (∀ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      ∀ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
        ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) ∧
    (∀ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      contourFamilyToggle n Θ₁ Θ₂ M I.1.1
        (oneSheetContourFamily n Θ₁ Θ₂ M I σ) = σ.1.1) ∧
    (∀ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I,
      oneSheetContourFamily n Θ₁ Θ₂ M I
        (compatibleContourFamilyToOneSheetFiber n Θ₁ Θ₂ M I F) = F.1) ∧
    (∀ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      TiltedIsing.isingEnergy n σ.1.1 =
        TiltedIsing.isingEnergy n I.1.1 +
          ∑ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
            contourArea n Θ₁ Θ₂ M γ) ∧
    oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I =
      interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I ∧
    oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I ≤
      closedContourPartitionFunction n Θ₁ Θ₂ M β ∧
    (0 < oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I →
      0 < closedContourPartitionFunction n Θ₁ Θ₂ M β →
        oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ
    constructor
    · intro γ hγ
      obtain ⟨e, he, heoff, hsupport⟩ :=
        oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ hγ
      rcases γ.2 with ⟨τ, hτ, hdis, _hne, _hconn⟩
      exact ⟨e, he, heoff, hsupport, τ, hτ, hdis⟩
    · intro e he heoff
      exact oneSheetContourFamily_contains_offEdge n Θ₁ Θ₂ M I σ e he heoff
  · intro σ
    exact oneSheetContourFamily_compatible n Θ₁ Θ₂ M I σ
  · intro σ
    exact oneSheetContourFamily_avoidsInterface n Θ₁ Θ₂ M I σ
  · intro σ
    exact oneSheetContourFamily_reconstruct n Θ₁ Θ₂ M I σ
  · intro F
    exact oneSheetContourFamily_toggle_inverse n Θ₁ Θ₂ M I F
  · intro σ
    exact oneSheetContourFamily_energy_decomposition n Θ₁ Θ₂ M I σ
  · exact oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction
      β n Θ₁ Θ₂ M I
  · rw [oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction
      β n Θ₁ Θ₂ M I]
    exact interfaceCompatibleContourPartitionFunction_le_closedContourPartitionFunction
      β n Θ₁ Θ₂ M I
  · intro hXi hZ
    exact oneSheetNormalizedLogCorrection_nonpos β n Θ₁ Θ₂ M I hXi hZ

#print ising_gas_representation

end TiltedIsing.Impl.Ising

end
