-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.PhaseTree.WellDefined
public import TiltedIsing.Frozen.Defs.IsBubbleFree
public import TiltedIsing.Impl.Tetris.DotArrow

/-!
# Phase-tree nodes for the torus and plane Tetris settings

The torus statements are projections of the proved frozen phase-tree anchor. The plane
no-bubble predicate uses the vertical-tail convention.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The plane no-bubble clauses (i)–(ii): vertical ends, and a same-sign
`∗`-path from each cube to the corresponding vertical tail (Lemma 2.9 [`lem:phase-tree`]). -/
def PlaneNoBubble (σ : Cube → Bool) : Prop :=
  HasVerticalEnds σ ∧
    (∀ c, σ c = true → ∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d) ∧
    (∀ c, σ c = false → ∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d)

/-- Admissibility is the conjunction of the plane no-bubble clauses and edge-connectedness. -/
theorem admissibleOneStep_iff_planeNoBubble (σ : Cube → Bool) :
    AdmissibleOneStep σ ↔ PlaneNoBubble σ ∧ DisagreementSurfaceConnected σ := by
  constructor
  · rintro ⟨hEnds, hOccupied, hVacant, hConnected⟩
    exact ⟨⟨hEnds, hOccupied, hVacant⟩, hConnected⟩
  · rintro ⟨⟨hEnds, hOccupied, hVacant⟩, hConnected⟩
    exact ⟨hEnds, hOccupied, hVacant, hConnected⟩

private theorem bubblePath_sameSpinComponent (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (x y : Cube)
    (p : Relation.ReflTransGen
      (fun a b ↦ TiltedIsing.StarAdj a b ∧ σ b = σ x) x y) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ x y := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      have hspin := TiltedIsing.Impl.sameSpinComponent_spin n Θ₁ Θ₂ σ ih
      exact Relation.ReflTransGen.tail ih
        ⟨hspin.symm.trans hab.2.symm, Or.inl hab.1⟩

private theorem bubble_component_to_end (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ) (c : Cube) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c
      (if σ c then (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
        else (0, 0, (M : ℤ) + 1)) := by
  obtain ⟨d, p, hd⟩ := hBubble c
  have hcomp := bubblePath_sameSpinComponent n Θ₁ Θ₂ σ c d p
  by_cases hc : σ c = true
  · have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
      simpa [hc] using hd
    simpa [TiltedIsing.SameSpinComponent, hc] using hcomp.trans
      (TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ hσ d hbottom)
  · have hcFalse : σ c = false := Bool.eq_false_of_not_eq_true hc
    have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
      simpa [hcFalse] using hd
    simpa [TiltedIsing.SameSpinComponent, hcFalse] using hcomp.trans
      (TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ hσ d htop)

private theorem sameSpin_component_of_equal_spins (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ) {c d : Cube}
    (hcd : σ c = σ d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d := by
  have hc := bubble_component_to_end n Θ₁ Θ₂ M σ hσ hBubble c
  have hd := bubble_component_to_end n Θ₁ Θ₂ M σ hσ hBubble d
  rw [← hcd] at hd
  exact hc.trans (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hd)

private theorem bool_other_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem phaseTree_tau_eq_coverConfiguration (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ τ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : Bond) (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hτ : (∀ b' : Bond,
        τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
      τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) :
    τ = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) := by
  apply TiltedIsing.Impl.binary_eq_of_same_disagreements
  · intro c i
    exact (hτ.1 (c, i)).trans
      (TiltedIsing.Impl.coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) (c, i)).symm
  · exact hτ.2.trans (TiltedIsing.Impl.coverConfiguration_base n Θ₁ Θ₂ σ b
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)).symm

/-- The torus cochain label is constant on both tilted ends, which contain no plaquettes of its
selected component (the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_torus_cochain_end_constancy (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    ∀ b : Bond, σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      ∃! τ : Cube → Bool,
        (∀ c : Cube,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : Bond,
          τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
            TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true ∧
        (∀ c d, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
          TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ c = τ d) ∧
        (∀ c d, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
          TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d) := by
  intro b hb
  have hcert := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσ).2.2.2.2.2.2.2 b hb
  obtain ⟨τ, hτ, huniq⟩ := hcert
  have hτCover := phaseTree_tau_eq_coverConfiguration n Θ₁ Θ₂ M σ τ hσ b hb
    ⟨hτ.2.1, hτ.2.2⟩
  have hEnds :
      (∀ c d, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
        TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ c = τ d) ∧
      (∀ c d, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
        TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d) := by
    constructor
    · intro c d hc hd
      have hcd := TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ hσ c hc
      have hdc := TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ hσ d hd
      have hcomp := hcd.trans (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hdc)
      have hcover := TiltedIsing.Impl.coverConfiguration_component_eq
        n Θ₁ Θ₂ M σ hσ b hb
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) hcomp
      calc
        τ c = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
            (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) c :=
          congrFun hτCover c
        _ = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
            (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) d := hcover
        _ = τ d := (congrFun hτCover d).symm
    · intro c d hc hd
      have hcd := TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ hσ c hc
      have hdc := TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ hσ d hd
      have hcomp := hcd.trans (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hdc)
      have hcover := TiltedIsing.Impl.coverConfiguration_component_eq
        n Θ₁ Θ₂ M σ hσ b hb
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) hcomp
      calc
        τ c = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
            (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) c :=
          congrFun hτCover c
        _ = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
            (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) d := hcover
        _ = τ d := (congrFun hτCover d).symm
  refine ⟨τ, ⟨hτ.1, hτ.2.1, hτ.2.2, hEnds.1, hEnds.2⟩, ?_⟩
  intro τ' hτ'
  exact huniq τ' ⟨hτ'.1, hτ'.2.1, hτ'.2.2.1⟩

/-- The torus cochain label is constant on spin components, changes across its incident
plaquette component, and is unchanged across every other plaquette component
(the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_torus_cochain_spin_and_incidence (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    ∀ b : Bond, σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      ∃! τ : Cube → Bool,
        (∀ c : Cube,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : Bond,
          τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
            TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true ∧
        (∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d) ∧
        τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
        (∀ b' : Bond, σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
          ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
            τ b'.1 = τ (b'.1 + TiltedIsing.unitVec b'.2)) := by
  intro b hb
  have hcert := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσ).2.2.2.2.2.2.2 b hb
  obtain ⟨τ, hτ, huniq⟩ := hcert
  have hτCover := phaseTree_tau_eq_coverConfiguration n Θ₁ Θ₂ M σ τ hσ b hb
    ⟨hτ.2.1, hτ.2.2⟩
  have hspin : ∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d := by
    intro c d hcd
    have hcover := TiltedIsing.Impl.coverConfiguration_component_eq
      n Θ₁ Θ₂ M σ hσ b hb
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) hcd
    calc
      τ c = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
          (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) c :=
        congrFun hτCover c
      _ = TiltedIsing.Impl.coverConfiguration n Θ₁ Θ₂ σ b
          (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) d := hcover
      _ = τ d := (congrFun hτCover d).symm
  have hcross := (hτ.2.1 b).mpr .refl
  have hother : ∀ b' : Bond,
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
      τ b'.1 = τ (b'.1 + TiltedIsing.unitVec b'.2) := by
    intro b' hb' hnot
    by_contra hneq
    exact hnot ((hτ.2.1 b').mp hneq)
  refine ⟨τ, ⟨hτ.1, hτ.2.1, hτ.2.2, hspin, hcross, hother⟩, ?_⟩
  intro τ' hτ'
  exact huniq τ' ⟨hτ'.1, hτ'.2.1, hτ'.2.2.1⟩

/-- The torus cochain certificate: the unique periodic binary label associated to each
disagreement plaquette component. It also records constancy on both ends and on spin components,
and the change across the selected component (the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_cochain_certificate (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : Bond) (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    ∃! τ : Cube → Bool,
      ((∀ c : Cube,
        τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
          τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : Bond,
          τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
            TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) ∧
      (∀ c d, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
        TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ c = τ d) ∧
      (∀ c d, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
        TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d) ∧
      (∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
      (∀ b' : Bond, σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
        ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
          τ b'.1 = τ (b'.1 + TiltedIsing.unitVec b'.2)) := by
  obtain ⟨τE, hE, huniqE⟩ := phaseTree_torus_cochain_end_constancy n Θ₁ Θ₂ M σ hσ b hb
  obtain ⟨τI, hI, _huniqI⟩ := phaseTree_torus_cochain_spin_and_incidence n Θ₁ Θ₂ M σ hσ b hb
  have hIcore :
      (∀ c : Cube,
        τI (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τI c ∧
          τI (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τI c) ∧
      (∀ b' : Bond,
        τI b'.1 ≠ τI (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
      τI (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true :=
    ⟨hI.1, hI.2.1, hI.2.2.1⟩
  obtain ⟨τ₀, h₀, huniq₀⟩ :=
    (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσ).2.2.2.2.2.2.2 b hb
  have hEcore :
      (∀ c : Cube,
        τE (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τE c ∧
          τE (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τE c) ∧
      (∀ b' : Bond,
        τE b'.1 ≠ τE (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
      τE (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true :=
    ⟨hE.1, hE.2.1, hE.2.2.1⟩
  have hE0 : τE = τ₀ := huniq₀ τE hEcore
  have hI0 : τI = τ₀ := huniq₀ τI hIcore
  have hEq : τI = τE := hI0.trans hE0.symm
  refine ⟨τE, ?_, ?_⟩
  · refine ⟨⟨hE.1, hE.2.1, hE.2.2.1⟩, hE.2.2.2.1, hE.2.2.2.2, ?_⟩
    simpa [hEq] using hI.2.2.2
  · intro τ' hτ'
    rcases hτ' with ⟨hcore, hbottom, htop, hspin, hcross, hother⟩
    exact huniqE τ' ⟨hcore.1, hcore.2.1, hcore.2.2, hbottom, htop⟩

/-- The torus bridge and tree conclusions: the phase graph is a finite tree, with the incidence
data for every plaquette component (the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_torus_tree_and_incidence (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).IsTree ∧
    Finite (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)) ∧
    (∀ b b' : Bond,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
      (σ b.1 = σ b'.1 →
        TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
          TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
            (b.1 + TiltedIsing.unitVec b.2) (b'.1 + TiltedIsing.unitVec b'.2)) ∧
      (σ b.1 ≠ σ b'.1 →
        TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
            (b.1 + TiltedIsing.unitVec b.2) b'.1)) := by
  have h := TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσ
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The torus phase-tree theorem, including the no-bubble consequence that the full
disagreement surface is edge-connected (Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_torus_noBubble (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).IsTree ∧
    Finite (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)) ∧
    (∀ b b' : Bond,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
      (σ b.1 = σ b'.1 →
        TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
          TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
            (b.1 + TiltedIsing.unitVec b.2) (b'.1 + TiltedIsing.unitVec b'.2)) ∧
      (σ b.1 ≠ σ b'.1 →
        TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
            (b.1 + TiltedIsing.unitVec b.2) b'.1)) ∧
    (TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ →
      ∀ b b' : Bond,
        σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
        σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') := by
  have h := TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσ
  refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro hBubble b b' hb hb'
  have hpair :
      (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
        TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
          (b.1 + TiltedIsing.unitVec b.2) (b'.1 + TiltedIsing.unitVec b'.2)) ∨
      (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ b.1
          (b'.1 + TiltedIsing.unitVec b'.2) ∧
        TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
          (b.1 + TiltedIsing.unitVec b.2) b'.1) := by
    by_cases hs : σ b.1 = σ b'.1
    · left
      have hends : σ (b.1 + TiltedIsing.unitVec b.2) =
          σ (b'.1 + TiltedIsing.unitVec b'.2) := by
        calc
          σ (b.1 + TiltedIsing.unitVec b.2) = !σ b.1 :=
            bool_other_eq_not hb
          _ = !σ b'.1 := by rw [hs]
          _ = σ (b'.1 + TiltedIsing.unitVec b'.2) :=
            (bool_other_eq_not hb').symm
      exact ⟨sameSpin_component_of_equal_spins n Θ₁ Θ₂ M σ hσ hBubble hs,
        sameSpin_component_of_equal_spins n Θ₁ Θ₂ M σ hσ hBubble hends⟩
    · right
      have hcross₁ : σ b.1 = σ (b'.1 + TiltedIsing.unitVec b'.2) := by
        calc
          σ b.1 = !!σ b.1 := by simp
          _ = !σ b'.1 := by rw [bool_other_eq_not hs]
          _ = σ (b'.1 + TiltedIsing.unitVec b'.2) :=
            (bool_other_eq_not hb').symm
      have hcross₂ : σ (b.1 + TiltedIsing.unitVec b.2) = σ b'.1 := by
        calc
          σ (b.1 + TiltedIsing.unitVec b.2) = !σ b.1 :=
            bool_other_eq_not hb
          _ = σ b'.1 := by
            have hf := bool_other_eq_not hs
            rw [hf]
      exact ⟨sameSpin_component_of_equal_spins n Θ₁ Θ₂ M σ hσ hBubble hcross₁,
        sameSpin_component_of_equal_spins n Θ₁ Θ₂ M σ hσ hBubble hcross₂⟩
  exact h.2.2.2.2.2.1 b b' hb hb' hpair

end TiltedIsing.Impl.Tetris

end
