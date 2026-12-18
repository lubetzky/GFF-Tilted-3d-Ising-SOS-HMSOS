-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MultipleSurfaces
public import TiltedIsing.Impl.Ising.PolymerTreeBudget
public import TiltedIsing.Impl.Erasure.StepsCore
public import TiltedIsing.Impl.Erasure.StepsCount
public import TiltedIsing.Impl.Models.Basic
public import TiltedIsing.Impl.Tetris.PhaseTreePlane

import Mathlib.Tactic

/-!
# The specified-pair cochain toggle

The source removes two end-separating components by adding their normalized cochains modulo two
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). This module starts with the finite-cylinder toggle
carrier: each cochain is periodic, equals `true` on the lower end, and equals `false` on the
upper end. Consequently their sum preserves the two prescribed ends.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- A normalized periodic cochain for the finite tilted cylinder
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
def IsNormalizedEndCochain (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (τ : Cube → Bool) : Prop :=
  (∀ c : Cube,
    τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
      τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
  (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c → τ c = true) ∧
  (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c → τ c = false)

@[expose] def lowerEndCube (Θ₁ Θ₂ : ℕ+) (M : ℕ) : Cube :=
  (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)

@[expose] def upperEndCube (M : ℕ) : Cube := (0, 0, (M : ℤ) + 1)

/-- The canonical cochain of a disagreement component selected by an edge on the end-to-end
phase-tree path (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def pathComponentCochain (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2)) : Cube → Bool :=
  Classical.choose
    (TiltedIsing.Impl.Tetris.phaseTree_torus_endToEndPath n Θ₁ Θ₂ M σ.1 σ.2 b hb)

/-- A component cochain whose phase-tree edge lies on the simple end path is normalized on both
ends, and its disagreement support is exactly that plaquette component. -/
theorem pathComponentCochain_spec (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2))
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M))
      (Quot.mk _ (upperEndCube M)))
    (hp : p.IsPath)
    (hedge : Sym2.mk (Quot.mk _ b.1)
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∈ p.edges) :
    IsNormalizedEndCochain n Θ₁ Θ₂ M (pathComponentCochain n Θ₁ Θ₂ M σ b hb) ∧
      (∀ b' : TiltedIsing.Impl.Tetris.Bond,
        pathComponentCochain n Θ₁ Θ₂ M σ b hb b'.1 ≠
          pathComponentCochain n Θ₁ Θ₂ M σ b hb
            (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b b') := by
  let τ := pathComponentCochain n Θ₁ Θ₂ M σ b hb
  have hspec := Classical.choose_spec
    (TiltedIsing.Impl.Tetris.phaseTree_torus_endToEndPath n Θ₁ Θ₂ M σ.1 σ.2 b hb)
  have hpathSep := hspec.1.2 p hp hedge
  have hlo : τ (lowerEndCube Θ₁ Θ₂ M) = true := hspec.1.1.2.2.1
  have hhi : τ (upperEndCube M) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro htrue
    exact hpathSep (hlo.trans htrue.symm)
  have hnormalized : IsNormalizedEndCochain n Θ₁ Θ₂ M τ := by
    refine ⟨hspec.1.1.1, ?_, ?_⟩
    · intro c hc
      have hcomp := TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ.1 σ.2 c hc
      exact (hspec.1.1.2.2.2.1 c (lowerEndCube Θ₁ Θ₂ M) hcomp).trans hlo
    · intro c hc
      have hcomp := TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ.1 σ.2 c hc
      exact (hspec.1.1.2.2.2.1 c (upperEndCube M) hcomp).trans hhi
  refine ⟨?_, ?_⟩
  · exact hnormalized
  · intro b'
    exact hspec.1.1.2.1 b'

/-- Every disagreement of a path-component cochain is an original disagreement plaquette. -/
theorem pathComponentCochain_support_subset (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2))
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M))
      (Quot.mk _ (upperEndCube M)))
    (hp : p.IsPath)
    (hedge : Sym2.mk (Quot.mk _ b.1)
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∈ p.edges) :
    TiltedIsing.Impl.Tetris.disagreementBonds
        (pathComponentCochain n Θ₁ Θ₂ M σ b hb) ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ.1 := by
  intro b' hb'
  have hcomponent := (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).2 b'
    |>.mp hb'
  exact TiltedIsing.Impl.samePlaquetteComponent_disagreement n Θ₁ Θ₂ σ.1 hb hcomponent

/-- Distinct end-path components have disjoint disagreement supports, by the edge/component
correspondence (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pathComponentCochains_disjoint_of_distinct_components
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b₁ b₂ : TiltedIsing.Impl.Tetris.Bond)
    (hb₁ : σ.1 b₁.1 ≠ σ.1 (b₁.1 + TiltedIsing.unitVec b₁.2))
    (hb₂ : σ.1 b₂.1 ≠ σ.1 (b₂.1 + TiltedIsing.unitVec b₂.2))
    (p₁ : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)) (Quot.mk _ (upperEndCube M)))
    (hp₁ : p₁.IsPath)
    (he₁ : Sym2.mk (Quot.mk _ b₁.1)
      (Quot.mk _ (b₁.1 + TiltedIsing.unitVec b₁.2)) ∈ p₁.edges)
    (p₂ : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)) (Quot.mk _ (upperEndCube M)))
    (hp₂ : p₂.IsPath)
    (he₂ : Sym2.mk (Quot.mk _ b₂.1)
      (Quot.mk _ (b₂.1 + TiltedIsing.unitVec b₂.2)) ∈ p₂.edges)
    (hdistinct : ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b₁ b₂) :
    Disjoint
      (TiltedIsing.Impl.Tetris.disagreementBonds
        (pathComponentCochain n Θ₁ Θ₂ M σ b₁ hb₁))
      (TiltedIsing.Impl.Tetris.disagreementBonds
        (pathComponentCochain n Θ₁ Θ₂ M σ b₂ hb₂)) := by
  apply Set.disjoint_left.mpr
  intro b' h₁ h₂
  have hc₁ := (pathComponentCochain_spec n Θ₁ Θ₂ M σ b₁ hb₁ p₁ hp₁ he₁).2 b' |>.mp h₁
  have hc₂ := (pathComponentCochain_spec n Θ₁ Θ₂ M σ b₂ hb₂ p₂ hp₂ he₂).2 b' |>.mp h₂
  apply hdistinct
  have hc₂' := TiltedIsing.Impl.Erasure.samePlaquetteComponent_symm n Θ₁ Θ₂ σ.1 hc₂
  change Relation.ReflTransGen _ b₁ b₂
  exact Relation.ReflTransGen.trans hc₁ hc₂'

/-- Add a specified pair of cochains to a binary configuration modulo two
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
@[expose] def specifiedPairToggle (σ τ₁ τ₂ : Cube → Bool) : Cube → Bool :=
  fun c => σ c ^^ τ₁ c ^^ τ₂ c

/-- Proposition-level exclusive-or, used to describe disagreement sets under an XOR toggle. -/
def XorProp (P Q : Prop) : Prop := (P ∧ ¬ Q) ∨ (¬ P ∧ Q)

/-- Toggling a fixed specified pair twice returns the original binary configuration. -/
theorem specifiedPairToggle_involutive (σ τ₁ τ₂ : Cube → Bool) :
    specifiedPairToggle (specifiedPairToggle σ τ₁ τ₂) τ₁ τ₂ = σ := by
  funext c
  cases hσ : σ c <;> cases h₁ : τ₁ c <;> cases h₂ : τ₂ c <;>
    simp [specifiedPairToggle, hσ, h₁, h₂]

/-- For a fixed specified pair, the toggle is injective because it is an involution. -/
theorem specifiedPairToggle_injective (τ₁ τ₂ : Cube → Bool) :
    Function.Injective (fun σ : Cube → Bool => specifiedPairToggle σ τ₁ τ₂) := by
  intro σ ρ h
  have h' := congrArg (fun x => specifiedPairToggle x τ₁ τ₂) h
  rw [specifiedPairToggle_involutive, specifiedPairToggle_involutive] at h'
  exact h'

/-- The specified-pair toggle preserves the finite-cylinder boundary conditions
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem specifiedPairToggle_mem_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (τ₁ τ₂ : Cube → Bool)
    (hτ₁ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₁)
    (hτ₂ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₂) :
    specifiedPairToggle σ τ₁ τ₂ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  rcases hσ with ⟨hperiod, hbottom, htop⟩
  rcases hτ₁ with ⟨hperiod₁, hbottom₁, htop₁⟩
  rcases hτ₂ with ⟨hperiod₂, hbottom₂, htop₂⟩
  change
    (∀ c : Cube,
      specifiedPairToggle σ τ₁ τ₂
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        specifiedPairToggle σ τ₁ τ₂ c ∧
      specifiedPairToggle σ τ₁ τ₂
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        specifiedPairToggle σ τ₁ τ₂ c) ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      specifiedPairToggle σ τ₁ τ₂ c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      specifiedPairToggle σ τ₁ τ₂ c = false)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · simp only [specifiedPairToggle, hperiod c, hperiod₁ c, hperiod₂ c]
    · simp only [specifiedPairToggle, hperiod c, hperiod₁ c, hperiod₂ c]
  · intro c hc
    simp [specifiedPairToggle, hbottom c hc, hbottom₁ c hc, hbottom₂ c hc]
  · intro c hc
    simp [specifiedPairToggle, htop c hc, htop₁ c hc, htop₂ c hc]

/-- A bond disagrees after a pair toggle exactly when its old disagreement bit is toggled by
the two cochain disagreement bits (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem specifiedPairToggle_disagreement_iff (σ τ₁ τ₂ : Cube → Bool)
    (b : TiltedIsing.Impl.Tetris.Bond) :
    b ∈ TiltedIsing.Impl.Tetris.disagreementBonds (specifiedPairToggle σ τ₁ τ₂) ↔
      XorProp (XorProp
        (b ∈ TiltedIsing.Impl.Tetris.disagreementBonds σ)
        (b ∈ TiltedIsing.Impl.Tetris.disagreementBonds τ₁))
        (b ∈ TiltedIsing.Impl.Tetris.disagreementBonds τ₂) := by
  rcases b with ⟨c, i⟩
  let d := c + TiltedIsing.unitVec i
  change
    specifiedPairToggle σ τ₁ τ₂ c ≠ specifiedPairToggle σ τ₁ τ₂ d ↔
      XorProp (XorProp (σ c ≠ σ d) (τ₁ c ≠ τ₁ d)) (τ₂ c ≠ τ₂ d)
  cases hσc : σ c <;> cases hσd : σ d <;>
    cases h₁c : τ₁ c <;> cases h₁d : τ₁ d <;>
      cases h₂c : τ₂ c <;> cases h₂d : τ₂ d <;>
        simp [specifiedPairToggle, XorProp, d, hσc, hσd, h₁c, h₁d, h₂c, h₂d]

/-- The pair toggle removes exactly two disjoint disagreement supports already present in the
configuration (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem specifiedPairToggle_disagreements_remove
    (σ τ₁ τ₂ : Cube → Bool)
    (h₁ : TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ)
    (h₂ : TiltedIsing.Impl.Tetris.disagreementBonds τ₂ ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ)
    (hdisj : Disjoint (TiltedIsing.Impl.Tetris.disagreementBonds τ₁)
      (TiltedIsing.Impl.Tetris.disagreementBonds τ₂)) :
    TiltedIsing.Impl.Tetris.disagreementBonds (specifiedPairToggle σ τ₁ τ₂) =
      TiltedIsing.Impl.Tetris.disagreementBonds σ \
        (TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ∪
          TiltedIsing.Impl.Tetris.disagreementBonds τ₂) := by
  ext b
  have htoggle := specifiedPairToggle_disagreement_iff σ τ₁ τ₂ b
  change b ∈ TiltedIsing.Impl.Tetris.disagreementBonds (specifiedPairToggle σ τ₁ τ₂) ↔
      (b ∈ TiltedIsing.Impl.Tetris.disagreementBonds σ ∧
        b ∉ (TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ∪
          TiltedIsing.Impl.Tetris.disagreementBonds τ₂))
  rw [htoggle]
  by_cases ha : b ∈ TiltedIsing.Impl.Tetris.disagreementBonds τ₁
  · by_cases hb : b ∈ TiltedIsing.Impl.Tetris.disagreementBonds τ₂
    · exact (Set.disjoint_left.mp hdisj ha hb).elim
    · have hσb := h₁ ha
      simp [XorProp, ha, hb, hσb]
  · by_cases hb : b ∈ TiltedIsing.Impl.Tetris.disagreementBonds τ₂
    · have hσb := h₂ hb
      simp [XorProp, ha, hb, hσb]
    · by_cases hσb : b ∈ TiltedIsing.Impl.Tetris.disagreementBonds σ
      · simp [XorProp, ha, hb, hσb]
      · simp [XorProp, ha, hb, hσb]

/-- Disagreeing bonds in the fundamental horizontal period cell (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
def isingCellDisagreements (n : ℕ+) (σ : Cube → Bool) :
    Set TiltedIsing.Impl.Tetris.Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
      b ∈ TiltedIsing.Impl.Tetris.disagreementBonds σ}

/-- The fixed-pair toggle lowers the source energy by exactly the two component areas, provided
the two cochain supports are disjoint subsets of the original disagreement set. The phase-tree
cut argument supplies these support conditions for distinct end-separating components
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem specifiedPairToggle_energy_drop_of_disjoint_supports
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ τ₁ τ₂ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hτ₁ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₁)
    (hτ₂ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₂)
    (h₁ : TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ)
    (h₂ : TiltedIsing.Impl.Tetris.disagreementBonds τ₂ ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ)
    (hdisj : Disjoint (TiltedIsing.Impl.Tetris.disagreementBonds τ₁)
      (TiltedIsing.Impl.Tetris.disagreementBonds τ₂)) :
    TiltedIsing.isingEnergy n σ =
      TiltedIsing.isingEnergy n (specifiedPairToggle σ τ₁ τ₂) +
        TiltedIsing.isingEnergy n τ₁ + TiltedIsing.isingEnergy n τ₂ := by
  let σ' := specifiedPairToggle σ τ₁ τ₂
  have hσ' : σ' ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    specifiedPairToggle_mem_tiltedConfigs n Θ₁ Θ₂ M σ hσ τ₁ τ₂ hτ₁ hτ₂
  let S := isingCellDisagreements n σ
  let A := isingCellDisagreements n τ₁
  let B := isingCellDisagreements n τ₂
  let T := isingCellDisagreements n σ'
  have hremove : T = S \ (A ∪ B) := by
    ext b
    simp only [T, S, A, B, isingCellDisagreements, Set.mem_setOf_eq,
      Set.mem_sdiff, Set.mem_union]
    rw [specifiedPairToggle_disagreements_remove σ τ₁ τ₂ h₁ h₂ hdisj]
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  have hSfin : S.Finite := by
    change {p : TiltedIsing.Impl.Tetris.Bond |
      0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧
        0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧
          σ p.1 ≠ σ (p.1 + TiltedIsing.unitVec p.2)}.Finite
    exact TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ hσ
  have hASub : A ⊆ S := by
    intro b hb
    simp only [A, S, isingCellDisagreements, Set.mem_setOf_eq] at hb ⊢
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, h₁ hb.2.2.2.2⟩
  have hBSub : B ⊆ S := by
    intro b hb
    simp only [B, S, isingCellDisagreements, Set.mem_setOf_eq] at hb ⊢
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, h₂ hb.2.2.2.2⟩
  have hAfin : A.Finite := hSfin.subset hASub
  have hBfin : B.Finite := hSfin.subset hBSub
  have hUfin : (A ∪ B).Finite := hAfin.union hBfin
  have hTfin : T.Finite := by
    rw [hremove]
    exact hSfin.sdiff
  have hUsub : A ∪ B ⊆ S := Set.union_subset hASub hBSub
  have hABdisj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro b ha hb
    exact (Set.disjoint_left.mp hdisj) ha.2.2.2.2 hb.2.2.2.2
  have hUnionFin : hUfin.toFinset = hAfin.toFinset ∪ hBfin.toFinset := by
    ext b
    simp
  have hUnionCard : (A ∪ B).ncard = A.ncard + B.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hUfin,
      Set.ncard_eq_toFinset_card _ hAfin,
      Set.ncard_eq_toFinset_card _ hBfin, hUnionFin]
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro b ha hb
      exact (Set.disjoint_left.mp hABdisj) (by simpa using ha) (by simpa using hb))]
  have hDiffFin : hTfin.toFinset = hSfin.toFinset \ hUfin.toFinset := by
    ext b
    simp [hremove]
  have hUsubFin : hUfin.toFinset ⊆ hSfin.toFinset := by
    intro b hb
    have hmem : b ∈ S := hUsub (by simpa using hb)
    simpa using hmem
  have hDiffCard : (S \ (A ∪ B)).ncard + (A ∪ B).ncard = S.ncard := by
    rw [← hremove]
    rw [Set.ncard_eq_toFinset_card _ hTfin,
      Set.ncard_eq_toFinset_card _ hUfin,
      Set.ncard_eq_toFinset_card _ hSfin, hDiffFin]
    rw [Finset.card_sdiff_of_subset hUsubFin]
    exact Nat.sub_add_cancel (Finset.card_le_card hUsubFin)
  have hCount : S.ncard = T.ncard + A.ncard + B.ncard := by
    rw [← hremove, hUnionCard] at hDiffCard
    omega
  have hEnergy : ∀ ρ : Cube → Bool,
      TiltedIsing.isingEnergy n ρ = (isingCellDisagreements n ρ).ncard := by
    intro ρ
    unfold TiltedIsing.isingEnergy isingCellDisagreements
      TiltedIsing.Impl.Tetris.disagreementBonds TiltedIsing.unitVec
    rfl
  rw [hEnergy σ, hEnergy σ', hEnergy τ₁, hEnergy τ₂]
  exact hCount

/-- Two distinct end-path component cochains toggle a configuration without changing its boundary
conditions, and the per-cell Ising energy drops by the sum of their cochain areas
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem endPathPairToggle_energy_drop
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b₁ b₂ : TiltedIsing.Impl.Tetris.Bond)
    (hb₁ : σ.1 b₁.1 ≠ σ.1 (b₁.1 + TiltedIsing.unitVec b₁.2))
    (hb₂ : σ.1 b₂.1 ≠ σ.1 (b₂.1 + TiltedIsing.unitVec b₂.2))
    (p₁ : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)) (Quot.mk _ (upperEndCube M)))
    (hp₁ : p₁.IsPath)
    (he₁ : Sym2.mk (Quot.mk _ b₁.1)
      (Quot.mk _ (b₁.1 + TiltedIsing.unitVec b₁.2)) ∈ p₁.edges)
    (p₂ : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)) (Quot.mk _ (upperEndCube M)))
    (hp₂ : p₂.IsPath)
    (he₂ : Sym2.mk (Quot.mk _ b₂.1)
      (Quot.mk _ (b₂.1 + TiltedIsing.unitVec b₂.2)) ∈ p₂.edges)
    (hdistinct : ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b₁ b₂) :
    TiltedIsing.isingEnergy n σ.1 =
      TiltedIsing.isingEnergy n
        (specifiedPairToggle σ.1
          (pathComponentCochain n Θ₁ Θ₂ M σ b₁ hb₁)
          (pathComponentCochain n Θ₁ Θ₂ M σ b₂ hb₂)) +
        TiltedIsing.isingEnergy n (pathComponentCochain n Θ₁ Θ₂ M σ b₁ hb₁) +
        TiltedIsing.isingEnergy n (pathComponentCochain n Θ₁ Θ₂ M σ b₂ hb₂) := by
  let τ₁ := pathComponentCochain n Θ₁ Θ₂ M σ b₁ hb₁
  let τ₂ := pathComponentCochain n Θ₁ Θ₂ M σ b₂ hb₂
  have hspec₁ := pathComponentCochain_spec n Θ₁ Θ₂ M σ b₁ hb₁ p₁ hp₁ he₁
  have hspec₂ := pathComponentCochain_spec n Θ₁ Θ₂ M σ b₂ hb₂ p₂ hp₂ he₂
  have hsubset₁ := pathComponentCochain_support_subset n Θ₁ Θ₂ M σ b₁ hb₁ p₁ hp₁ he₁
  have hsubset₂ := pathComponentCochain_support_subset n Θ₁ Θ₂ M σ b₂ hb₂ p₂ hp₂ he₂
  have hdisj := pathComponentCochains_disjoint_of_distinct_components
    n Θ₁ Θ₂ M σ b₁ b₂ hb₁ hb₂ p₁ hp₁ he₁ p₂ hp₂ he₂ hdistinct
  change TiltedIsing.isingEnergy n σ.1 =
    TiltedIsing.isingEnergy n (specifiedPairToggle σ.1 τ₁ τ₂) +
      TiltedIsing.isingEnergy n τ₁ + TiltedIsing.isingEnergy n τ₂
  exact specifiedPairToggle_energy_drop_of_disjoint_supports n Θ₁ Θ₂ M
    σ.1 τ₁ τ₂ σ.2 hspec₁.1 hspec₂.1 hsubset₁ hsubset₂ hdisj

/-- Finite-volume Peierls estimate for an injective energy-lowering map. This is the counting
step used after fixing two components in the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]. -/
theorem finitePeierlsWeightBound {α : Type*} [Fintype α] [DecidableEq α]
    (E : α → ℝ) (A : Finset α) (f : α → α) (d β : ℝ)
    (hβ : 0 ≤ β)
    (hdrop : ∀ x ∈ A, E x ≥ E (f x) + d)
    (hinj : Function.Injective f) :
    (∑ x ∈ A, Real.exp (-β * E x)) ≤
      Real.exp (-β * d) * ∑ x, Real.exp (-β * E x) := by
  have hterm : ∀ x ∈ A,
      Real.exp (-β * E x) ≤ Real.exp (-β * d) * Real.exp (-β * E (f x)) := by
    intro x hx
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      -β * E x ≤ -β * (E (f x) + d) :=
        mul_le_mul_of_nonpos_left (hdrop x hx) (by linarith)
      _ = -β * d + -β * E (f x) := by ring
  have hmap : (∑ x ∈ A, Real.exp (-β * E (f x))) =
      ∑ y ∈ A.image f, Real.exp (-β * E y) := by
    apply Finset.sum_bij (fun x _ => f x)
    · intro x hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · intro x hx y hy hxy
      exact hinj hxy
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx, hxy⟩
    · intro x hx
      rfl
  have hImage : (∑ y ∈ A.image f, Real.exp (-β * E y)) ≤
      ∑ y, Real.exp (-β * E y) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro y hy _
    exact (Real.exp_pos _).le
  calc
    (∑ x ∈ A, Real.exp (-β * E x)) ≤
        ∑ x ∈ A, Real.exp (-β * d) * Real.exp (-β * E (f x)) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hterm x hx
    _ = Real.exp (-β * d) * ∑ x ∈ A, Real.exp (-β * E (f x)) := by
          rw [Finset.mul_sum]
    _ = Real.exp (-β * d) * ∑ y ∈ A.image f, Real.exp (-β * E y) := by rw [hmap]
    _ ≤ Real.exp (-β * d) * ∑ y, Real.exp (-β * E y) :=
      mul_le_mul_of_nonneg_left hImage (Real.exp_pos _).le

abbrev PairRemovalConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}

/-- The unnormalized Gibbs weight of configurations containing both fixed disagreement
supports (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def specifiedPairOccurrenceWeight
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) (τ₁ τ₂ : Cube → Bool) : ℝ := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ ∈ Finset.univ.filter (fun σ : PairRemovalConfig n Θ₁ Θ₂ M =>
      TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ⊆
          TiltedIsing.Impl.Tetris.disagreementBonds σ.1 ∧
        TiltedIsing.Impl.Tetris.disagreementBonds τ₂ ⊆
          TiltedIsing.Impl.Tetris.disagreementBonds σ.1),
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))

/-- The finite-cylinder Ising partition function (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def pairRemovalPartitionFunction
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ : PairRemovalConfig n Θ₁ Θ₂ M,
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))

/- A fixed normalized pair of disjoint cochains has the Peierls weight bound from
the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]. The event says that both fixed disagreement supports
occur in the configuration; the source applies this to a specified pair of distinct separating
components. -/
theorem specifiedPair_occurrence_weight_bound
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (τ₁ τ₂ : Cube → Bool)
    (hτ₁ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₁)
    (hτ₂ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₂)
    (hdisj : Disjoint (TiltedIsing.Impl.Tetris.disagreementBonds τ₁)
      (TiltedIsing.Impl.Tetris.disagreementBonds τ₂))
    (hβ : 0 ≤ β) :
    specifiedPairOccurrenceWeight n Θ₁ Θ₂ M β τ₁ τ₂ ≤
      Real.exp (-β * ((TiltedIsing.isingEnergy n τ₁ : ℝ) +
        (TiltedIsing.isingEnergy n τ₂ : ℝ))) *
        pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
  classical
  let α := PairRemovalConfig n Θ₁ Θ₂ M
  letI : Fintype α := (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  let E : α → ℝ := fun σ => (TiltedIsing.isingEnergy n σ.1 : ℝ)
  let f : α → α := fun σ =>
    ⟨specifiedPairToggle σ.1 τ₁ τ₂,
      specifiedPairToggle_mem_tiltedConfigs n Θ₁ Θ₂ M σ.1 σ.2 τ₁ τ₂ hτ₁ hτ₂⟩
  let A : Finset α := Finset.univ.filter fun σ =>
    TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ⊆
        TiltedIsing.Impl.Tetris.disagreementBonds σ.1 ∧
      TiltedIsing.Impl.Tetris.disagreementBonds τ₂ ⊆
        TiltedIsing.Impl.Tetris.disagreementBonds σ.1
  have hdrop : ∀ σ ∈ A,
      E σ ≥ E (f σ) + ((TiltedIsing.isingEnergy n τ₁ : ℝ) +
          (TiltedIsing.isingEnergy n τ₂ : ℝ)) := by
    intro σ hσ
    have hocc :
        TiltedIsing.Impl.Tetris.disagreementBonds τ₁ ⊆
            TiltedIsing.Impl.Tetris.disagreementBonds σ.1 ∧
          TiltedIsing.Impl.Tetris.disagreementBonds τ₂ ⊆
            TiltedIsing.Impl.Tetris.disagreementBonds σ.1 := by
      simpa [A] using hσ
    have henergy := specifiedPairToggle_energy_drop_of_disjoint_supports
      n Θ₁ Θ₂ M σ.1 τ₁ τ₂ σ.2 hτ₁ hτ₂ hocc.1 hocc.2 hdisj
    have henergyR : E σ = E (f σ) +
        ((TiltedIsing.isingEnergy n τ₁ : ℝ) +
          (TiltedIsing.isingEnergy n τ₂ : ℝ)) := by
      dsimp [E, f]
      have henergyR' :
          (TiltedIsing.isingEnergy n σ.1 : ℝ) =
            (TiltedIsing.isingEnergy n
                (specifiedPairToggle σ.1 τ₁ τ₂) : ℝ) +
              (TiltedIsing.isingEnergy n τ₁ : ℝ) +
                (TiltedIsing.isingEnergy n τ₂ : ℝ) := by
        exact_mod_cast henergy
      calc
        (TiltedIsing.isingEnergy n σ.1 : ℝ) =
            (TiltedIsing.isingEnergy n
                (specifiedPairToggle σ.1 τ₁ τ₂) : ℝ) +
              (TiltedIsing.isingEnergy n τ₁ : ℝ) +
                (TiltedIsing.isingEnergy n τ₂ : ℝ) := henergyR'
        _ = (TiltedIsing.isingEnergy n
                (specifiedPairToggle σ.1 τ₁ τ₂) : ℝ) +
              ((TiltedIsing.isingEnergy n τ₁ : ℝ) +
                (TiltedIsing.isingEnergy n τ₂ : ℝ)) := by ring
    exact henergyR.symm.le
  have hinj : Function.Injective f := by
    intro σ ρ h
    apply Subtype.ext
    exact specifiedPairToggle_injective τ₁ τ₂ (congrArg Subtype.val h)
  have hbound := finitePeierlsWeightBound E A f
    ((TiltedIsing.isingEnergy n τ₁ : ℝ) +
      (TiltedIsing.isingEnergy n τ₂ : ℝ)) β hβ hdrop hinj
  simpa [specifiedPairOccurrenceWeight, pairRemovalPartitionFunction, A, E] using hbound

/-- The finite-cylinder Gibbs probability of two fixed disjoint normalized disagreement supports
is at most their joint Peierls factor (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem specifiedPair_occurrence_probability_bound
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (τ₁ τ₂ : Cube → Bool)
    (hτ₁ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₁)
    (hτ₂ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ₂)
    (hdisj : Disjoint (TiltedIsing.Impl.Tetris.disagreementBonds τ₁)
      (TiltedIsing.Impl.Tetris.disagreementBonds τ₂))
    (hβ : 0 ≤ β) :
    specifiedPairOccurrenceWeight n Θ₁ Θ₂ M β τ₁ τ₂ /
        pairRemovalPartitionFunction n Θ₁ Θ₂ M β ≤
      Real.exp (-β * ((TiltedIsing.isingEnergy n τ₁ : ℝ) +
        (TiltedIsing.isingEnergy n τ₂ : ℝ))) := by
  have hZ : 0 < pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    classical
    letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
      (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
    obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
    let s : PairRemovalConfig n Θ₁ Θ₂ M := ⟨σ, hσ⟩
    unfold pairRemovalPartitionFunction
    apply Finset.sum_pos
    · intro x hx
      exact Real.exp_pos _
    · exact ⟨s, Finset.mem_univ _⟩
  have hweight := specifiedPair_occurrence_weight_bound
    n Θ₁ Θ₂ M β τ₁ τ₂ hτ₁ hτ₂ hdisj hβ
  apply (div_le_iff₀ hZ).2
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hweight

/-- A cochain's disagreement plaquettes in one fundamental cell, viewed in the finite-period
plaquette quotient (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def pairRemovalPlaquetteSupport
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M) :
    Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) := by
  classical
  have hfin : (isingCellDisagreements n σ.1).Finite :=
    TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1 σ.2
  exact hfin.toFinset.image
    (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂))

private theorem cellPlaquetteQuotient_injective
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    {b b' : TiltedIsing.Impl.Tetris.Bond}
    (hb : b ∈ isingCellDisagreements n σ)
    (hb' : b' ∈ isingCellDisagreements n σ)
    (hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') : b = b' := by
  rcases b with ⟨c, i⟩
  rcases b' with ⟨c', i'⟩
  simp only [isingCellDisagreements, Set.mem_setOf_eq] at hb hb'
  rcases Quotient.exact hquot with ⟨δ, hδ, htrans⟩
  rcases hδ with ⟨u, v, hδ⟩
  rcases hb with ⟨hx0, hxn, hy0, hyn, _⟩
  rcases hb' with ⟨hx0', hxn', hy0', hyn', _⟩
  change (c, i) = (c' + δ, i') at htrans
  have hcx : c.1 = c'.1 + u * ((n : ℕ) : ℤ) := by
    have h := congrArg (fun b : TiltedIsing.Impl.Tetris.Bond => b.1.1) htrans
    simpa [hδ] using h
  have hcy : c.2.1 = c'.2.1 + v * ((n : ℕ) : ℤ) := by
    have h := congrArg (fun b : TiltedIsing.Impl.Tetris.Bond => b.1.2.1) htrans
    simpa [hδ] using h
  have hn : 0 < ((n : ℕ) : ℤ) := Int.natCast_pos.mpr n.pos
  have hu : u = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmul : u * ((n : ℕ) : ℤ) ≤ -((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show -u - 1 ≥ 0 by omega)) hn.le]
      rw [hcx] at hx0
      nlinarith
    · have hmul : ((n : ℕ) : ℤ) ≤ u * ((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show u - 1 ≥ 0 by omega)) hn.le]
      rw [hcx] at hxn
      nlinarith
  have hv : v = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmul : v * ((n : ℕ) : ℤ) ≤ -((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show -v - 1 ≥ 0 by omega)) hn.le]
      rw [hcy] at hy0
      nlinarith
    · have hmul : ((n : ℕ) : ℤ) ≤ v * ((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show v - 1 ≥ 0 by omega)) hn.le]
      rw [hcy] at hyn
      nlinarith
  subst u
  subst v
  have hzero : δ = (0, 0, 0) := by
    rw [hδ]
    simp
  subst δ
  simp [Prod.add_def] at htrans
  exact Prod.ext htrans.1 htrans.2

/-- The size of the quotient support is exactly the source's per-period-cell surface area
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalPlaquetteSupport_card
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : PairRemovalConfig n Θ₁ Θ₂ M) :
    (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card =
      TiltedIsing.isingEnergy n σ.1 := by
  classical
  have hfin : (isingCellDisagreements n σ.1).Finite := by
    exact TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1 σ.2
  have hinj : Set.InjOn (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂))
      (isingCellDisagreements n σ.1) := by
    intro b hb b' hb' h
    exact cellPlaquetteQuotient_injective n Θ₁ Θ₂ σ.1 hb hb' h
  have hinj' : Set.InjOn (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂))
      (hfin.toFinset : Set TiltedIsing.Impl.Tetris.Bond) := by
    intro b hb b' hb' h
    exact hinj (hfin.mem_toFinset.mp hb) (hfin.mem_toFinset.mp hb') h
  have hcard :
      (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card =
        (isingCellDisagreements n σ.1).ncard := by
    rw [pairRemovalPlaquetteSupport, Finset.card_image_iff.mpr hinj']
    exact (Set.ncard_eq_toFinset_card _ hfin).symm
  have henergy : TiltedIsing.isingEnergy n σ.1 =
      (isingCellDisagreements n σ.1).ncard := by
    unfold TiltedIsing.isingEnergy isingCellDisagreements
      TiltedIsing.Impl.Tetris.disagreementBonds TiltedIsing.unitVec
    rfl
  exact hcard.trans henergy.symm

/-- Membership in the quotient support is witnessed by the canonical fundamental-cell bond. -/
theorem mem_pairRemovalPlaquetteSupport_iff
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : PairRemovalConfig n Θ₁ Θ₂ M)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    q ∈ pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ ↔
      ∃ b ∈ isingCellDisagreements n σ.1,
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q := by
  classical
  have hfin : (isingCellDisagreements n σ.1).Finite :=
    TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1 σ.2
  rw [pairRemovalPlaquetteSupport, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hfin.mem_toFinset.mp hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hfin.mem_toFinset.mpr hb, rfl⟩

/-- Periodicity lets every disagreement plaquette be represented in the horizontal fundamental
cell (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalPlaquetteSupport_complete
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ : Cube → Bool) (hτ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2)) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
      pairRemovalPlaquetteSupport n Θ₁ Θ₂ M ⟨τ, hτ⟩ := by
  rcases b with ⟨c, i⟩
  obtain ⟨d, hperiod, hx0, hxn, hy0, hyn⟩ :=
    TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ c
  have hτconfig : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := hτ
  have hτstart : τ c = τ d :=
    TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M τ hτconfig hperiod
  have hperiodEnd : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (d + TiltedIsing.unitVec i - (c + TiltedIsing.unitVec i)) := by
    have hcoord : d + TiltedIsing.unitVec i - (c + TiltedIsing.unitVec i) = d - c := by
      abel
    rw [hcoord]
    exact hperiod
  have hτend : τ (c + TiltedIsing.unitVec i) =
      τ (d + TiltedIsing.unitVec i) :=
    TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M τ hτconfig hperiodEnd
  have hb' : τ d ≠ τ (d + TiltedIsing.unitVec i) := by
    rw [← hτstart, ← hτend]
    exact hb
  let b' : TiltedIsing.Impl.Tetris.Bond := (d, i)
  have hcell : b' ∈ isingCellDisagreements n τ := by
    change 0 ≤ d.1 ∧ d.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ d.2.1 ∧
      d.2.1 < ((n : ℕ) : ℤ) ∧ (d, i) ∈
        TiltedIsing.Impl.Tetris.disagreementBonds τ
    refine ⟨hx0, hxn, hy0, hyn, ?_⟩
    change τ d ≠ τ (d + TiltedIsing.unitVec i)
    exact hb'
  have hshift : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (c - d) := by
    have hcoord : c - d = -(d - c) := by abel
    rw [hcoord]
    exact TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hperiod
  have hrel : PeriodEquivalentPlaquette n Θ₁ Θ₂ (c, i) b' := by
    refine ⟨c - d, hshift, ?_⟩
    change (c, i) = (d + (c - d), i)
    congr 1
    abel
  have hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c, i) =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' := Quotient.sound hrel
  apply (mem_pairRemovalPlaquetteSupport_iff n Θ₁ Θ₂ M ⟨τ, hτ⟩ _).2
  exact ⟨b', hcell, hquot.symm⟩

private theorem samePlaquetteComponent_trans_pairRemoval
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    {b₀ b₁ b₂ : TiltedIsing.Impl.Tetris.Bond}
    (h₁ : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₀ b₁)
    (h₂ : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₁ b₂) :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₀ b₂ := by
  change Relation.ReflTransGen _ b₀ b₁ at h₁
  change Relation.ReflTransGen _ b₁ b₂ at h₂
  change Relation.ReflTransGen _ b₀ b₂
  exact Relation.ReflTransGen.trans h₁ h₂

private theorem cylinderPlaquette_induced_reachable_of_samePlaquetteComponent
    (n Θ₁ Θ₂ : ℕ+) (σ τ : Cube → Bool)
    (S : Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂))
    (b₀ : TiltedIsing.Impl.Tetris.Bond)
    (hspec : ∀ b : TiltedIsing.Impl.Tetris.Bond,
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₀ b)
    (hS : ∀ b : TiltedIsing.Impl.Tetris.Bond,
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) →
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈ S)
    {b b' : TiltedIsing.Impl.Tetris.Bond}
    (hbase : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₀ b)
    (hcomp : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') :
    ((cylinderPlaquetteGraph n Θ₁ Θ₂).induce (S : Set _)).Reachable
      ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b,
        hS b (hspec b |>.2 hbase)⟩
      ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b',
        hS b' (hspec b' |>.2
          (samePlaquetteComponent_trans_pairRemoval n Θ₁ Θ₂ σ hbase hcomp))⟩ := by
  classical
  induction hcomp with
  | refl =>
      exact SimpleGraph.Reachable.rfl
  | @tail a a' hprev hstep ih =>
      let htoA : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₀ a :=
        samePlaquetteComponent_trans_pairRemoval n Θ₁ Θ₂ σ hbase hprev
      let htoA' : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b₀ a' :=
        samePlaquetteComponent_trans_pairRemoval n Θ₁ Θ₂ σ hbase
          (Relation.ReflTransGen.tail hprev hstep)
      have haS : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a ∈ S :=
        hS a (hspec a |>.2 htoA)
      have ha'S : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a' ∈ S :=
        hS a' (hspec a' |>.2 htoA')
      have hleft := ih
      have hstepReach :
          ((cylinderPlaquetteGraph n Θ₁ Θ₂).induce (S : Set _)).Reachable
            ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a, haS⟩
            ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a', ha'S⟩ := by
        rcases hstep with ⟨_, _, hadj | ⟨hdir, hperiod⟩⟩
        · have hquot : CylinderPlaquetteAdjacent n Θ₁ Θ₂
              (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a)
              (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a') :=
            ⟨a, a', rfl, rfl, hadj⟩
          by_cases hclass : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a =
              Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a'
          · have hsub :
                (⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a, haS⟩ :
                    {q // q ∈ S}) = ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a', ha'S⟩ :=
              Subtype.ext hclass
            rw [hsub]
          · have hadjQ : (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj
                (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a)
                (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a') := by
              change _ ∧ (_ ∨ _)
              exact ⟨hclass, Or.inl hquot⟩
            have hadjSub :
                ((cylinderPlaquetteGraph n Θ₁ Θ₂).induce (S : Set _)).Adj
                  ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a, haS⟩
                  ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a', ha'S⟩ := hadjQ
            exact hadjSub.reachable
        · have hperiod' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a.1 - a'.1) := by
            simpa only [neg_sub] using
              TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hperiod
          have htrans : a = translateBond (a.1 - a'.1) a' := by
            rcases a with ⟨c, i⟩
            rcases a' with ⟨c', i'⟩
            have hi : i = i' := hdir.symm
            have hc : c = c' + (c - c') := by
              ext <;> simp <;> abel
            exact Prod.ext hc hi
          have hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a =
              Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a' :=
            Quotient.sound ⟨a.1 - a'.1, hperiod', htrans⟩
          have hsub :
              (⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a, haS⟩ :
                  {q // q ∈ S}) = ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a', ha'S⟩ :=
            Subtype.ext hquot
          rw [hsub]
      exact hleft.trans hstepReach

/-- A path-component cochain has connected plaquette support in the quotient graph used by the
lattice-animal estimate (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pathComponentPlaquetteSupport_connected
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2))
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)) (Quot.mk _ (upperEndCube M)))
    (hp : p.IsPath)
    (hedge : Sym2.mk (Quot.mk _ b.1)
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∈ p.edges) :
    ((cylinderPlaquetteGraph n Θ₁ Θ₂).induce
      (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M
        ⟨pathComponentCochain n Θ₁ Θ₂ M σ b hb,
          (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).1⟩ :
        Set (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Connected := by
  classical
  let τ := pathComponentCochain n Θ₁ Θ₂ M σ b hb
  let hnorm := (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).1
  let hspec := (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).2
  let S := pairRemovalPlaquetteSupport n Θ₁ Θ₂ M ⟨τ, hnorm⟩
  have hτb : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := (hspec b).2
      (Relation.ReflTransGen.refl)
  have hroot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈ S :=
    pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ hnorm b hτb
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b, hroot⟩, ?_⟩
  intro q
  rcases (mem_pairRemovalPlaquetteSupport_iff n Θ₁ Θ₂ M ⟨τ, hnorm⟩ q.1).mp q.2 with
    ⟨b', hb', hq⟩
  have hτb' : τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) := by
    simpa [isingCellDisagreements, TiltedIsing.Impl.Tetris.disagreementBonds,
      TiltedIsing.unitVec] using hb'.2.2.2.2
  have hcomp : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b b' :=
    (hspec b').1 hτb'
  have hreach := cylinderPlaquette_induced_reachable_of_samePlaquetteComponent
    n Θ₁ Θ₂ σ.1 τ S b hspec
    (fun a ha => pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ hnorm a ha)
    (Relation.ReflTransGen.refl) hcomp
  have hq' : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' = q.1 := hq
  have hsub :
      (⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b',
        (pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ hnorm b' hτb')⟩ :
        {q // q ∈ S}) = q := Subtype.ext hq'
  rw [hsub] at hreach
  exact hreach

private def pairRemovalLocalPlaquetteCandidateBond (b : Bond) (j : Fin 3) (k : Fin 6) : Bond :=
  if k.val = 0 then (b.1, j)
  else if k.val = 1 then (b.1 + TiltedIsing.unitVec j, b.2)
  else if k.val = 2 then (b.1 + TiltedIsing.unitVec b.2, j)
  else if k.val = 3 then (b.1 - TiltedIsing.unitVec j, b.2)
  else if k.val = 4 then (b.1 - TiltedIsing.unitVec j, j)
  else (b.1 - TiltedIsing.unitVec j + TiltedIsing.unitVec b.2, j)

private def pairRemovalLocalPlaquetteCandidates (b : Bond) : Finset Bond :=
  Finset.univ.biUnion fun j : Fin 3 =>
    Finset.univ.image (pairRemovalLocalPlaquetteCandidateBond b j)

private theorem pairRemovalLocalPlaquetteCandidate_mem (b : Bond) (j : Fin 3) (k : Fin 6) :
    pairRemovalLocalPlaquetteCandidateBond b j k ∈ pairRemovalLocalPlaquetteCandidates b := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

private theorem pairRemovalPlaquetteAdj_mem_localCandidates {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : b' ∈ pairRemovalLocalPlaquetteCandidates b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  rcases hb with hb | hb | hb | hb
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c, i) j 0
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c, i) j 1
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c, i) j 2
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c, j) i 0
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c, j) i 2
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c, j) i 1
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c + TiltedIsing.unitVec j, i) j 3
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c + TiltedIsing.unitVec j, i) j 4
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond, add_assoc] using
        pairRemovalLocalPlaquetteCandidate_mem (c + TiltedIsing.unitVec j, i) j 5
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c + TiltedIsing.unitVec i, j) i 4
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond] using
        pairRemovalLocalPlaquetteCandidate_mem (c + TiltedIsing.unitVec i, j) i 3
    · subst b'
      simpa [pairRemovalLocalPlaquetteCandidates, pairRemovalLocalPlaquetteCandidateBond, add_comm] using
        pairRemovalLocalPlaquetteCandidate_mem (c + TiltedIsing.unitVec i, j) i 5
    · subst b'
      exact (hne rfl).elim

private theorem pairRemovalLocalPlaquetteCandidates_card_le (b : Bond) :
    (pairRemovalLocalPlaquetteCandidates b).card ≤ 18 := by
  classical
  unfold pairRemovalLocalPlaquetteCandidates
  calc
    (Finset.univ.biUnion fun j : Fin 3 =>
        Finset.univ.image (pairRemovalLocalPlaquetteCandidateBond b j)).card ≤
      ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        (Finset.univ.image (pairRemovalLocalPlaquetteCandidateBond b j)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 3)), 6 := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.card_image_le).trans_eq (by simp)
    _ = 18 := by simp

private theorem pairRemovalPlaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem pairRemovalTranslateBond_injective (δ : Cube) : Function.Injective (translateBond δ) := by
  intro b b' h
  rcases b with ⟨c, i⟩
  rcases b' with ⟨c', i'⟩
  change (c + δ, i) = (c' + δ, i') at h
  have hc : c + δ = c' + δ := congrArg Prod.fst h
  have hi : i = i' := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel hc) hi

private theorem pairRemovalTranslateBond_step (δ c : Cube) (i j : Fin 3) :
    translateBond δ (c + TiltedIsing.unitVec j, i) =
      (c + δ + TiltedIsing.unitVec j, i) := by
  apply Prod.ext
  · simp [translateBond]
    abel
  · rfl

private theorem pairRemovalTranslateBond_square_mem (δ c : Cube) (i j : Fin 3) (b : Bond)
    (h : b = (c, i) ∨ b = (c, j) ∨
      b = (c + TiltedIsing.unitVec j, i) ∨
        b = (c + TiltedIsing.unitVec i, j)) :
    translateBond δ b = (c + δ, i) ∨ translateBond δ b = (c + δ, j) ∨
      translateBond δ b = (c + δ + TiltedIsing.unitVec j, i) ∨
        translateBond δ b = (c + δ + TiltedIsing.unitVec i, j) := by
  rcases h with h | h | h | h
  · subst b
    exact Or.inl (by simp [translateBond])
  · subst b
    exact Or.inr (Or.inl (by simp [translateBond]))
  · subst b
    exact Or.inr (Or.inr (Or.inl (pairRemovalTranslateBond_step δ c i j)))
  · subst b
    exact Or.inr (Or.inr (Or.inr (pairRemovalTranslateBond_step δ c j i)))

private theorem pairRemovalPlaquetteAdj_translate (δ : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond δ b) (translateBond δ b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  refine ⟨?_, c + δ, i, j, hij, pairRemovalTranslateBond_square_mem δ c i j b hb,
    pairRemovalTranslateBond_square_mem δ c i j b' hb'⟩
  intro heq
  exact hne (pairRemovalTranslateBond_injective δ heq)

private theorem pairRemovalTranslateBond_cancel (δ : Cube) (b : Bond) :
    translateBond (-δ) (translateBond δ b) = b := by
  rcases b with ⟨c, i⟩
  apply Prod.ext
  · simp [translateBond]
  · rfl

private theorem pairRemovalCylinderPlaquetteLift_spec {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (cylinderPlaquetteLift q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

private def pairRemovalLocalNeighborSet {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂) :=
  Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) ''
    (pairRemovalLocalPlaquetteCandidates (cylinderPlaquetteLift q) : Set Bond)

private theorem pairRemovalLocalNeighborSet_finite {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (pairRemovalLocalNeighborSet q).Finite := by
  exact (Finset.finite_toSet (pairRemovalLocalPlaquetteCandidates (cylinderPlaquetteLift q))).image _

private theorem pairRemovalLocalNeighborSet_ncard_le {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (pairRemovalLocalNeighborSet q).ncard ≤ 18 := by
  unfold pairRemovalLocalNeighborSet
  calc
    (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) ''
        (pairRemovalLocalPlaquetteCandidates (cylinderPlaquetteLift q) : Set Bond)).ncard ≤
      (pairRemovalLocalPlaquetteCandidates (cylinderPlaquetteLift q) : Set Bond).ncard :=
      Set.ncard_image_le
    _ = (pairRemovalLocalPlaquetteCandidates (cylinderPlaquetteLift q)).card := by simp
    _ ≤ 18 := pairRemovalLocalPlaquetteCandidates_card_le _

private theorem pairRemovalAdjacent_mem_localNeighborSet {n Θ₁ Θ₂ : ℕ+}
    {q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂}
    (h : CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q') : q' ∈
      pairRemovalLocalNeighborSet q := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have hclass : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (cylinderPlaquetteLift q) := by
    calc
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q := hb
      _ = Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (cylinderPlaquetteLift q) :=
        (pairRemovalCylinderPlaquetteLift_spec q).symm
  rcases Quotient.exact hclass with ⟨δ, hδ, hbd⟩
  have hadj' : TiltedIsing.PlaquetteAdj (cylinderPlaquetteLift q)
      (translateBond (-δ) b') := by
    have htrans := pairRemovalPlaquetteAdj_translate (-δ) hadj
    rw [hbd, pairRemovalTranslateBond_cancel] at htrans
    exact htrans
  have hmem := pairRemovalPlaquetteAdj_mem_localCandidates hadj'
  refine ⟨translateBond (-δ) b', hmem, ?_⟩
  calc
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (translateBond (-δ) b') =
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' := by
          apply Quotient.sound
          exact ⟨-δ, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ, rfl⟩
    _ = q' := hb'

theorem pairRemovalNeighborSet_finite_card_le {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q).Finite ∧
      ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q).ncard ≤ 18 := by
  have hsub : ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q) ⊆
      pairRemovalLocalNeighborSet q := by
    intro q' hq'
    rw [SimpleGraph.mem_neighborSet] at hq'
    change q ≠ q' ∧
      (CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q' ∨
        CylinderPlaquetteAdjacent n Θ₁ Θ₂ q' q) at hq'
    rcases hq'.2 with hforward | hbackward
    · exact pairRemovalAdjacent_mem_localNeighborSet hforward
    · exact pairRemovalAdjacent_mem_localNeighborSet
        (cylinderPlaquetteAdjacent_symm n Θ₁ Θ₂ hbackward)
  constructor
  · exact (pairRemovalLocalNeighborSet_finite q).subset hsub
  · exact (Set.ncard_le_ncard hsub (pairRemovalLocalNeighborSet_finite q)).trans
      (pairRemovalLocalNeighborSet_ncard_le q)

private theorem pairRemovalTiltPlaneBounds (n Θ₁ Θ₂ : ℕ+)
    (x y : ℤ) (hx0 : 0 ≤ x) (hxn : x ≤ ((n : ℕ) : ℤ))
    (hy0 : 0 ≤ y) (hyn : y ≤ ((n : ℕ) : ℤ)) :
    0 ≤ ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ∧
    ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ≤
      2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) := by
  have hn : 0 < ((n : ℕ) : ℝ) := by positivity
  have hn1 : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hxR0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hyR0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hxR : (x : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hxn
  have hyR : (y : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hyn
  have hxhalf : (x : ℝ) + 1 / 2 ≤ 2 * ((n : ℕ) : ℝ) := by linarith
  have hyhalf : (y : ℝ) + 1 / 2 ≤ 2 * ((n : ℕ) : ℝ) := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ hn]
    have h1 := mul_le_mul_of_nonneg_left hxhalf
      (show 0 ≤ ((Θ₁ : ℕ) : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hyhalf
      (show 0 ≤ ((Θ₂ : ℕ) : ℝ) by positivity)
    nlinarith

private theorem pairRemoval_highZ_is_top
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (x y z : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ ((n : ℕ) : ℤ))
    (hy0 : 0 ≤ y) (hyn : y ≤ ((n : ℕ) : ℤ))
    (hz : cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ z) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, y, z) := by
  have htilt := pairRemovalTiltPlaneBounds n Θ₁ Θ₂ x y hx0 hxn hy0 hyn
  have hzR : (cylinderPlaquetteHeightBound Θ₁ Θ₂ M : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast hz
  have hboundR : (cylinderPlaquetteHeightBound Θ₁ Θ₂ M : ℝ) =
      (M : ℝ) + 2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2 := by
    simp [cylinderPlaquetteHeightBound]
  change (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
      (z : ℝ) + 1 / 2
  rw [hboundR] at hzR
  linarith [htilt.1]

private theorem pairRemoval_lowZ_is_bottom
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (x y z : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ ((n : ℕ) : ℤ))
    (hy0 : 0 ≤ y) (hyn : y ≤ ((n : ℕ) : ℤ))
    (hz : z ≤ -cylinderPlaquetteHeightBound Θ₁ Θ₂ M) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y, z) := by
  have htilt := pairRemovalTiltPlaneBounds n Θ₁ Θ₂ x y hx0 hxn hy0 hyn
  have hzR : (z : ℝ) ≤ -(cylinderPlaquetteHeightBound Θ₁ Θ₂ M : ℝ) := by
    exact_mod_cast hz
  have hboundR : (cylinderPlaquetteHeightBound Θ₁ Θ₂ M : ℝ) =
      (M : ℝ) + 2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2 := by
    simp [cylinderPlaquetteHeightBound]
  change (z : ℝ) + 1 / 2 < -(M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
  rw [hboundR] at hzR
  linarith [htilt.2]

/-- The fixed slabs confine each fundamental-cell disagreement bond to the finite cylinder
representative window (Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
private theorem pairRemovalDisagreement_in_cylinderWindow
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (τ : Cube → Bool)
    (hτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : b ∈ isingCellDisagreements n τ) :
    -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ b.1.2.2 ∧
      b.1.2.2 ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M := by
  rcases b with ⟨c, i⟩
  rcases hb with ⟨hx0, hxn, hy0, hyn, hdis⟩
  change τ c ≠ τ (c + TiltedIsing.unitVec i) at hdis
  have hx0' : 0 ≤ c.1 := by simpa using hx0
  have hxn' : c.1 < ((n : ℕ) : ℤ) := by simpa using hxn
  have hy0' : 0 ≤ c.2.1 := by simpa using hy0
  have hyn' : c.2.1 < ((n : ℕ) : ℤ) := by simpa using hyn
  let d := c + TiltedIsing.unitVec i
  have hxle : c.1 ≤ ((n : ℕ) : ℤ) := le_of_lt hxn'
  have hyle : c.2.1 ≤ ((n : ℕ) : ℤ) := le_of_lt hyn'
  have hux : 0 ≤ (TiltedIsing.unitVec i).1 ∧ (TiltedIsing.unitVec i).1 ≤ 1 := by
    fin_cases i <;> simp [TiltedIsing.unitVec]
  have huy : 0 ≤ (TiltedIsing.unitVec i).2.1 ∧
      (TiltedIsing.unitVec i).2.1 ≤ 1 := by
    fin_cases i <;> simp [TiltedIsing.unitVec]
  have huz : 0 ≤ (TiltedIsing.unitVec i).2.2 ∧
      (TiltedIsing.unitVec i).2.2 ≤ 1 := by
    fin_cases i <;> simp [TiltedIsing.unitVec]
  have hdx : 0 ≤ d.1 ∧ d.1 ≤ ((n : ℕ) : ℤ) := by
    change 0 ≤ c.1 + (TiltedIsing.unitVec i).1 ∧
      c.1 + (TiltedIsing.unitVec i).1 ≤ ((n : ℕ) : ℤ)
    exact ⟨by omega, by omega⟩
  have hdy : 0 ≤ d.2.1 ∧ d.2.1 ≤ ((n : ℕ) : ℤ) := by
    change 0 ≤ c.2.1 + (TiltedIsing.unitVec i).2.1 ∧
      c.2.1 + (TiltedIsing.unitVec i).2.1 ≤ ((n : ℕ) : ℤ)
    exact ⟨by omega, by omega⟩
  have hdz : c.2.2 ≤ d.2.2 ∧ d.2.2 ≤ c.2.2 + 1 := by
    change c.2.2 ≤ c.2.2 + (TiltedIsing.unitVec i).2.2 ∧
      c.2.2 + (TiltedIsing.unitVec i).2.2 ≤ c.2.2 + 1
    exact ⟨by omega, by omega⟩
  have hupper : c.2.2 ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M := by
    by_contra hn
    have hz : cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ c.2.2 := by omega
    cases hval : τ c with
    | true =>
        have htop := pairRemoval_highZ_is_top n Θ₁ Θ₂ M c.1 c.2.1 c.2.2
          hx0 hxle hy0 hyle hz
        have hfalse := hτ.2.2 c htop
        simp [hval] at hfalse
    | false =>
        have hdne : τ d ≠ false := by simpa [hval] using hdis
        have hdtrue : τ d = true := by
          cases hd : τ d with
          | false => exact (hdne hd).elim
          | true => rfl
        have hdzlarge : cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ d.2.2 := by
          omega
        have htop := pairRemoval_highZ_is_top n Θ₁ Θ₂ M d.1 d.2.1 d.2.2
          hdx.1 hdx.2 hdy.1 hdy.2 hdzlarge
        have hfalse := hτ.2.2 d htop
        simp [hdtrue] at hfalse
  have hlower : -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ c.2.2 := by
    by_contra hn
    have hz : c.2.2 ≤ -cylinderPlaquetteHeightBound Θ₁ Θ₂ M := by omega
    cases hval : τ c with
    | false =>
        have hbottom := pairRemoval_lowZ_is_bottom n Θ₁ Θ₂ M c.1 c.2.1 c.2.2
          hx0 hxle hy0 hyle hz
        have htrue := hτ.2.1 c hbottom
        simp [hval] at htrue
    | true =>
        have hdne : τ d ≠ true := by simpa [hval] using hdis
        have hdfalse : τ d = false := by
          cases hd : τ d with
          | false => rfl
          | true => exact (hdne hd).elim
        have hdzsmall : d.2.2 ≤ -cylinderPlaquetteHeightBound Θ₁ Θ₂ M := by
          omega
        have hbottom := pairRemoval_lowZ_is_bottom n Θ₁ Θ₂ M d.1 d.2.1 d.2.2
          hdx.1 hdx.2 hdy.1 hdy.2 hdzsmall
        have htrue := hτ.2.1 d hbottom
        simp [hdfalse] at htrue
  exact ⟨hlower, hupper⟩

/-- Every plaquette in a finite-cylinder cochain support belongs to the carrier used to count
connected plaquette animals (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalSupport_subset_finiteCylinder
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    q ∈ pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ →
      ∃ q' : FiniteCylinderPlaquette n Θ₁ Θ₂ M, q'.1 = q := by
  classical
  intro hq
  rcases (mem_pairRemovalPlaquetteSupport_iff n Θ₁ Θ₂ M σ q).mp hq with
    ⟨b, hb, hquot⟩
  have hwindow := pairRemovalDisagreement_in_cylinderWindow n Θ₁ Θ₂ M σ.1 σ.2 b hb
  have hrep : b ∈ cylinderPlaquetteRepresentativeSet n Θ₁ Θ₂ M := by
    change 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
      -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ b.1.2.2 ∧
        b.1.2.2 ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hwindow.1, hwindow.2⟩
  exact ⟨⟨q, ⟨b, hrep, hquot⟩⟩, rfl⟩

/-- Root vertices of the cylinder animal count, obtained by forgetting the representative proof
from the finite quotient carrier. -/
noncomputable def pairRemovalCylinderRoots (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) := by
  classical
  letI : Finite (FiniteCylinderPlaquette n Θ₁ Θ₂ M) :=
    finiteCylinderPlaquette_finite n Θ₁ Θ₂ M
  letI : Fintype (FiniteCylinderPlaquette n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.image (fun q : FiniteCylinderPlaquette n Θ₁ Θ₂ M => q.1)

/-- Connected cylinder plaquette sets of size `m` meeting the finite root carrier satisfy the
source's rooted animal bound (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemoval_connectedSetCountOnRoots (n Θ₁ Θ₂ : ℕ+) (M m : ℕ) :
    (TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots
      (cylinderPlaquetteGraph n Θ₁ Θ₂)
      (pairRemovalCylinderRoots n Θ₁ Θ₂ M) m).ncard ≤
      (pairRemovalCylinderRoots n Θ₁ Θ₂ M).card * 18 ^ (2 * (m - 1)) := by
  classical
  letI : (cylinderPlaquetteGraph n Θ₁ Θ₂).LocallyFinite := fun q => by
    letI : Finite ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q) :=
      (pairRemovalNeighborSet_finite_card_le q).1
    exact Fintype.ofFinite _
  have hdeg : ∀ q : CylinderPlaquetteQuotient n Θ₁ Θ₂,
      (cylinderPlaquetteGraph n Θ₁ Θ₂).degree q ≤ 18 := by
    intro q
    rw [← SimpleGraph.ncard_neighborSet]
    exact (pairRemovalNeighborSet_finite_card_le q).2
  exact TiltedIsing.Impl.Combinatorics.connectedSetCountOnRoots
    (cylinderPlaquetteGraph n Θ₁ Θ₂) 18 hdeg
    (pairRemovalCylinderRoots n Θ₁ Θ₂ M) m

/-- The support of a selected end-path cochain is one of the finite-root connected sets counted
by `pairRemoval_connectedSetCountOnRoots`. -/
theorem pathComponentPlaquetteSupport_mem_connectedSetFamily
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2))
    (p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1).Walk
      (Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)) (Quot.mk _ (upperEndCube M)))
    (hp : p.IsPath)
    (hedge : Sym2.mk (Quot.mk _ b.1)
      (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∈ p.edges) :
    pairRemovalPlaquetteSupport n Θ₁ Θ₂ M
        ⟨pathComponentCochain n Θ₁ Θ₂ M σ b hb,
          (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).1⟩ ∈
      TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots
        (cylinderPlaquetteGraph n Θ₁ Θ₂)
        (pairRemovalCylinderRoots n Θ₁ Θ₂ M)
        ((pairRemovalPlaquetteSupport n Θ₁ Θ₂ M
          ⟨pathComponentCochain n Θ₁ Θ₂ M σ b hb,
            (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).1⟩).card) := by
  classical
  let τ := pathComponentCochain n Θ₁ Θ₂ M σ b hb
  let hnorm := (pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).1
  let S := pairRemovalPlaquetteSupport n Θ₁ Θ₂ M ⟨τ, hnorm⟩
  have hconn := pathComponentPlaquetteSupport_connected n Θ₁ Θ₂ M σ b hb p hp hedge
  have hroot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈ S := by
    apply pairRemovalPlaquetteSupport_complete
    exact ((pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).2 b).2
      (Relation.ReflTransGen.refl)
  have hrootCarrier : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
      pairRemovalCylinderRoots n Θ₁ Θ₂ M := by
    have hcarrier : ∃ q : FiniteCylinderPlaquette n Θ₁ Θ₂ M,
        q.1 = Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b :=
      pairRemovalSupport_subset_finiteCylinder n Θ₁ Θ₂ M ⟨τ, hnorm⟩
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b)
        (pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ hnorm b
          ((pathComponentCochain_spec n Θ₁ Θ₂ M σ b hb p hp hedge).2 b |>.2
            (Relation.ReflTransGen.refl)))
    rcases hcarrier with ⟨q, hq⟩
    unfold pairRemovalCylinderRoots
    letI : Finite (FiniteCylinderPlaquette n Θ₁ Θ₂ M) :=
      finiteCylinderPlaquette_finite n Θ₁ Θ₂ M
    letI : Fintype (FiniteCylinderPlaquette n Θ₁ Θ₂ M) := Fintype.ofFinite _
    apply Finset.mem_image.mpr
    exact ⟨q, Finset.mem_univ _, hq⟩
  change S ∈ TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots
    (cylinderPlaquetteGraph n Θ₁ Θ₂)
    (pairRemovalCylinderRoots n Θ₁ Θ₂ M) S.card
  refine ⟨rfl, hconn, ?_⟩
  exact ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b, hrootCarrier, hroot⟩

end TiltedIsing.Impl.Ising

end
