-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMarkedInputFamily

/-! # The fixed-label SOS six-class family

§4 [`sec:model-grassmann`]. The earlier `sosMarkedWitnessFamily` is a useful
orientation-unrestricted envelope. The source family additionally fixes the
orientation of each of the six direction/orientation slots. This definition
retains that equality explicitly; it is not asserted to equal the envelope.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- `thm:history-rg-input#six-class-family`, §4 [`sec:model-grassmann`]. The single
constant is `sosMarkedWitnessConstant`, chosen before all temperature and
period data. The slots are the fixed six distinct direction/orientation
pairs `sixTubeClassPair`; their exceptional orientations are their second
coordinates. Presentations are existential, so a pattern is counted once. -/
def sosMarkedInput_sixClassFamily_node (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {W | historyBudget β ≤ W.card ∧
    ∃ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
        (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
        (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) W.card root),
      p.tiles = W ∧ p.orientations = fun j => (sixTubeClassPair j).2}

/-- The exact fixed-label family lies in the earlier geometric envelope.
This transfers entropy and fatness upper bounds without discarding labels
in the source family's definition. -/
theorem sosMarkedInput_sixClassFamily_subset_envelope (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂ ⊆ sosMarkedWitnessFamily β n Θ₁ Θ₂ := by
  rintro W ⟨hsize, root, p, hp, _⟩
  exact ⟨hsize, root, p, hp⟩

/-- Fixed slots give identical exceptional-orientation labels in any two
presentations, so later class unions cannot silently relabel a class. -/
theorem sosMarkedInput_sixClassFamily_labels_agree
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {W Z : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root root' : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
      (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
      (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) W.card root)
    (q : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
      (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
      (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) Z.card root')
    (hp : p.orientations = fun j => (sixTubeClassPair j).2)
    (hq : q.orientations = fun j => (sixTubeClassPair j).2) :
    p.orientations = q.orientations := hp.trans hq.symm

end
end TiltedIsing.Impl.Sos
end

/-!
## `thm:history-rg-input#six-class-family`

Lean declaration, verbatim:

```lean
def sosMarkedInput_sixClassFamily_node (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {W | historyBudget β ≤ W.card ∧
    ∃ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
        (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
        (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) W.card root),
      p.tiles = W ∧ p.orientations = fun j => (sixTubeClassPair j).2}
```

* No hypotheses: the definition applies to every displayed temperature and period datum.
* Fixed scales B,R,L and δᵍ: `historyBudget`, `historyRadius`, `historyLength`, and
  `historyThinThreshold` are the source scales.
* One fixed sufficiently enlarged constant: `sosMarkedWitnessConstant`, independent of β
  and the periods; `sosMarkedWitnessConstant_properties` proves positivity and domination
  of twelve times the source witness constant, and `..._twoFamilyBudgets` proves the two-family
  numerical budget.
* Actual connected torus patterns: the carrier is a finite unordered set of quotient lozenge
  edges. `PeriodicSixUnionPresentation` carries matching, connectedness, the ball-core tiling
  closures, the exact class/remainder union, and the actual tiling.
* At least B tiles: `historyBudget β ≤ W.card`.
* Remainder at most C*(δᵍ+L/B): the first displayed presentation budget.
* Total exceptional-orientation fraction at most C*R²/L: the second presentation budget.
* Fixed direction/orientation labels: class j is the slot `sixTubeClassPair j`, with exceptional
  orientation explicitly constrained by `p.orientations = fun j => (sixTubeClassPair j).2`.
* Every allowed presentation: `root` and `p` are existentially quantified.
* Distinct patterns counted once: the output is `Set (Finset ...)`; witnesses are not members.

The older orientation-unrestricted family is used only as an upper envelope. Containment of
actual fat coefficient patterns in this fixed-label family is proved in
`SosMarkedInputFixedFatContainment.lean` by retaining the label identity from their deterministic
six-class construction. No equality of the two families or completed canonical marked-input
theorem is claimed here.
-/
