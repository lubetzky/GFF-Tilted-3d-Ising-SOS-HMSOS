-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PhaseTreePlane
public import TiltedIsing.Impl.Lozenge.TorusSurface

/-!
# Phase trees on matching-period covers

The auxiliary cover in the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], has period lattice
`Γ_M = range (matchingPeriodHom M)` and two diagonal ends.  This module records the
phase-tree argument on that cover.  The plane phase graph theorem is valid for every
configuration; the no-bubble clause identifies all like-spin phases and hence all boundary
plaquettes.  No physical tilted-slab coordinates are used.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The no-bubble predicate on the lifted cover, using the vertical-tail and
same-sign-path convention. -/
abbrev AuxiliaryNoBubble (σ : Cube → Bool) : Prop := PlaneNoBubble σ

private theorem auxiliaryBool_other_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- A spin configuration on the cover of a torus matching.  Its periods are the
matching-dependent periods `Γ_M`, rather than the physical periods of the original torus. -/
noncomputable def auxiliaryCombinePatches {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (c : Cube) : Bool := by
  classical
  exact if hx : ∃ i, squareOfCube c ∈ D i then I (Classical.choose hx) c else sosSpin h c

private theorem auxiliaryCombinePatches_on_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y)) {i : Fin k} {c : Cube}
    (hc : squareOfCube c ∈ D i) :
    auxiliaryCombinePatches h D I c = I i c := by
  classical
  unfold auxiliaryCombinePatches
  by_cases he : ∃ j, squareOfCube c ∈ D j
  · simp only [dif_pos he]
    have hj := Classical.choose_spec he
    have hchoose : Classical.choose he = i := by
      by_contra hne
      exact hsep (Classical.choose he) i hne (squareOfCube c) hj
        (squareOfCube c) hc (Or.inl rfl)
    rw [hchoose]
  · exact False.elim (he ⟨i, hc⟩)

private theorem auxiliaryCombinePatches_eq_reference {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (c : Cube)
    (hc : ∀ i, squareOfCube c ∉ D i) :
    auxiliaryCombinePatches h D I c = sosSpin h c := by
  classical
  unfold auxiliaryCombinePatches
  have hn : ¬ ∃ i, squareOfCube c ∈ D i := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

structure AuxiliaryCoverConfig {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) where
  patchCount : ℕ
  referenceHeight : Square → ℤ
  support : Fin patchCount → Set Square
  patch : Fin patchCount → Cube → Bool
  separated : ∀ i j, i ≠ j → ∀ x ∈ support i, ∀ y ∈ support j,
    ¬ (x = y ∨ SqStarAdj x y)
  patchAdmissible : ∀ i, AdmissibleOneStep (patch i)
  patchAgreesOutside : ∀ i c, squareOfCube c ∉ support i →
    patch i c = sosSpin referenceHeight c
  spin : Cube → Bool
  spin_eq_patchCombination : spin =
    auxiliaryCombinePatches referenceHeight support patch
  periodic : ∀ (t : L) (c : Cube),
    spin (c + matchingPeriodHom M t) = spin c
  /-- The two prescribed phases occur at the ends of every diagonal line in the auxiliary
  cover, as for a finite-band interface (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
  diagonalEnds : ∀ p : HexCoord, HasEnds (fun k : ℤ => spin (matchingCube p k))

/-- First-exit transfer gives no-bubble for the separated auxiliary patch combination.  Each
patch is admissible, agrees with the reference graph off its own support, and distinct supports
are nonadjacent.  The same argument works on `Γ_M`: the paths live on the lifted cover, and
periodicity is only used to identify it as the matching-dependent cover
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryCoverConfig_noBubble {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
    AuxiliaryNoBubble C.spin := by
  classical
  have hcomb : ∀ c, C.spin c =
      auxiliaryCombinePatches C.referenceHeight C.support C.patch c := by
    intro c
    rw [C.spin_eq_patchCombination]
  have hpatchOn : ∀ i c, squareOfCube c ∈ C.support i →
      C.spin c = C.patch i c := by
    intro i c hc
    rw [hcomb]
    exact auxiliaryCombinePatches_on_support C.referenceHeight C.support C.patch
      C.separated hc
  have hout : ∀ c, (∀ i, squareOfCube c ∉ C.support i) →
      C.spin c = sosSpin C.referenceHeight c := by
    intro c hc
    rw [hcomb]
    exact auxiliaryCombinePatches_eq_reference C.referenceHeight C.support C.patch c hc
  have hEnds : HasVerticalEnds C.spin := by
    intro x
    by_cases hx : ∃ i, x ∈ C.support i
    · obtain ⟨i, hi⟩ := hx
      have hcol : column C.spin x = column (C.patch i) x := by
        funext z
        have hp := hpatchOn i (x.1, x.2, z) (by simpa [squareOfCube] using hi)
        simpa [column, fiber, setCubeCoord] using hp
      rw [hcol]
      exact (C.patchAdmissible i).1 x
    · have hcol : column C.spin x = column (sosSpin C.referenceHeight) x := by
        funext z
        apply hout (x.1, x.2, z)
        intro i hi
        exact hx ⟨i, by simpa [squareOfCube] using hi⟩
      rw [hcol]
      exact sosSpin_hasVerticalEnds C.referenceHeight x
  have hoccupied : ∀ c, C.spin c = true →
      ∃ d, OccupiedPath C.spin c d ∧ InOccupiedLowerTail C.spin d := by
    intro c hc
    by_cases hinside : ∃ i, squareOfCube c ∈ C.support i
    · obtain ⟨i, hi⟩ := hinside
      have hIc : C.patch i c = true := by
        rw [← hpatchOn i c hi]
        exact hc
      obtain ⟨d, hp, ht⟩ := ((admissibleOneStep_iff_planeNoBubble (C.patch i)).mp
        (C.patchAdmissible i)).1.2.1 c hIc
      have heq : ∀ q, squareOfCube q ∈ C.support i →
          C.patch i q = C.spin q := by
        intro q hq
        exact (hpatchOn i q hq).symm
      have houtside : ∀ q, (∀ j, squareOfCube q ∉ C.support j) →
          C.patch i q = sosSpin C.referenceHeight q ∧
            C.spin q = sosSpin C.referenceHeight q := by
        intro q hq
        exact ⟨C.patchAgreesOutside i q (hq i), hout q hq⟩
      exact (firstExit_occupiedPath_iff C.referenceHeight C.support C.separated i
        (C.patch i) C.spin hi heq houtside).mp ⟨d, hp, ht⟩
    · have href : C.spin c = sosSpin C.referenceHeight c := hout c (by
          intro i hi
          exact hinside ⟨i, hi⟩)
      have htail := sosSpin_occupiedTail C.referenceHeight (href.symm.trans hc)
      rcases htail with ⟨x, bound, hx, hy, hz, hvalues⟩
      refine ⟨c, Relation.ReflTransGen.refl, ?_⟩
      refine ⟨x, bound, hx, hy, hz, ?_⟩
      intro z hz'
      have hout' := hout (x.1, x.2, z) (by
        intro i hi
        apply hinside
        refine ⟨i, ?_⟩
        simpa [squareOfCube, hx, hy] using hi)
      exact hout'.trans (hvalues z hz')
  have hvacant : ∀ c, C.spin c = false →
      ∃ d, VacantPath C.spin c d ∧ InVacantUpperTail C.spin d := by
    intro c hc
    by_cases hinside : ∃ i, squareOfCube c ∈ C.support i
    · obtain ⟨i, hi⟩ := hinside
      have hIc : C.patch i c = false := by
        rw [← hpatchOn i c hi]
        exact hc
      obtain ⟨d, hp, ht⟩ := ((admissibleOneStep_iff_planeNoBubble (C.patch i)).mp
        (C.patchAdmissible i)).1.2.2 c hIc
      have heq : ∀ q, squareOfCube q ∈ C.support i →
          C.patch i q = C.spin q := by
        intro q hq
        exact (hpatchOn i q hq).symm
      have houtside : ∀ q, (∀ j, squareOfCube q ∉ C.support j) →
          C.patch i q = sosSpin C.referenceHeight q ∧
            C.spin q = sosSpin C.referenceHeight q := by
        intro q hq
        exact ⟨C.patchAgreesOutside i q (hq i), hout q hq⟩
      exact (firstExit_vacantPath_iff C.referenceHeight C.support C.separated i
        (C.patch i) C.spin hi heq houtside).mp ⟨d, hp, ht⟩
    · have href := hout c (by
          intro i hi
          exact hinside ⟨i, hi⟩)
      have htail := sosSpin_vacantTail C.referenceHeight (href.symm.trans hc)
      rcases htail with ⟨x, bound, hx, hy, hz, hvalues⟩
      refine ⟨c, Relation.ReflTransGen.refl, ?_⟩
      refine ⟨x, bound, hx, hy, hz, ?_⟩
      intro z hz'
      have hout' := hout (x.1, x.2, z) (by
        intro i hi
        apply hinside
        refine ⟨i, ?_⟩
        simpa [squareOfCube, hx, hy] using hi)
      exact hout'.trans (hvalues z hz')
  exact ⟨hEnds, hoccupied, hvacant⟩

/-- The auxiliary period lattice is the range of the matching period homomorphism
(§3.3.5 [`sec:interface-perturbations`]). -/
theorem auxiliaryPeriodLattice_eq_range {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) :
    matchingPeriodLattice M = (matchingPeriodHom M).range := rfl

/-- Integrate the indicator of one disagreement component without assuming finite support.
The proof uses only the square-curl identity, so it applies to periodic configurations on the
auxiliary cover. -/
theorem auxiliaryPhaseTree_cochainCertificate (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    ∃! τ : Cube → Bool,
      (∀ a : Bond,
        τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ↔
          PlaneSamePlaquetteComponent σ b a) ∧
      τ (if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2) = true ∧
      (∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
      (∀ a : Bond, σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) →
        ¬ PlaneSamePlaquetteComponent σ b a →
          τ a.1 = τ (a.1 + TiltedIsing.unitVec a.2)) := by
  let c₀ := if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2
  have hc₀ : σ c₀ = true := by
    dsimp [c₀]
    by_cases hs : σ b.1 = true
    · simp [hs]
    · have hs' : σ b.1 = false := Bool.eq_false_of_not_eq_true hs
      have ho : σ (b.1 + TiltedIsing.unitVec b.2) = true := by
        cases hs : σ b.1 <;> cases ht : σ (b.1 + TiltedIsing.unitVec b.2) <;>
          simp_all
      simp [hs', ho]
  obtain ⟨τ, hτ, huniq⟩ :=
    plane_existsUnique_coverConfiguration σ b hb c₀
  have hτCover : τ = planeCoverConfiguration σ b c₀ := by
    symm
    apply huniq
    exact ⟨planeCoverConfiguration_disagreement σ b hb c₀,
      planeCoverConfiguration_base σ b c₀⟩
  have hspin : ∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d := by
    intro c d hcd
    rw [hτCover]
    exact planeCoverConfiguration_component_eq σ b hb c₀ hcd
  have hcross : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := by
    rw [hτCover]
    exact (planeCoverConfiguration_disagreement σ b hb c₀ b).mpr .refl
  have hother : ∀ a : Bond, σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) →
      ¬ PlaneSamePlaquetteComponent σ b a →
        τ a.1 = τ (a.1 + TiltedIsing.unitVec a.2) := by
    intro a ha hnot
    by_contra hneq
    exact hnot ((hτ.1 a).mp hneq)
  refine ⟨τ, ⟨hτ.1, hτ.2, hspin, hcross, hother⟩, ?_⟩
  intro τ' hτ'
  exact huniq τ' ⟨hτ'.1, hτ'.2.1⟩

/-- On a no-bubble auxiliary cover, every disagreement plaquette belongs to one component.
This is the first-exit/no-bubble conclusion used in the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. -/
theorem auxiliaryPhaseTree_noBubble_connected (σ : Cube → Bool)
    (hNB : AuxiliaryNoBubble σ) {b b' : Bond}
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2)) :
    PlaneSamePlaquetteComponent σ b b' := by
  obtain ⟨τ, hτ, _huniq⟩ := auxiliaryPhaseTree_cochainCertificate σ b hb
  have hspin := hτ.2.2.1
  have hcross := hτ.2.2.2.1
  let e := b.1 + TiltedIsing.unitVec b.2
  let e' := b'.1 + TiltedIsing.unitVec b'.2
  by_cases hs : σ b.1 = σ b'.1
  · have hs' : σ e = σ e' := by
      calc
        σ e = !σ b.1 := auxiliaryBool_other_eq_not hb
        _ = !σ b'.1 := by rw [hs]
        _ = σ e' := (auxiliaryBool_other_eq_not hb').symm
    have hleft := hspin b'.1 b.1
      (planeNoBubble_sameSpinComponent σ hNB hs.symm)
    have hright := hspin e' e
      (planeNoBubble_sameSpinComponent σ hNB hs'.symm)
    have hdiff : τ b'.1 ≠ τ e' := by
      intro heq
      apply hcross
      calc
        τ b.1 = τ b'.1 := hleft.symm
        _ = τ e' := heq
        _ = τ e := hright
    exact (hτ.1 b').mp hdiff
  · have hcross₁ : σ b.1 = σ e' := by
      have hsrev : σ b'.1 ≠ σ b.1 := fun heq => hs heq.symm
      calc
        σ b.1 = !σ b'.1 := auxiliaryBool_other_eq_not hsrev
        _ = σ e' := (auxiliaryBool_other_eq_not hb').symm
    have hcross₂ : σ e = σ b'.1 := by
      calc
        σ e = !σ b.1 := auxiliaryBool_other_eq_not hb
        _ = σ b'.1 := (auxiliaryBool_other_eq_not hs).symm
    have hleft := hspin b'.1 e
      (planeNoBubble_sameSpinComponent σ hNB hcross₂.symm)
    have hright := hspin e' b.1
      (planeNoBubble_sameSpinComponent σ hNB hcross₁.symm)
    have hdiff : τ b'.1 ≠ τ e' := by
      intro heq
      apply hcross
      calc
        τ b.1 = τ e' := hright.symm
        _ = τ b'.1 := heq.symm
        _ = τ e := hleft
    exact (hτ.1 b').mp hdiff

/-- Phase-tree transfer for the auxiliary matching cover.  `Γ_M` periodicity is explicit in
`C`; the two-end and no-bubble clauses give the same first-exit phase test as on the physical
cylinder, while the cover phase graph is the plane graph. -/
theorem interfacePerturbedAuxiliaryPhaseTreeTransfer {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (C : AuxiliaryCoverConfig M) :
    (planePhaseGraph C.spin).IsTree ∧
    (∀ b b' : Bond,
      C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2) →
      C.spin b'.1 ≠ C.spin (b'.1 + TiltedIsing.unitVec b'.2) →
      PlaneSamePlaquetteComponent C.spin b b') := by
  have hNB := auxiliaryCoverConfig_noBubble C
  exact ⟨planePhaseGraph_isTree C.spin,
    fun b b' hb hb' => auxiliaryPhaseTree_noBubble_connected C.spin hNB hb hb'⟩

end TiltedIsing.Impl.Interface

end
