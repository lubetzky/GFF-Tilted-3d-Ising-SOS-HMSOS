-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryFootprints
public import TiltedIsing.Impl.Interface.Perturbation
public import TiltedIsing.Impl.Lozenge.TorusSectorIndex
public import TiltedIsing.Impl.Sos.AxisQuotientBridge

/-! # Auxiliary histories over a matching sector and their a priori budget statement

Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. For a matching
`M` of the diagonal torus, the auxiliary histories are the three-stage histories of
`InterfacePerturbedAuxiliaryHistory.lean` over the lifted surface of `M`, with period map the
matching period homomorphism `g_M` (whose range is `Γ_M`), with the conventions of the source: a
step with `N_i(M) = 0` is the identity, and for `N_3(M) = 0` only the empty history is retained.

`as in` in Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] means the identical
construction with the lattice `Γ_M` in place of the diagonal period lattice; the generalization
is `CylCompleteHistory` and its footprint stack, and no new normalization enters. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

/-- The period map `g_M : Λ → ℤ³` of the matching of an auxiliary sector. Its range is `Γ_M`
(`InterfaceMatchingSector.periodLattice_eq_periodHom_range`). -/
abbrev auxiliaryPeriodMap (S : InterfaceMatchingSector) :
    ↥(diagonalLattice S.n S.Θ₁ S.Θ₂) →+ Cube :=
  matchingPeriodHom S.planeMatching

/-- The lifted monotone stepped surface of the matching, the reference of its auxiliary
histories. -/
abbrev auxiliaryReference (S : InterfaceMatchingSector) : Cube → Bool :=
  matchingSurface S.planeMatching

theorem isMonotoneSurface_of_monotone3 {σ : Cube → Bool} (hσ : Monotone3 σ) :
    IsMonotoneSurface σ := by
  have ha (i : Fin 3) : AntitoneIn i σ := by
    intro c
    cases hc : σ (stepCube c i)
    · simp
    · have hh := hσ (stepCube c i) i hc
      have he : stepCube c i - TiltedIsing.unitVec i = c := by
        fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
      rw [he] at hh
      simp [hh]
  exact ⟨ha 0, ha 1, ha 2⟩

/-- The matching surface is a monotone surface. -/
theorem auxiliaryReference_isMonotone (S : InterfaceMatchingSector) :
    IsMonotoneSurface (auxiliaryReference S) :=
  isMonotoneSurface_of_monotone3 (matchingSurface_monotone S.planeMatching)

/-- The matching surface is periodic under its own period map. -/
theorem auxiliaryReference_periodic (S : InterfaceMatchingSector) :
    CylPeriodic (auxiliaryPeriodMap S) (auxiliaryReference S) :=
  fun t c => matchingSurface_periodic S.planeMatching t c

/-- An auxiliary history over a sector with `N_3(M) > 0` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]): a three-stage
history over the matching's own cylinder, with the exact case split of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] in each
sorting direction `i`: a step with `N_i(M) = 0` is the identity (`σ' = σ`); a step with `N_i(M) > 0`
is the usual inverse sorting step, `tetris i σ' = σ`, whose defects are finite modifications
with the prescribed ends on every active sorting fibre and the first-exit end test of that fibre
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: "Finite modifications on the cylinder preserve the ends of each active sorting fiber. The charges, local inclusion constraints and first-exit tests are those of
`prop:periodic-fiber`, `lem:sos-inner-gas`, `prop:interface-first-fiber`"), recorded as the plane no-bubble test of the
configuration read with the sorting coordinate vertical (`axisRotatedConfig i`), and, for the
inner step, the active-fibre ends of the intermediate surface. The vertical step keeps
`CylInterface` and `verticalTetris` of `CylCompleteHistory`. -/
structure AuxiliaryInterfaceHistory (S : InterfaceMatchingSector) where
  history : CylCompleteHistory (auxiliaryPeriodMap S) (auxiliaryReference S)
    (auxiliaryReference_isMonotone S)
  outerStep : (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 →
      history.lower.intermediate = auxiliaryReference S) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 →
      tetris 0 history.lower.intermediate = auxiliaryReference S ∧
      ∀ d ∈ history.lower.outerDefects,
        PlaneNoBubble (axisRotatedConfig 0 d.configuration))
  innerStep : (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 →
      history.lower.finalSurface = history.lower.intermediate) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 →
      tetris 1 history.lower.finalSurface = history.lower.intermediate ∧
      HasFiberEnds 1 history.lower.intermediate ∧
      ∀ d ∈ history.lower.innerDefects,
        PlaneNoBubble (axisRotatedConfig 1 d.configuration))
  verticalIdentityOfInactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0 →
    history.verticalDefects = ∅

/-- The auxiliary history sum with old-footprint restriction by the expanded footprints in a
finite set `W` of cylinder plaquettes: the sum over auxiliary histories over `M` with
`Q_r ⊆ W` of `e^{-tE(𝒳)}` for `N_3(M) > 0`, and its single empty term for `N_3(M) = 0`
(Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def auxiliaryHistorySum (S : InterfaceMatchingSector) (t : ℝ)
    (W : Set (CylOrientedFace (auxiliaryPeriodMap S))) : ℝ≥0∞ :=
  if 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 then
    ∑' X : {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn W},
      ENNReal.ofReal (Real.exp (-t * X.1.history.excess))
  else 1

/-- Eq. (3.34) [`eq:interface-perturbed-auxiliary-budget`]: uniformly over all matching
sectors `M` of all diagonal tori, for all inverse temperatures `t ≥ t₀` and all finite sets `W`
of reference plaquettes of the matching's own cylinder, the auxiliary history sum is at most
`exp(ε*_t |W|)` with `ε*_t ≤ C e^{-ct}`. -/
def InterfacePerturbedAuxiliaryBudgetStatement : Prop :=
  ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (S : InterfaceMatchingSector)
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap S))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap S) ''
        orientedReferenceFaces (auxiliaryReference S) →
      auxiliaryHistorySum S t (W : Set _) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-c * t) * W.card))

/-- In a sector with `N_3(M) = 0` the auxiliary sum is its single empty term, hence one. -/
theorem auxiliaryHistorySum_of_noVertical (S : InterfaceMatchingSector) (t : ℝ)
    (W : Set (CylOrientedFace (auxiliaryPeriodMap S)))
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0) :
    auxiliaryHistorySum S t W = 1 := by
  simp [auxiliaryHistorySum, h]

/-- In a sector with `N_3(M) = 0`, the a priori budget holds trivially for every `W`, with no
constraint on the constants beyond `C ≥ 0`. -/
theorem auxiliaryHistorySum_le_of_noVertical (S : InterfaceMatchingSector) (t : ℝ)
    (W : Finset (CylOrientedFace (auxiliaryPeriodMap S))) (C c : ℝ) (hC : 0 ≤ C)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0) :
    auxiliaryHistorySum S t (W : Set _) ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-c * t) * W.card)) := by
  rw [auxiliaryHistorySum_of_noVertical S t _ h]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  positivity

end
end TiltedIsing.Impl.Interface
end

/-!
## `lem:interface-perturbed-auxiliary-sorting`, display
`eq:interface-perturbed-auxiliary-budget` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`])

In Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], `as in
prop:interface-perturbed-expanded-footprints` means the identical construction with the lattice
`Γ_M` in place of the diagonal period lattice. No new normalization enters.

```lean
def InterfacePerturbedAuxiliaryBudgetStatement: Prop :=
 ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t: ℝ, t₀ ≤ t →
 ∀ (S: InterfaceMatchingSector)
 (W: Finset (CylOrientedFace (auxiliaryPeriodMap S))),
 (W: Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap S) ''
 orientedReferenceFaces (auxiliaryReference S) →
 auxiliaryHistorySum S t (W: Set _) ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-c * t) * W.card))
```

* Matching and lattice `Γ_M`: `S: InterfaceMatchingSector`, period map `g_M =
 auxiliaryPeriodMap S` (range `Γ_M`, `InterfaceMatchingSector.periodLattice_eq_periodHom_range`);
 no lower bound on any `N_i(M)/N_0` is assumed, the constants are chosen before `S`.
* Auxiliary histories `𝒳`: `AuxiliaryInterfaceHistory S` = `CylCompleteHistory` over the lifted
 surface `auxiliaryReference S` with `g_M`, with the three inactive-step identity conventions.
* `Q_r ⊆ W (r ∈ 𝒳)`: `ExpandedFootprintsIn W` (all base components' expanded footprints, as
 `Γ_M`-orbits of oriented faces, lie in `W`; an expanded component's footprint is a union of these).
* Steps: exactly the case split of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] in each direction `i`: `outerStep`, `innerStep` are
 `(N_i = 0 → σ' = σ) ∧ (N_i ≠ 0 → tetris i σ' = σ ∧ …)` (the
 former disjunction `tetris i σ' = σ ∨ σ' = σ` admitted identity steps in active directions).
 For an active direction the defects are the finite modifications with the prescribed ends on the
 active fibre and the first-exit end test of that fibre (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]), i.e. The plane no-bubble
 test of `axisRotatedConfig i d.configuration`, and the intermediate surface has the ends of the
 active inner fibre. These clauses are the source's description of the class (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]), accepted
 (with the third clause `periodicBubbleFree`): at the
 physical lattice they are implied by the physical carriers (`axisRotatedConfig_planeNoBubble`,
 `hasFiberEnds_of_tiltedConfigs`). The `CylTwoStepHistory` fields `outerTetris`, `innerTetris` stay
 the permissive disjunction; the sector fields are exact. The empty history exists for `N_3(M)>0`
 (`auxiliaryEmptyHistory`, `one_le_auxiliaryHistorySum`).
* `E(𝒳)`: `CylCompleteHistory.excess`, interface energy minus reference energy per fundamental
 domain (orbit count of disagreeing bonds, `cylEnergy`).
* `N_3(M) = 0`: `auxiliaryHistorySum` is its single empty term, `auxiliaryHistorySum_of_noVertical`.
* `ε*_t ≤ C e^{-ct}`: the exponent `C e^{-ct}|W|`.

The statement is proved: `interfacePerturbedAuxiliaryBudget` (`InterfacePerturbedAuxiliaryBudget.lean`),
for every sector; `auxiliaryHistorySum_le_of_noVertical` is the case `N_3(M) = 0`.
-/
