-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverQuotientEnergy

import TiltedIsing.Impl.Tetris.SortingIteration

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
open scoped Classical

private theorem axisDefectFamily_quotientSeparatedSupports
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F}) :
    QuotientPairwiseSeparatedSupports (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (fun j => axisDefectSupportQuotient (e j).1) := by
  intro j k hjk x hx y hy hadj
  let castAxis : TransverseQuotientSites
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) → AxisSquareTorus n Θ₁ Θ₂ i :=
    cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
  have hne : (e j).1 ≠ (e k).1 := by
    intro heq
    have heq' : e j = e k := Subtype.ext heq
    exact hjk (e.injective heq')
  have hx' : castAxis x ∈ (e j).1.support := by
    change castAxis x ∈ (e j).1.support at hx
    exact hx
  have hy' : castAxis y ∈ (e k).1.support := by
    change castAxis y ∈ (e k).1.support at hy
    exact hy
  have hrel : castAxis x = castAxis y ∨ AxisQuotientSqStarAdj i (castAxis x) (castAxis y) := by
    rcases hadj with heq | hadj
    · exact Or.inl (congrArg castAxis heq)
    · rcases hadj with ⟨a, b, ha, hb, hab⟩
      have hcastX : castAxis a = a := by
        change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
          (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
        rfl
      have hcastY : castAxis b = b := by
        change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
          (QuotientAddGroup.mk b) = QuotientAddGroup.mk b
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
        rfl
      exact Or.inr ⟨a, b,
        calc
          (QuotientAddGroup.mk a : AxisSquareTorus n Θ₁ Θ₂ i) = castAxis a := hcastX.symm
          _ = castAxis x := congrArg castAxis ha,
        calc
          (QuotientAddGroup.mk b : AxisSquareTorus n Θ₁ Θ₂ i) = castAxis b := hcastY.symm
          _ = castAxis y := congrArg castAxis hb,
        hab⟩
  exact hF (e j).1 (e j).2 (e k).1 (e k).2 hne _ hx' _ hy' hrel

/-- Transport a set of axis torus sites to the definitional quotient carrier
(Lemma 2.15 [`lem:quotient-one-step`]). -/
def axisSetToQuotient {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) :
    Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) :=
  {q | cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q ∈ D}

/-- Source quotient star-connectedness descends to connectedness in the generic quotient support
graph. Quotient-collapsed star steps are removed as equality steps, so short-period loops do not
become loops in the simple graph (Definition 3.13 [`def:two-step-history`]). -/
theorem axisSqStarConnected_quotientGraph
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i))
    (hne : D.Nonempty) (hconn : AxisQuotientSqStarConnected i D) :
    ((quotientSupportGraph (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce
      (axisSetToQuotient i D)).Connected := by
  classical
  cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let G := quotientSupportGraph Q
  let H := G.induce D
  obtain ⟨root, hroot⟩ := hne
  let f : AxisSquareTorus n Θ₁ Θ₂ i → {v : TransverseQuotientSites Q // v ∈ D} :=
    fun v => if hv : v ∈ D then ⟨v, hv⟩ else ⟨root, hroot⟩
  have hstep : (fun a b : AxisSquareTorus n Θ₁ Θ₂ i =>
      a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b) ≤
      Function.onFun
        (fun x y : {v : TransverseQuotientSites Q // v ∈ D} =>
          x = y ∨ H.Adj x y) f := by
    intro a b hab
    simp only [Function.onFun, f, dif_pos hab.1, dif_pos hab.2.1]
    by_cases heq : a = b
    · exact Or.inl (Subtype.ext heq)
    · apply Or.inr
      change a ≠ b ∧ quotientSqStarAdj Q a b
      exact ⟨heq, Or.inr hab.2.2⟩
  have hconvert : ∀ {x y : {v : TransverseQuotientSites Q // v ∈ D}},
      Relation.ReflTransGen
        (fun a b => a = b ∨ H.Adj a b) x y →
      Relation.ReflTransGen H.Adj x y := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprev hstep ih =>
      rcases hstep with heq | hadj
      · simpa [heq] using ih
      · exact Relation.ReflTransGen.tail ih hadj
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  refine ⟨⟨root, hroot⟩, ?_⟩
  intro v
  have hraw := hconn root v.1 hroot v.2
  have hpath := @Relation.ReflTransGen.lift
    (AxisSquareTorus n Θ₁ Θ₂ i)
    {q : TransverseQuotientSites Q // q ∈ D}
    (fun a b => a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b)
    (fun x y => x = y ∨ H.Adj x y) f hstep root v.1 hraw
  have hpath' : Relation.ReflTransGen H.Adj
      ⟨root, hroot⟩ v := by
    have hconverted := hconvert hpath
    have hroot' : f root = ⟨root, hroot⟩ := by simp [f, hroot]
    have hv : f v.1 = v := by
      apply Subtype.ext
      simp [f, v.2] <;> rfl
    rw [hroot', hv] at hconverted
    exact hconverted
  exact (SimpleGraph.reachable_iff_reflTransGen _ _).2 hpath'

theorem axisDefectSupportQuotient_connected {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hne : d.support.Nonempty) :
    ((quotientSupportGraph (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce
      (axisDefectSupportQuotient d)).Connected := by
  simpa [axisDefectSupportQuotient, axisSetToQuotient] using
    axisSqStarConnected_quotientGraph d.support hne d.connected

/-- Connectedness in the simple quotient support graph is exactly the source support-path
condition once the square carriers are identified. -/
theorem axisSqStarConnected_of_quotientGraph
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (D : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))
    (hconn : ((quotientSupportGraph (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce D).Connected) :
    AxisQuotientSqStarConnected i D := by
  intro q r hq hr
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let H := (quotientSupportGraph Q).induce D
  have hreach : H.Reachable ⟨q, hq⟩ ⟨r, hr⟩ :=
    hconn.preconnected _ _
  have hrel := (H.reachable_iff_reflTransGen ⟨q, hq⟩ ⟨r, hr⟩).mp hreach
  have hstep : H.Adj ≤ Function.onFun
      (fun a b : TransverseQuotientSites Q =>
        a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b) Subtype.val := by
    intro a b hab
    change a.1 ≠ b.1 ∧ quotientSqStarAdj Q a.1 b.1 at hab
    rcases hab with ⟨hne, hsq⟩
    rcases hsq with heq | hadj
    · exact False.elim (hne heq)
    · exact ⟨a.2, b.2, hadj⟩
  have hpath := @Relation.ReflTransGen.lift
    {v : TransverseQuotientSites Q // v ∈ D}
    (TransverseQuotientSites Q)
    H.Adj
    (fun a b : TransverseQuotientSites Q =>
      a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b)
    Subtype.val hstep ⟨q, hq⟩ ⟨r, hr⟩ hrel
  change Relation.ReflTransGen
      (fun a b : TransverseQuotientSites Q =>
        a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b) q r at hpath
  exact hpath

/-- The quotient state carried by one actual direction-`i` torus defect, with its own charge
height. (§3.2 [`sec:sos`]).) -/
noncomputable def axisDefectQuotientPreimage {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    QuotientOneStepFiber (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (axisQuotientPeriodicHeight d) :=
  ⟨axisRotatedConfig i d.configuration,
    ⟨(axisTorusDefect_quotientModification d).1,
      (axisTorusDefect_quotientModification d).2.1,
      (axisTorusDefect_quotientModification d).2.2.1⟩⟩

@[simp] theorem axisDefectQuotientPreimage_config {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectQuotientPreimage d).1 = axisRotatedConfig i d.configuration := rfl

/-- When a quotient modification is presented as a quotient-fiber state, its representative
support is exactly the supplied support (Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientFiberDefectSupport_eq_of_modification
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) (D : Set (TransverseQuotientSites Q))
    (hmod : IsQuotientModification Q σ h D) :
    quotientFiberDefectSupport Q h
      (⟨σ, ⟨hmod.1, hmod.2.1, hmod.2.2.1⟩⟩ : QuotientOneStepFiber Q h) = D := by
  ext v
  change quotientSiteRepresentative Q v ∈ PlaneDiffSupport σ h.1 ↔ v ∈ D
  rw [hmod.2.2.2]
  change QuotientAddGroup.mk (quotientSiteRepresentative Q v) ∈ D ↔ v ∈ D
  rw [quotientSiteRepresentative_spec]

theorem axisDefectQuotientPreimage_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (axisQuotientPeriodicHeight d) (axisDefectQuotientPreimage d) =
        axisDefectSupportQuotient d := by
  exact quotientFiberDefectSupport_eq_of_modification _ _ _ _
    (axisTorusDefect_quotientModification d)

/-- The charge height of an arbitrary configuration on a finite tilted carrier, before requiring
it to be a defect (§3.2 [`sec:sos`]). -/
noncomputable def axisConfigQuotientHeight (i : Fin 3) (σ : Cube → Bool)
    (v : Square) : ℤ :=
  charge (fiber i σ (axisSortingFiberBase i v))

/-- Charges on a periodic axis configuration transform by the prescribed physical period offset
(§3.2 [`sec:sos`]). -/
theorem axisConfigQuotientHeight_periodic {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (x : Square) (p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods) :
    axisConfigQuotientHeight i σ (x + p.1) =
      axisConfigQuotientHeight i σ x +
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).heightOffset p := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ i
  let q := (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p
  have hperiod := tiltedConfigs_periodic_physicalPeriod hσ q
  have hqp : p.1 = axisPeriodMap n Θ₁ Θ₂ i q := by
    change p.1 = axisPeriodMap n Θ₁ Θ₂ i ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p)
    exact (congrArg Subtype.val
      ((axisPeriodRangeEquiv n Θ₁ Θ₂ i).apply_symm_apply p)).symm
  have hfiber (z : ℤ) :
      fiber i σ (axisSortingFiberBase i (x + p.1)) z =
        fiber i σ (axisSortingFiberBase i x)
          (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i) := by
    have hcoords : setCubeCoord (axisSortingFiberBase i (x + p.1)) i z =
        setCubeCoord (axisSortingFiberBase i x) i
          (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i) +
          physicalPeriods n Θ₁ Θ₂ q := by
      rw [hqp]
      fin_cases i <;> rcases x with ⟨a, b⟩ <;>
        simp [axisSortingFiberBase, axisPeriodMap, axisProjection, axisPlanePoint,
          physicalPeriods, setCubeCoord, cubeCoord] <;> ring
    change σ (setCubeCoord (axisSortingFiberBase i (x + p.1)) i z) =
      σ (setCubeCoord (axisSortingFiberBase i x) i
        (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i))
    rw [hcoords]
    exact hperiod _
  have hcharge := charge_shift (fiber i σ (axisSortingFiberBase i x))
    (hends (axisSortingFiberBase i x)) (cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i)
  change charge (fiber i σ (axisSortingFiberBase i (x + p.1))) = _
  rw [show fiber i σ (axisSortingFiberBase i (x + p.1)) =
      (fun z => fiber i σ (axisSortingFiberBase i x)
        (z - cubeCoord (physicalPeriods n Θ₁ Θ₂ q) i)) by
        funext z
        exact hfiber z]
  rw [hcharge]
  rfl

/-- The canonical height of a configuration on a fixed tilted carrier. -/
noncomputable def axisConfigQuotientPeriodicHeight {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (M : ℕ) (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) :=
  ⟨axisConfigQuotientHeight i σ,
    axisConfigQuotientHeight_periodic i M σ hσ⟩

private theorem axisRotatedFiber_eq_axisSortingBase (i : Fin 3)
    (σ : Cube → Bool) (c : Cube) :
    fiber i σ (axisUnrotateCube i c) =
      fiber i σ (axisSortingFiberBase i (squareOfCube c)) := by
  funext z
  fin_cases i <;> rfl

/-- A monotone configuration is exactly the graph of its axis charge height after rotation
(eq. (2.1) [`eq:tetris-map`]; §3.2 [`sec:sos`]). -/
theorem axisRotatedConfig_eq_sosSpin_axisConfigHeight {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hmono : AntitoneIn i σ) :
    axisRotatedConfig i σ = sosSpin (axisConfigQuotientHeight i σ) := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ i
  have hfix := tetris_eq_self_of_antitone i σ hends hmono
  funext c
  have hpoint := congrFun hfix (axisUnrotateCube i c)
  rw [tetris_apply i σ hends (axisUnrotateCube i c)] at hpoint
  rw [axisRotatedFiber_eq_axisSortingBase i σ c] at hpoint
  fin_cases i
  · change σ (c.2.2, c.1, c.2.1) =
      decide (c.2.2 < charge (fiber 0 σ (0, c.1, c.2.1)))
    exact hpoint.symm
  · change σ (c.1, c.2.2, c.2.1) =
      decide (c.2.2 < charge (fiber 1 σ (c.1, 0, c.2.1)))
    exact hpoint.symm
  · change σ c = decide (c.2.2 < charge (fiber 2 σ (c.1, c.2.1, 0)))
    exact hpoint.symm

/-- Sorting fixes a configuration that is antitone in the sorted coordinate. -/
theorem axisConfigTetris_eq_self_of_antitone {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hmono : AntitoneIn i σ) : tetris i σ = σ := by
  exact tetris_eq_self_of_antitone i σ
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ i) hmono

/-- A defect and a monotone reference with the same Tetris image have the same quotient charge
height (Definition 3.13 [`def:two-step-history`]). -/
theorem axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ σ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (M : ℕ) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (htetris : tetris i σ = φ) :
    axisQuotientHeight d = axisConfigQuotientHeight i σ := by
  funext v
  let c := axisSortingFiberBase i v
  have hdEnds : HasFiberEnds i d.configuration :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂
      (Classical.choose d.periodicBubbleFree) d.configuration
      (Classical.choose_spec d.periodicBubbleFree).1 i
  have hσEnds : HasFiberEnds i σ :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ i
  change charge (fiber i d.configuration c) = charge (fiber i σ c)
  calc
    charge (fiber i d.configuration c) =
        charge (fiber i (tetris i d.configuration) c) :=
      (tetris_preserves_charge i d.configuration hdEnds c).symm
    _ = charge (fiber i (tetris i σ) c) := by rw [d.tetrisImage, htetris]
    _ = charge (fiber i σ c) := tetris_preserves_charge i σ hσEnds c

/-- The periodic heights of an actual defect and its monotone reference agree whenever their
Tetris images agree. -/
theorem axisQuotientPeriodicHeight_eq_axisConfigHeight_of_sameTetrisImage
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ σ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (M : ℕ) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (htetris : tetris i σ = φ) :
    axisQuotientPeriodicHeight d =
      axisConfigQuotientPeriodicHeight i M σ hσ := by
  apply Subtype.ext
  exact axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d M hσ htetris

/-- The one-step Boltzmann weight of an actual axis defect is preserved by the quotient
preimage map, whenever its source excess is identified with the quotient excess
(Definition 3.13 [`def:two-step-history`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem axisDefectQuotientBoltzmannWeight_eq {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (t : ℝ)
    (henergy : AxisDefectQuotientEnergyIdentity d) :
    ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ))) =
      ENNReal.ofReal (quotientFiberBoltzmannWeight t
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisQuotientPeriodicHeight d) (axisDefectQuotientPreimage d)) := by
  have hexcess : (axisTorusDefectExcess d : ℝ) =
      (quotientFiberExcess (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisQuotientPeriodicHeight d) (axisDefectQuotientPreimage d) : ℝ) := by
    calc
      _ = (axisDefectQuotientExcess d : ℝ) := henergy
      _ = _ := by
        simp [axisDefectQuotientExcess, quotientFiberExcess,
          axisDefectQuotientPreimage_support]
  change ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess d : ℝ))) =
    ENNReal.ofReal (Real.exp (-t *
      (quotientFiberExcess (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisQuotientPeriodicHeight d) (axisDefectQuotientPreimage d) : ℝ)))
  rw [hexcess]

/-- A nonempty separated source family becomes a compatible family of actual quotient
preimages on one common reference height. Its combined quotient modification is exactly the
rotated source patch (Definition 3.13 [`def:two-step-history`]). -/
theorem axisDefectFamily_quotientPreimages
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hnonempty : ∀ d ∈ F, d.support.Nonempty)
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F}) :
    let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
    let h := axisQuotientPeriodicHeight d₀.1
    let D : Fin F.card → Set (TransverseQuotientSites Q) :=
      fun j => axisDefectSupportQuotient (e j).1
    let I : Fin F.card → Cube → Bool :=
      fun j => axisRotatedConfig i (e j).1.configuration
    (∀ j, (D j).Nonempty) ∧
    (∀ j, AxisQuotientSqStarConnected i (e j).1.support) ∧
    QuotientPairwiseSeparatedSupports Q D ∧
    (∀ j, IsQuotientModification Q (I j) h (D j)) ∧
    (∀ j, ∃ s : QuotientOneStepFiber Q h,
      s.1 = I j ∧ quotientFiberDefectSupport Q h s = D j) ∧
    axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) =
      combineQuotientPatches Q h D I := by
  classical
  dsimp
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let h := axisQuotientPeriodicHeight d₀.1
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let I : Fin F.card → Cube → Bool :=
    fun j => axisRotatedConfig i (e j).1.configuration
  have hcommon (j : Fin F.card) :
      axisQuotientPeriodicHeight (e j).1 = h := by
    apply Subtype.ext
    exact axisQuotientHeight_eq_of_sameTetrisImage (e j).1 d₀.1
  have hmod (j : Fin F.card) : IsQuotientModification Q (I j) h (D j) := by
    simpa only [hcommon j] using axisTorusDefect_quotientModification (e j).1
  have hbridge := combineAxisDefectFamily_rotated_eq_combineQuotientPatches
    F hF e d₀
  refine ⟨?_, ?_, ?_, hmod, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx⟩ := hnonempty (e j).1 (e j).2
    refine ⟨cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm x, ?_⟩
    change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm x) ∈
        (e j).1.support
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
    exact hx
  · intro j
    exact (e j).1.connected
  · exact axisDefectFamily_quotientSeparatedSupports F hF e
  · intro j
    refine ⟨⟨I j, ⟨(hmod j).1, (hmod j).2.1, (hmod j).2.2.1⟩⟩, rfl, ?_⟩
    exact quotientFiberDefectSupport_eq_of_modification Q h (I j) (D j) (hmod j)
  · simpa [Q, h, D, I] using hbridge

/-- The family-to-quotient bridge also covers the empty family when supplied with its common
reference graph. This is the branch needed for the empty history in the source gas sum
(Definition 3.13 [`def:two-step-history`]). -/
theorem axisDefectFamily_quotientPreimagesOnReference
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hnonempty : ∀ d ∈ F, d.support.Nonempty)
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F})
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (hheight : ∀ d ∈ F, axisQuotientHeight d = h.1)
    (href : axisRotatedConfig i φ = sosSpin h.1) :
    let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
    let D : Fin F.card → Set (TransverseQuotientSites Q) :=
      fun j => axisDefectSupportQuotient (e j).1
    let I : Fin F.card → Cube → Bool :=
      fun j => axisRotatedConfig i (e j).1.configuration
    (∀ j, (D j).Nonempty) ∧
    (∀ j, AxisQuotientSqStarConnected i (e j).1.support) ∧
    QuotientPairwiseSeparatedSupports Q D ∧
    (∀ j, IsQuotientModification Q (I j) h (D j)) ∧
    (∀ j, ∃ s : QuotientOneStepFiber Q h,
      s.1 = I j ∧ quotientFiberDefectSupport Q h s = D j) ∧
    axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) =
      combineQuotientPatches Q h D I := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let I : Fin F.card → Cube → Bool :=
    fun j => axisRotatedConfig i (e j).1.configuration
  have hmod (j : Fin F.card) : IsQuotientModification Q (I j) h (D j) := by
    have hEq : axisQuotientPeriodicHeight (e j).1 = h := by
      apply Subtype.ext
      exact hheight (e j).1 (e j).2
    simpa only [Q, D, I, hEq] using
      axisTorusDefect_quotientModification (e j).1
  have hbridge :
      axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) =
        combineQuotientPatches Q h D I := by
    by_cases hFn : F.Nonempty
    · obtain ⟨d₀, hd₀⟩ := hFn
      have hEq : axisQuotientPeriodicHeight d₀ = h := by
        apply Subtype.ext
        exact hheight d₀ hd₀
      have hold := combineAxisDefectFamily_rotated_eq_combineQuotientPatches
        F hF e ⟨d₀, hd₀⟩
      simpa only [Q, D, I, hEq] using hold
    · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFn
      funext c
      have hsrc : combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF = φ := by
        funext x
        simp [combineAxisDefectFamily, hFempty]
      have hquot : combineQuotientPatches Q h D I = sosSpin h.1 := by
        funext x
        simp [combineQuotientPatches, hFempty]
      rw [hsrc, hquot]
      exact congrFun href c
  dsimp [Q, D, I]
  refine ⟨?_, ?_, ?_, hmod, ?_, hbridge⟩
  · intro j
    obtain ⟨x, hx⟩ := hnonempty (e j).1 (e j).2
    refine ⟨cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm x, ?_⟩
    change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm x) ∈
        (e j).1.support
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
    exact hx
  · intro j
    exact (e j).1.connected
  · exact axisDefectFamily_quotientSeparatedSupports F hF e
  · intro j
    refine ⟨⟨I j, ⟨(hmod j).1, (hmod j).2.1, (hmod j).2.2.1⟩⟩, rfl, ?_⟩
    exact quotientFiberDefectSupport_eq_of_modification Q h (I j) (D j) (hmod j)

end TiltedIsing.Impl.Sos

end
