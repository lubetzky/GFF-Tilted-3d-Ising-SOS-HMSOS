-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelExhaustionCarrier
public import TiltedIsing.Impl.Ising.ContourKernelExhaustionSteps
public import TiltedIsing.Impl.Ising.ContourKernelDeletion
public import TiltedIsing.Impl.Ising.MatchingCylinderCarrierEquiv
public import TiltedIsing.Impl.Ising.MatchingCylinderBudgets
public import TiltedIsing.Impl.Probability.JointLimit

import Mathlib.Tactic

/-! # Concrete matching-cylinder contour-kernel exhaustion

This module builds the actual fixed-reference finite-height laws from the compatible contour
gas. The exhaustion is the increasing cutoff proved in `ContourKernelExhaustionCarrier`.
Source: the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private instance matchingSectorConcreteCube_countable : Countable Cube := by
  dsimp [Cube]
  infer_instance

private instance matchingSectorConcreteCubeClass_countable (L : AddSubgroup Cube) :
    Countable (CubeClass L) := by
  exact QuotientAddGroup.mk_surjective.countable

/-- The spin field obtained by XORing the fillings in a contour family into the fixed reference.
Source: §6.6.1 [`sec:ising-bubbles`]. -/
@[expose] def matchingSectorReconstructSpin
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (X : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool :=
  fun v => Bool.xor (reference v)
    (decide (((X.filter fun γ => filling γ v = true).card % 2) = 1))

/-- The PMF of the reconstructed spin field for the `m`th finite compatible contour gas. -/
@[expose] def matchingSectorFixedReferenceSpinPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    PMF (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  exact (lawPMF (finiteLaw (G := G) z
    (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))).map fun F =>
      matchingSectorReconstructSpin reference F.val.val

/-- The concrete finite-height spin law on a fixed matching cylinder. -/
@[expose] def matchingSectorFixedReferenceSpinMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Measure (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :=
  (matchingSectorFixedReferenceSpinPMF β n Θ₁ Θ₂ M m reference).toMeasure

instance matchingSectorFixedReferenceSpinMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    IsProbabilityMeasure
      (matchingSectorFixedReferenceSpinMeasure β n Θ₁ Θ₂ M m reference) := by
  unfold matchingSectorFixedReferenceSpinMeasure
  infer_instance

/-- The auxiliary empty base coordinate used to place a fixed-reference kernel in the
countable-window limit theorem. The reference itself remains the explicit parameter of every
finite gas law. -/
@[expose] def matchingSectorTrivialBase : Empty → Bool := Empty.elim

/-- A concrete contour-kernel cutoff paired with the trivial auxiliary base coordinate. -/
@[expose] def matchingSectorFixedReferenceJointMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Measure ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)) :=
  (matchingSectorFixedReferenceSpinMeasure β n Θ₁ Θ₂ M m reference).map
    (fun s => (s, matchingSectorTrivialBase))

instance matchingSectorFixedReferenceJointMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    IsProbabilityMeasure
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) := by
  unfold matchingSectorFixedReferenceJointMeasure
  infer_instance

/-- The local spin law from the fixed common restricted gas. -/
@[expose] def matchingSectorFixedReferenceLocalWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    PMF (A → Bool) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  exact (lawPMF (finiteLaw (G := G) z U)).map fun F =>
    fun v => matchingSectorReconstructSpin reference F.val.val v

/-- The finite restricted spin-window law is a probability measure. -/
@[expose] def matchingSectorFixedReferenceLocalWindowMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) : Measure (A → Bool) :=
  (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference A r).toMeasure

instance matchingSectorFixedReferenceLocalWindowMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    IsProbabilityMeasure
      (matchingSectorFixedReferenceLocalWindowMeasure β n Θ₁ Θ₂ M reference A r) := by
  unfold matchingSectorFixedReferenceLocalWindowMeasure
  infer_instance

/-- The cutoff spin window as a PMF, obtained by restricting the full reconstructed field. -/
@[expose] def matchingSectorFixedReferenceCutoffWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) : PMF (A → Bool) :=
  (matchingSectorFixedReferenceSpinPMF β n Θ₁ Θ₂ M m reference).map A.restrict

/-- The constant conditional kernel of a finite cutoff, given the trivial base coordinate. -/
@[expose] noncomputable def matchingSectorFixedReferenceCutoffKernel
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    Kernel (Empty → Bool) (A → Bool) :=
  Kernel.const _ (matchingSectorFixedReferenceCutoffWindowPMF
    β n Θ₁ Θ₂ M m reference A).toMeasure

instance matchingSectorFixedReferenceCutoffKernel_markov
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    IsMarkovKernel
      (matchingSectorFixedReferenceCutoffKernel β n Θ₁ Θ₂ M m reference A) := by
  unfold matchingSectorFixedReferenceCutoffKernel
  infer_instance

/-- The cutoff joint law factors over the empty reference coordinate and its finite-window
contour-gas marginal. This is the concrete finite-height disintegration for `JointLimit`. -/
theorem matchingSectorFixedReferenceCutoffFactorization
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference).map
        (fun p => (p.2, A.restrict p.1)) =
      ((matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference).map Prod.snd) ⊗ₘ
        matchingSectorFixedReferenceCutoffKernel β n Θ₁ Θ₂ M m reference A := by
  classical
  let spin := matchingSectorFixedReferenceSpinMeasure β n Θ₁ Θ₂ M m reference
  let base := matchingSectorTrivialBase
  have hrestr : Measurable
      (fun s : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) => A.restrict s) := by
    refine measurable_pi_iff.mpr ?_
    intro v
    exact measurable_pi_apply v.1
  have hspinWindow : spin.map (fun s => A.restrict s) =
      (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
    unfold spin matchingSectorFixedReferenceSpinMeasure
    rw [PMF.toMeasure_map (fun s => A.restrict s)
      (matchingSectorFixedReferenceSpinPMF β n Θ₁ Θ₂ M m reference) hrestr]
    rfl
  have hbase :
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference).map Prod.snd =
        Measure.dirac base := by
    unfold matchingSectorFixedReferenceJointMeasure
    rw [Measure.map_map measurable_snd measurable_prodMk_right]
    simp [base, Function.comp_def]
  have hwindow :
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference).map
        (fun p => (p.2, A.restrict p.1)) =
          (Measure.dirac base).prod
            (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
    unfold matchingSectorFixedReferenceJointMeasure
    calc
      Measure.map (fun p => (p.2, A.restrict p.1))
          (Measure.map (fun s => (s, base)) spin) =
          Measure.map (fun s => (base, A.restrict s)) spin := by
        calc
          _ = Measure.map ((fun p => (p.2, A.restrict p.1)) ∘
                (fun s => (s, base))) spin :=
              Measure.map_map
                (Measurable.prodMk measurable_snd (hrestr.comp measurable_fst))
                measurable_prodMk_right
          _ = _ := by rfl
      _ = (Measure.map (fun s => A.restrict s) spin).map (Prod.mk base) := by
        simpa only [Function.comp_def] using
          (Measure.map_map measurable_prodMk_left hrestr).symm
      _ = (Measure.dirac base).prod
          (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
        rw [hspinWindow, Measure.dirac_prod]
  calc
    _ = (Measure.dirac base).prod
          (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
      simpa [base] using hwindow
    _ = ((matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference).map Prod.snd) ⊗ₘ
          matchingSectorFixedReferenceCutoffKernel β n Θ₁ Θ₂ M m reference A := by
      rw [hbase]
      simp [matchingSectorFixedReferenceCutoffKernel, Measure.compProd_const]

/-- The common restricted gas kernel used to approximate the cutoff conditional laws. -/
@[expose] noncomputable def matchingSectorFixedReferenceLocalKernel
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Kernel (Empty → Bool) (A → Bool) :=
  Kernel.const _ (matchingSectorFixedReferenceLocalWindowMeasure
    β n Θ₁ Θ₂ M reference A r)

instance matchingSectorFixedReferenceLocalKernel_markov
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    IsMarkovKernel (matchingSectorFixedReferenceLocalKernel
      β n Θ₁ Θ₂ M reference A r) := by
  unfold matchingSectorFixedReferenceLocalKernel
  infer_instance

/-- The law of any finite-state observable under a finite allowed contour gas. -/
@[expose] def finiteGasObservablePMF {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier} {Ω : Type*}
    (π : Law z L) (f : Finset G.Carrier → Ω) : PMF Ω :=
  (lawPMF π).map fun F => f F.val.val

/-- The source event corresponding to an observable event of the sampled gas family. -/
@[expose] def finiteGasObservableEvent {G : ContourGasCarrier} {Ω : Type*}
    (f : Finset G.Carrier → Ω) (E : Set Ω) : Set (Finset G.Carrier) :=
  {X | f X ∈ E}

/-- An atom of a mapped gas law has the source expectation of its event indicator. -/
theorem finiteGasObservable_atom_eq_expectation {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (π : Law z L) (f : Finset G.Carrier → Ω) (x : Ω) :
    (finiteGasObservablePMF π f).toMeasure.real {x} =
      expectation π (eventObservable (finiteGasObservableEvent f {x})) := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rw [finiteGasObservablePMF, PMF.map_apply]
  rw [ENNReal.tsum_toReal_eq (fun F => by
    by_cases h : x = f F.val.val
    · simp [h, (lawPMF π).apply_ne_top]
    · simp [h])]
  unfold ContourGas.expectation
  apply tsum_congr
  intro F
  by_cases h : x = f F.val.val
  · simp [ContourGas.probability, ContourGas.eventObservable,
      finiteGasObservableEvent, h, eq_comm]
  · simp [ContourGas.probability, ContourGas.eventObservable,
      finiteGasObservableEvent, h, eq_comm]

/-- The finite-window contour-spin law is the observable law for the filling parity. -/
@[expose] def matchingSectorFiniteGasWindowPMF
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) : PMF (A → Bool) :=
  finiteGasObservablePMF π (contourWindowSpins reference A)

/-- The event-sup switching norm controls full total variation of finite spin-window laws.
Summing the atom bounds costs the number of possible window configurations. -/
theorem matchingSectorFiniteGasWindowTV_le_jointLimitTV
    {n Θ₁ Θ₂ : ℕ+} {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (ρ : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    jointLimitTV
      (finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure ≤
        (Fintype.card (A → Bool) : ℝ) * contourWindowTV π ρ reference A := by
  classical
  have hatom (x : A → Bool) :
      |(finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure.real {x} -
        (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure.real {x}| ≤
          contourWindowTV π ρ reference A := by
    calc
      _ = |expectation π (eventObservable
          (finiteGasObservableEvent (contourWindowSpins reference A) {x})) -
        expectation ρ (eventObservable
          (finiteGasObservableEvent (contourWindowSpins reference A) {x}))| := by
          rw [finiteGasObservable_atom_eq_expectation π (contourWindowSpins reference A) x,
            finiteGasObservable_atom_eq_expectation ρ (contourWindowSpins reference A) x]
      _ = |expectation π (eventObservable (contourSpinEvent reference A {x})) -
          expectation ρ (eventObservable (contourSpinEvent reference A {x}))| := by
          congr 3 <;> ext X <;> rfl
      _ ≤ contourWindowTV π ρ reference A :=
        matchingSectorContourWindowTV_event_le π ρ reference A ({x} : Set (A → Bool))
  unfold jointLimitTV
  rw [tsum_fintype]
  have hsum :
      (∑ x : A → Bool,
        |(finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure.real {x} -
          (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure.real {x}|) ≤
        ∑ x : A → Bool, contourWindowTV π ρ reference A := by
    exact Finset.sum_le_sum (fun x hx => hatom x)
  have hconst :
      (∑ x : A → Bool, contourWindowTV π ρ reference A) =
        (Fintype.card (A → Bool) : ℝ) * contourWindowTV π ρ reference A := by
    simp
  exact hsum.trans_eq hconst

/- Statement — `matchingSectorFiniteGasWindowTV_le_jointLimitTV`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; finite-state conversion used in the concrete local
limit construction).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteGasWindowTV_le_jointLimitTV
    {n Θ₁ Θ₂ : ℕ+} {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {β : ℝ} {S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M)}
    (π : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (ρ : Law (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (contourBoltzmannActivity β)
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    jointLimitTV
      (finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure ≤
        (Fintype.card (A → Bool) : ℝ) * contourWindowTV π ρ reference A
```

- `π` and `ρ` are the finite contour gases; `reference` and `A` fix the interface and window.
- The conclusion converts the event-probability supremum to the full `ℓ¹` total variation by
  summing over the finite spin state space. This is a helper, not a source node. -/

/-- The full spin law and its finite-window marginal are the gas sample followed by filling
reconstruction and restriction (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorFixedReferenceCutoffWindowPMF_eq_finiteGas
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A =
      matchingSectorFiniteGasWindowPMF
        (ContourGas.finiteLaw
          (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β)
          (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))
        reference A := by
  classical
  change ((lawPMF
      (ContourGas.finiteLaw
        (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M))
        (contourBoltzmannActivity β)
        (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))).map
      (fun F => matchingSectorReconstructSpin reference F.val.val)).map A.restrict =
    (lawPMF
      (ContourGas.finiteLaw
        (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M))
        (contourBoltzmannActivity β)
        (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))).map
      (fun F => contourWindowSpins reference A F.val.val)
  rw [PMF.map_comp]
  rfl

/-- The common restricted contour law is the finite gas on the local compatible family, pushed
forward by filling parity (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalWindowPMF_eq_finiteGas
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference A r =
      matchingSectorFiniteGasWindowPMF
        (ContourGas.finiteLaw
          (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β)
          (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r))
        reference A := by
  classical
  unfold matchingSectorFixedReferenceLocalWindowPMF
  unfold matchingSectorFiniteGasWindowPMF finiteGasObservablePMF
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  change (lawPMF (ContourGas.finiteLaw (G := G) z U)).map
      (fun F => fun v : A => matchingSectorReconstructSpin reference F.val.val v) =
    (lawPMF (ContourGas.finiteLaw (G := G) z U)).map
      (fun F => contourWindowSpins reference A F.val.val)
  rfl

/-- A cutoff spin window is close to the common restricted-gas window once the latter's
contours occur in that cutoff. This is the one-cutoff form of the source's switching estimate
used as the annealed kernel input for the local limit. -/
theorem matchingSectorFixedReferenceCutoffWindowTV_local
    : ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (r m : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
            jointLimitTV
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
              (matchingSectorFixedReferenceLocalWindowMeasure
                β n Θ₁ Θ₂ M reference A r) ≤
              (Fintype.card (A → Bool) : ℝ) *
                (C * (A.card : ℝ) * Real.exp (-c * β * r)) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hrestricted⟩ := isingContourKernel_restrictedGasTV
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m hlocal
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  have hnear : matchingSectorContoursNear n Θ₁ Θ₂ M S A r = U :=
    matchingSectorContoursNear_fixedInterfaceCutoff_eq
      n Θ₁ Θ₂ M reference A r m hlocal
  have hgas := hrestricted β hβ n Θ₁ Θ₂ M S r A reference
  have htv := matchingSectorFiniteGasWindowTV_le_jointLimitTV
    (ContourGas.finiteLaw (G := G) z S) (ContourGas.finiteLaw (G := G) z U)
    reference A
  unfold matchingSectorFixedReferenceLocalWindowMeasure
  rw [matchingSectorFixedReferenceCutoffWindowPMF_eq_finiteGas,
    matchingSectorFixedReferenceLocalWindowPMF_eq_finiteGas]
  change jointLimitTV
      (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z S)
        (contourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z U)
        (contourWindowSpins reference A)).toMeasure ≤ _
  have hbound : contourWindowTV
      (ContourGas.finiteLaw (G := G) z S)
      (ContourGas.finiteLaw (G := G) z U) reference A ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    simpa [G, z, S, U, hnear] using hgas
  exact htv.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

/-- The concrete cutoff window laws form a total-variation Cauchy sequence. This is the
finite-window consequence of the two-cutoff estimate in `ContourKernelExhaustionCarrier` and
the finite-state conversion lemma above (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceCutoffWindowTV_twoCutoffs :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (r m k : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference →
            jointLimitTV
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M k reference A).toMeasure ≤
                (Fintype.card (A → Bool) : ℝ) *
                  (2 * C * (A.card : ℝ) * Real.exp (-c * β * r)) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hbound⟩ :=
    matchingSectorFixedInterfaceFiniteGasWindowTV_twoCutoffs
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m k hm hk
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let T := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference
  rw [matchingSectorFixedReferenceCutoffWindowPMF_eq_finiteGas,
    matchingSectorFixedReferenceCutoffWindowPMF_eq_finiteGas]
  change jointLimitTV
      (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z S)
        (contourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z T)
        (contourWindowSpins reference A)).toMeasure ≤ _
  have htv := matchingSectorFiniteGasWindowTV_le_jointLimitTV
    (ContourGas.finiteLaw (G := G) z S) (ContourGas.finiteLaw (G := G) z T) reference A
  have hgas := hbound β hβ n Θ₁ Θ₂ M reference A r m k hm hk
  have hcard : 0 ≤ (Fintype.card (A → Bool) : ℝ) := Nat.cast_nonneg _
  exact htv.trans (mul_le_mul_of_nonneg_left hgas hcard)

/-- Compatible contour cutoffs remain nested along the integer-box exhaustion. -/
theorem matchingSectorFixedInterfaceCutoff_mono
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    {m k : ℕ} (hmk : m ≤ k) :
    matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference ⊆
      matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference := by
  intro γ hγ
  rw [matchingSectorFixedInterfaceCutoff, Finset.mem_filter] at hγ ⊢
  exact ⟨matchingSectorHeightExhaustionCutoff_mono n Θ₁ Θ₂ M hmk hγ.1, hγ.2⟩

/-- The concrete fixed-interface spin-window measures are Cauchy in full total variation.
This is the Cauchy input used to construct the limiting finite-window law from the actual
exhaustion, without storing a switching estimate in an auxiliary data structure
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceCutoffWindow_cauchy
    : ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k ≥ m₀,
            jointLimitTV
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M k reference A).toMeasure < ε := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, htwo⟩ :=
    matchingSectorFixedReferenceCutoffWindowTV_twoCutoffs
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A ε hε
  have hβpos : 0 < β := lt_of_lt_of_le hβ₀ hβ
  let N : ℝ := (Fintype.card (A → Bool) : ℝ)
  let D : ℝ := N * (2 * C * (A.card : ℝ))
  let q : ℝ := c * β
  have hq : 0 < q := mul_pos hc hβpos
  have hlinear : Tendsto (fun r : ℕ => q * (r : ℝ)) atTop atTop := by
    simpa [q] using (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
  have hexp : Tendsto (fun r : ℕ => Real.exp (-q * (r : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
  have hdec : Tendsto (fun r : ℕ => N *
      (2 * C * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ)))) atTop (𝓝 0) := by
    have heq : (fun r : ℕ => N *
        (2 * C * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ)))) =
        fun r : ℕ => D * Real.exp (-q * (r : ℝ)) := by
      funext r
      calc
        _ = (N * (2 * C * (A.card : ℝ))) *
            Real.exp (-c * β * (r : ℝ)) := by ring
        _ = D * Real.exp (-q * (r : ℝ)) := by
          dsimp [D, q]
          congr 1
          congr 1
          ring
    rw [heq]
    simpa using hexp.const_mul D
  obtain ⟨r, hr⟩ := (hdec.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨m₀, _hrm₀, hlocal⟩ :=
    matchingSectorFixedInterfaceLocalContours_eventually_subset
      n Θ₁ Θ₂ M reference A r
  refine ⟨m₀, ?_⟩
  intro m hm k hk
  have hlocalm : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      reference A r ⊆ matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference := by
    exact hlocal.trans (matchingSectorFixedInterfaceCutoff_mono n Θ₁ Θ₂ M reference hm)
  have hlocalk : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      reference A r ⊆ matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference := by
    exact hlocal.trans (matchingSectorFixedInterfaceCutoff_mono n Θ₁ Θ₂ M reference hk)
  have htv := htwo β hβ n Θ₁ Θ₂ M reference A r m k hlocalm hlocalk
  calc
    _ ≤ N * (2 * C * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ))) := by
      simpa [N] using htv
    _ < ε := hr

/- Statement — `matchingSectorFixedReferenceCutoffWindow_cauchy`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceCutoffWindow_cauchy
    : ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k ≥ m₀,
            jointLimitTV
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M k reference A).toMeasure < ε
```

- The fixed reference, finite window and inverse temperature are explicit parameters.
- The two cutoff indices tend to infinity together in the Cauchy conclusion.
- The proof chooses a radius from the exponential two-cutoff estimate and uses the concrete
  coordinate-box exhaustion to include the shared restricted gas in both cutoffs.
-/

/- Statement — `matchingSectorFixedReferenceCutoffWindowTV_twoCutoffs`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceCutoffWindowTV_twoCutoffs :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (r m k : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference →
            jointLimitTV
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
              (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M k reference A).toMeasure ≤
                (Fintype.card (A → Bool) : ℝ) *
                  (2 * C * (A.card : ℝ) * Real.exp (-c * β * r))
```

- The coordinate-box cutoff sequence and common restricted contour family are the cutoffs and
  shared law from the proof of Proposition 6.25 [`prop:ising-contour-kernel`].
- The exponential estimate, with constants uniform in interface, window, cutoff and period,
  is the conclusion.
- The factor `Fintype.card (A → Bool)` converts the source event-supremum convention to the
  full-ℓ¹ total variation used by `JointLimit`.
-/

theorem matchingSectorConcreteMass_hasSum {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] : HasSum (fun a => μ.real {a}) 1 := by
  have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (fun a => μ.toPMF.apply_ne_top a), μ.toPMF.tsum_coe] at h
  simpa [Measure.real, Measure.toPMF_apply] using h

theorem matchingSectorConcreteTV_nonneg {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : 0 ≤ jointLimitTV μ ν :=
  tsum_nonneg fun _ => abs_nonneg _

theorem matchingSectorConcreteTV_ofReal {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (jointLimitTV μ ν) =
      ∑' a, ‖μ.real {a} - ν.real {a}‖ₑ := by
  rw [jointLimitTV,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
      (((matchingSectorConcreteMass_hasSum μ).summable.sub
        (matchingSectorConcreteMass_hasSum ν).summable).abs)]
  simp only [← Real.norm_eq_abs, ofReal_norm]

theorem matchingSectorConcreteTV_le_two {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jointLimitTV μ ν ≤ 2 := by
  have hμ := matchingSectorConcreteMass_hasSum μ
  have hν := matchingSectorConcreteMass_hasSum ν
  have hμs : Summable (fun a => μ.real {a}) := hμ.summable
  have hνs : Summable (fun a => ν.real {a}) := hν.summable
  have habs : Summable (fun a => |μ.real {a} - ν.real {a}|) := (hμs.sub hνs).abs
  calc
    jointLimitTV μ ν ≤ ∑' a, (μ.real {a} + ν.real {a}) :=
      habs.tsum_le_tsum (fun a => by
        have hμa : 0 ≤ μ.real {a} := measureReal_nonneg
        have hνa : 0 ≤ ν.real {a} := measureReal_nonneg
        exact abs_le.mpr ⟨by linarith, by linarith⟩) (hμs.add hνs)
    _ = 2 := by
      rw [hμs.tsum_add hνs, hμ.tsum_eq, hν.tsum_eq]
      norm_num

theorem matchingSectorConcreteTV_kernel_measurable
    {α β : Type*} [Countable β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β]
    (K L : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun a => jointLimitTV (K a) (L a)) := by
  have hm : Measurable (fun a =>
      ∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ) :=
    Measurable.tsum fun b =>
      ((K.measurable_coe (measurableSet_singleton b)).ennreal_toReal.sub
        (L.measurable_coe (measurableSet_singleton b)).ennreal_toReal).enorm
  have heq : (fun a => jointLimitTV (K a) (L a)) =
      (fun a => (∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ).toReal) := by
    funext a
    rw [← matchingSectorConcreteTV_ofReal, ENNReal.toReal_ofReal
      (matchingSectorConcreteTV_nonneg _ _)]
  rw [heq]
  exact hm.ennreal_toReal

/-- All hypotheses passed to the countable-window theorem are derived from the concrete
fixed-reference gas. In particular, the local switching and convergence estimates are proved
here from the restricted-gas bound; they are not stored as assumptions in a carrier. -/
noncomputable def matchingSectorFixedReferenceConcreteJointLimitHypotheses
    (β β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    [Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))]
    (hwindow : ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
      (r m : ℕ),
      matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
        matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
      jointLimitTV
        (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        (matchingSectorFixedReferenceLocalWindowMeasure β n Θ₁ Θ₂ M reference A r) ≤
        (Fintype.card (A → Bool) : ℝ) *
          (C * (A.card : ℝ) * Real.exp (-c * β * r))) :
    JointLimitHypotheses Empty (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) Bool Bool := by
  classical
  let P : ℕ → Measure
      ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)) :=
    fun m => matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference
  let localKernel : (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) →
      ℕ → Kernel (↑(∅ : Finset Empty) → Bool) (A → Bool) :=
    fun A r => Kernel.const _ (matchingSectorFixedReferenceLocalWindowMeasure
      β n Θ₁ Θ₂ M reference A r)
  let δ : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) → ℕ → ℝ :=
    fun A r => (Fintype.card (A → Bool) : ℝ) *
      (C * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ)))
  refine {
    P := P
    probability := fun m =>
      matchingSectorFixedReferenceJointMeasure_probability β n Θ₁ Θ₂ M m reference
    baseLimit := Measure.dirac matchingSectorTrivialBase
    baseProbability := by infer_instance
    baseConverges := ?_
    B := fun _ _ => ∅
    K := localKernel
    markov := by intro A r; infer_instance
    delta := δ
    delta_zero := ?_
    annealed := ?_ }
  · intro C₀ η
    have hC₀empty : C₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      cases i)
    subst C₀
    have hseq : (fun m => P m {p | ∀ i ∈ (∅ : Finset Empty), p.2 i = η i}) =
        fun _ => (1 : ℝ≥0∞) := by
      funext m
      simp [P]
    have hlimit :
        (Measure.dirac matchingSectorTrivialBase)
          {φ | ∀ i ∈ (∅ : Finset Empty), φ i = η i} = 1 := by simp
    rw [hseq, hlimit]
    exact tendsto_const_nhds
  · intro A
    let D : ℝ := (Fintype.card (A → Bool) : ℝ) * (C * (A.card : ℝ))
    let q : ℝ := c * β
    have hq : 0 < q := mul_pos hc (lt_of_lt_of_le hβ₀ hβ)
    have hlinear : Tendsto (fun r : ℕ => q * (r : ℝ)) atTop atTop := by
      simpa [q] using (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
    have hexp : Tendsto (fun r : ℕ => Real.exp (-q * (r : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
    have heq : (fun r : ℕ => δ A r) =
        fun r : ℕ => D * Real.exp (-q * (r : ℝ)) := by
      funext r
      dsimp [δ, D, q]
      rw [show -c * β * (r : ℝ) = -(c * β) * (r : ℝ) by ring]
      ring
    change Tendsto (fun r => δ A r) atTop (𝓝 0)
    rw [heq]
    simpa using hexp.const_mul D
  · intro A r ε hε
    obtain ⟨m₀, hm₀, hlocal⟩ :=
      matchingSectorFixedInterfaceLocalContours_eventually_subset
        n Θ₁ Θ₂ M reference A r
    filter_upwards [eventually_atTop.2 ⟨m₀, fun m hm => hm⟩] with m hm
    letI : IsProbabilityMeasure (P m) := by
      simpa [P] using
        (matchingSectorFixedReferenceJointMeasure_probability β n Θ₁ Θ₂ M m reference)
    let cutoffKernel :=
      matchingSectorFixedReferenceCutoffKernel β n Θ₁ Θ₂ M m reference A
    let localK := localKernel A r
    let localBaseK : Kernel (Empty → Bool) (A → Bool) :=
      Kernel.const _ (matchingSectorFixedReferenceLocalWindowMeasure
        β n Θ₁ Θ₂ M reference A r)
    have hfactor : (P m).map (fun p => (p.2, A.restrict p.1)) =
        ((P m).map Prod.snd) ⊗ₘ cutoffKernel := by
      simpa [P, cutoffKernel] using
        matchingSectorFixedReferenceCutoffFactorization β n Θ₁ Θ₂ M m reference A
    have hid := jointLimitConditional_ae_eq_of_compProdFactorization
      (P m) A cutoffKernel hfactor
    have hid' : ∀ᵐ p ∂P m,
        jointLimitConditional (P m) A p.2 = cutoffKernel p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable hid
    have htv : jointLimitTV
        (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        (matchingSectorFixedReferenceLocalWindowMeasure β n Θ₁ Θ₂ M reference A r) ≤ δ A r := by
      have h := hwindow A r m (hlocal.trans
        (matchingSectorFixedInterfaceCutoff_mono n Θ₁ Θ₂ M reference hm))
      simpa [δ] using h
    have hswitchBase : ∀ᵐ p ∂P m, jointLimitTV
        (jointLimitConditional (P m) A p.2)
        (localBaseK p.2) ≤ δ A r + ε := by
      filter_upwards [hid'] with p hp
      rw [hp]
      have hconst : jointLimitTV (cutoffKernel p.2) (localBaseK p.2) =
          jointLimitTV
            (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
            (matchingSectorFixedReferenceLocalWindowMeasure β n Θ₁ Θ₂ M reference A r) := by
        simp [cutoffKernel, localK, localKernel, localBaseK,
          matchingSectorFixedReferenceCutoffKernel,
          matchingSectorFixedReferenceLocalKernel,
          Kernel.const_apply]
      rw [hconst]
      linarith
    have hswitch : ∀ᵐ p ∂P m, jointLimitTV
        (jointLimitConditional (P m) A p.2)
        (localK ((∅ : Finset Empty).restrict p.2)) ≤ δ A r + ε := by
      filter_upwards [hswitchBase] with p hp
      simpa [localK, localKernel, localBaseK, Kernel.const_apply] using hp
    have hmeas : Measurable (fun p :
        ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)) =>
        jointLimitTV (jointLimitConditional (P m) A p.2) (localBaseK p.2)) := by
      exact (matchingSectorConcreteTV_kernel_measurable
        (jointLimitConditional (P m) A) localBaseK).comp measurable_snd
    have hint : Integrable (fun p :
        ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)) =>
        jointLimitTV (jointLimitConditional (P m) A p.2) (localBaseK p.2)) (P m) := by
      apply Integrable.mono' (integrable_const (2 : ℝ)) hmeas.aestronglyMeasurable
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg
        (matchingSectorConcreteTV_nonneg _ _)]
      exact matchingSectorConcreteTV_le_two _ _
    change (∫ p, jointLimitTV (jointLimitConditional (P m) A p.2)
          (localBaseK p.2) ∂P m) ≤ δ A r + ε
    calc
      _ ≤ ∫ _p, δ A r + ε ∂P m :=
        integral_mono_ae hint (integrable_const _) hswitchBase
      _ = δ A r + ε := by simp

/- Statement — `matchingSectorFixedReferenceConcreteJointLimitHypotheses`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
noncomputable def matchingSectorFixedReferenceConcreteJointLimitHypotheses
    (β β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    JointLimitHypotheses Empty (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) Bool Bool
```

- `β₀,C,c` and their positivity premises are the uniform restricted-gas constants.
- `hβ` is the sufficiently-large-temperature source hypothesis.
- The sequence is the explicit compatible contour gas and filling reconstruction.
- Base convergence is trivial because the auxiliary base index is empty.
- The local kernels are the actual common restricted contour gases.
- The switching and exponential decay fields are derived in this definition from the
  restricted-gas estimate and the concrete exhaustion. -/

/-- The concrete fixed-reference cutoff laws have a unique countable-window local limit. The
annealed hypotheses used to invoke `JointLimit` are the proved definition above, generated from
the actual restricted-gas estimate and the coordinate-box exhaustion
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimit_existsUnique :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          (∃! Q : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Q ∧ jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Q) ∧
          (∀ Q : Measure
              ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Q → jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Q →
            ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (C₀ : Finset Empty),
              Tendsto (fun m => jointLimitTV
                (jointLimitWindowLaw
                  (matchingSectorFixedReferenceJointMeasure
                    β n Θ₁ Θ₂ M m reference) A C₀)
                (jointLimitWindowLaw Q A C₀)) atTop (𝓝 0)) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hbound⟩ :=
    matchingSectorFixedReferenceCutoffWindowTV_local
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference
  letI : Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    matchingSectorConcreteCubeClass_countable _
  let hwindow := fun (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
      (r m : ℕ) (hlocal :
        matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
          matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference) =>
    hbound β hβ n Θ₁ Θ₂ M reference A r m hlocal
  let D := matchingSectorFixedReferenceConcreteJointLimitHypotheses
    β β₀ C c hβ₀ hC hc hβ n Θ₁ Θ₂ M reference hwindow
  have hlimit := isingContourKernel_localLimitExistence_of_jointLimitHypotheses D
  simpa [D, matchingSectorFixedReferenceConcreteJointLimitHypotheses,
    matchingSectorFixedReferenceJointMeasure] using hlimit

/- Statement — `matchingSectorFixedReferenceLocalLimit_existsUnique`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimit_existsUnique :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          (∃! Q : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Q ∧ jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Q) ∧
          (∀ Q : Measure
              ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Q → jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Q →
            ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (C₀ : Finset Empty),
              Tendsto (fun m => jointLimitTV
                (jointLimitWindowLaw
                  (matchingSectorFixedReferenceJointMeasure
                    β n Θ₁ Θ₂ M m reference) A C₀)
                (jointLimitWindowLaw Q A C₀)) atTop (𝓝 0))
```

- `β₀,C,c` and their positivity are uniform restricted-gas constants.
- `β≥β₀`, the cylinder sector, and the fixed reference are the source's low-temperature
  regime and conditional interface parameters.
- The unique `Q` is the global spin law paired with the trivial empty base; local uniqueness is
  `jointLimitLocally`.
- Every finite spin window converges in full total variation to the corresponding marginal of
  `Q`; the empty base window is included to keep the limit construction countably indexed.
- This declaration proves spin-law existence and uniqueness. The source's separate local contour
  family limit and its almost-sure finite-filling parity reconstruction still need their
  contour-coordinate/tail statements. -/

noncomputable def matchingSectorFixedReferenceLocalLimitThreshold : ℝ :=
  Classical.choose matchingSectorFixedReferenceLocalLimit_existsUnique

noncomputable def matchingSectorFixedReferenceLocalLimitTVConstant : ℝ :=
  Classical.choose
    (Classical.choose_spec matchingSectorFixedReferenceLocalLimit_existsUnique)

noncomputable def matchingSectorFixedReferenceLocalLimitDecayRate : ℝ :=
  Classical.choose
    (Classical.choose_spec
      (Classical.choose_spec matchingSectorFixedReferenceLocalLimit_existsUnique))

theorem matchingSectorFixedReferenceLocalLimitConstants_spec :
    0 < matchingSectorFixedReferenceLocalLimitThreshold ∧
    0 < matchingSectorFixedReferenceLocalLimitTVConstant ∧
    0 < matchingSectorFixedReferenceLocalLimitDecayRate ∧
    (∀ β : ℝ, matchingSectorFixedReferenceLocalLimitThreshold ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
        (∃! Q : Measure
          ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
          IsProbabilityMeasure Q ∧ jointLimitLocally
            (fun m => matchingSectorFixedReferenceJointMeasure
              β n Θ₁ Θ₂ M m reference) Q) ∧
        (∀ Q : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
          IsProbabilityMeasure Q → jointLimitLocally
            (fun m => matchingSectorFixedReferenceJointMeasure
              β n Θ₁ Θ₂ M m reference) Q →
          ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
            (C₀ : Finset Empty),
            Tendsto (fun m => jointLimitTV
              (jointLimitWindowLaw
                (matchingSectorFixedReferenceJointMeasure
                  β n Θ₁ Θ₂ M m reference) A C₀)
              (jointLimitWindowLaw Q A C₀)) atTop (𝓝 0))) := by
  exact Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec matchingSectorFixedReferenceLocalLimit_existsUnique))

/-- The selected countable-window probability law obtained from the concrete compatible-gas
height exhaustion. Uniqueness ensures it does not depend on a subsequence. -/
noncomputable def matchingSectorFixedReferenceLocalLimitJointMeasure
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Measure
      ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)) :=
  Classical.choose
    ((matchingSectorFixedReferenceLocalLimitConstants_spec.2.2.2
      β hβ n Θ₁ Θ₂ M reference).1).exists

theorem matchingSectorFixedReferenceLocalLimitJointMeasure_probability
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    IsProbabilityMeasure
      (matchingSectorFixedReferenceLocalLimitJointMeasure
        β hβ n Θ₁ Θ₂ M reference) := by
  exact (Classical.choose_spec
    ((matchingSectorFixedReferenceLocalLimitConstants_spec.2.2.2
      β hβ n Θ₁ Θ₂ M reference).1).exists).1

/-- The fixed-reference local limit kernel, obtained by taking the spin marginal of the unique
global spin/base law. The base is the one-point empty-coordinate configuration. Source: the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
noncomputable def matchingSectorFixedReferenceLocalLimitKernel
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Kernel (Empty → Bool) (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :=
  Kernel.const _ ((matchingSectorFixedReferenceLocalLimitJointMeasure
    β hβ n Θ₁ Θ₂ M reference).map Prod.fst)

instance matchingSectorFixedReferenceLocalLimitKernel_markov
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    IsMarkovKernel (matchingSectorFixedReferenceLocalLimitKernel
      β hβ n Θ₁ Θ₂ M reference) := by
  letI : IsProbabilityMeasure
      (matchingSectorFixedReferenceLocalLimitJointMeasure
        β hβ n Θ₁ Θ₂ M reference) :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability
      β hβ n Θ₁ Θ₂ M reference
  unfold matchingSectorFixedReferenceLocalLimitKernel
  infer_instance

/-- Every finite spin window of the concrete cutoff sequence converges in full total variation
to the corresponding window of the selected global limit law. Since the auxiliary coordinate is
empty, this is exactly the fixed-reference spin-kernel convergence
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimitKernel_windowConverges
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    Tendsto (fun m => jointLimitTV
      (jointLimitWindowLaw
        (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
      (jointLimitWindowLaw
        (matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference) A ∅))
      atTop (𝓝 0) := by
  let Q := matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference
  letI : Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    matchingSectorConcreteCubeClass_countable _
  letI : ∀ m, IsProbabilityMeasure
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) :=
    fun m => matchingSectorFixedReferenceJointMeasure_probability
      β n Θ₁ Θ₂ M m reference
  letI : IsProbabilityMeasure Q :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability
      β hβ n Θ₁ Θ₂ M reference
  have hlocal : jointLimitLocally
      (fun m => matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) Q := by
    exact (Classical.choose_spec
      ((matchingSectorFixedReferenceLocalLimitConstants_spec.2.2.2
        β hβ n Θ₁ Θ₂ M reference).1).exists).2
  exact jointLimitTV_of_locally
    (fun m => matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference)
    Q hlocal A ∅

/-- Removing the exponentially small tail from the fixed-cube filling budget gives a uniform
large-contour activity estimate. This is the numerical part of the simultaneous reconstruction
step (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]); the separate deletion lemma converts it to an
occurrence-probability bound. -/
theorem matchingCylinderFillingTail_activity_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (β : ℝ), 1000000 ≤ β →
        ∀ (v : MatchingCylinderCube
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
          (m : ℕ),
          (∑' γ : {γ : MatchingCylinderContour
              (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) //
                γ.filling v = true},
            if m < matchingCylinderContourSize γ.1 then
              ENNReal.ofReal (matchingCylinderContourActivity β γ.1) else 0) ≤
            ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) * β)) := by
  obtain ⟨C, c, hC, hc, hbudget⟩ := isingFillingBudget
  refine ⟨C, 1 / 8, hC, by norm_num, ?_⟩
  intro n Θ₁ Θ₂ M β hβ v m
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let F : Set (MatchingCylinderContour P) := {γ | γ.filling v = true}
  let q : ℝ := Real.exp (-β / 8 * (m : ℝ))
  have hβ0 : 0 ≤ β := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hlarge (γ : {γ : MatchingCylinderContour P // γ ∈ F})
      (hγ : m < matchingCylinderContourSize γ.1) :
      ENNReal.ofReal (matchingCylinderContourActivity β γ.1) ≤
        ENNReal.ofReal q *
          matchingCylinderWeightedActivity β (matchingCylinderContourSize γ.1) := by
    let s : ℝ := matchingCylinderContourSize γ.1
    have hs : (m : ℝ) ≤ s := by
      dsimp [s]
      exact_mod_cast Nat.le_of_lt hγ
    have hspos : 1 ≤ s := by
      dsimp [s]
      have hpos : 0 < matchingCylinderContourSize γ.1 := by
        unfold matchingCylinderContourSize
        exact (Set.ncard_pos γ.1.boundary_finite).2 γ.1.boundary_nonempty
      exact_mod_cast hpos
    have hexp : 1 ≤ Real.exp (β / 8 * (s - (m : ℝ))) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have hweight : 1 ≤ Real.exp (β / 8 * (s - (m : ℝ))) * s := by
      simpa using mul_le_mul hexp hspos (by norm_num) (by positivity)
    have hfactor :
        q *
            (Real.exp (-β * s) * Real.exp (β / 8 * s) * s) =
          Real.exp (-β * s) *
            (Real.exp (β / 8 * (s - (m : ℝ))) * s) := by
      have harg : (-β / 8 * (m : ℝ)) + (-β * s) + β / 8 * s =
          -β * s + β / 8 * (s - (m : ℝ)) := by ring
      calc
        _ = (Real.exp (-β / 8 * (m : ℝ)) *
              Real.exp (-β * s) * Real.exp (β / 8 * s)) * s := by
          dsimp [q]
          ring
        _ = (Real.exp ((-β / 8 * (m : ℝ)) + (-β * s)) *
              Real.exp (β / 8 * s)) * s := by
          rw [← Real.exp_add]
        _ = Real.exp ((-β / 8 * (m : ℝ)) + (-β * s) + β / 8 * s) * s := by
          rw [← Real.exp_add]
        _ = Real.exp (-β * s + β / 8 * (s - (m : ℝ))) * s := by rw [harg]
        _ = _ := by rw [Real.exp_add]; ring
    have hreal : Real.exp (-β * s) ≤
        q * (Real.exp (-β * s) * Real.exp (β / 8 * s) * s) := by
      calc
        _ = Real.exp (-β * s) * 1 := by ring
        _ ≤ Real.exp (-β * s) *
            (Real.exp (β / 8 * (s - (m : ℝ))) * s) :=
          mul_le_mul_of_nonneg_left hweight (Real.exp_nonneg _)
        _ = _ := hfactor.symm
    have hmul : ENNReal.ofReal (q *
        (Real.exp (-β * s) * Real.exp (β / 8 * s) * s)) =
        ENNReal.ofReal q *
          matchingCylinderWeightedActivity β (matchingCylinderContourSize γ.1) := by
      rw [matchingCylinderWeightedActivity, ← ENNReal.ofReal_mul hq0]
    change ENNReal.ofReal (Real.exp (-β * s)) ≤ _
    rw [← hmul]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum :
      (∑' γ : {γ : MatchingCylinderContour P // γ ∈ F},
        if m < matchingCylinderContourSize γ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β γ.1) else 0) ≤
        ENNReal.ofReal q * (∑' γ : {γ : MatchingCylinderContour P // γ ∈ F},
          matchingCylinderWeightedActivity β (matchingCylinderContourSize γ.1)) := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro γ
    by_cases hγ : m < matchingCylinderContourSize γ.1
    · rw [if_pos hγ]
      exact hlarge γ hγ
    · simp only [if_neg hγ]
      exact bot_le
  have hbudget' := hbudget n Θ₁ Θ₂ M β hβ v
  have hexp_le : Real.exp (-c * β) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : -c ≤ 0) hβ0)
  have hrealbud : q * (C * Real.exp (-c * β)) ≤ C * q := by
    dsimp [q]
    calc
      _ = C * Real.exp (-β / 8 * (m : ℝ)) * Real.exp (-c * β) := by ring
      _ ≤ C * Real.exp (-β / 8 * (m : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  have hqexp : q = Real.exp (-((1 / 8 : ℝ) * (m : ℝ) * β)) := by
    dsimp [q]
    congr 1
    ring
  have hExpEq : Real.exp (-((1 / 8 : ℝ) * (m : ℝ) * β)) =
      Real.exp (-(1 / 8 : ℝ) * (m : ℝ) * β) := by
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal q * matchingCylinderFillingSum n Θ₁ Θ₂ M β v := by
      simpa [P, F, matchingCylinderFillingSum] using hsum
    _ ≤ ENNReal.ofReal q * ENNReal.ofReal (C * Real.exp (-c * β)) :=
      mul_le_mul_of_nonneg_left hbudget' (show 0 ≤ ENNReal.ofReal q from bot_le)
    _ = ENNReal.ofReal (q * (C * Real.exp (-c * β))) :=
      (ENNReal.ofReal_mul hq0).symm
    _ ≤ ENNReal.ofReal (C * q) := ENNReal.ofReal_le_ofReal hrealbud
    _ = ENNReal.ofReal (C * Real.exp (-((1 / 8 : ℝ) * (m : ℝ) * β))) :=
      congrArg (fun x : ℝ => ENNReal.ofReal (C * x)) hqexp
    _ ≤ ENNReal.ofReal (C * Real.exp (-(1 / 8 : ℝ) * (m : ℝ) * β)) :=
      le_of_eq (congrArg (fun x : ℝ => ENNReal.ofReal (C * x)) hExpEq)

/-- Deletion converts the matching-cylinder filling tail into a uniform occurrence bound for
the concrete finite-height gas (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLargeFilling_occurrence_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (m : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
          let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
            fun γ => contourBoltzmannActivity β γ
          let π := ContourGas.finiteLaw (G := G) z S
          ContourGas.contourFamilyEventMass π
            (fun F => ∃ γ ∈ S, filling γ v = true ∧ m < mass γ ∧ γ ∈ F.val.val) ≤
              ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) * β)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := matchingCylinderFillingTail_activity_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M m reference v
  let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  let π := ContourGas.finiteLaw (G := G) z S
  let Pγ : MatchingSectorContour n Θ₁ Θ₂ M → Prop :=
    fun γ => filling γ v = true ∧ m < mass γ
  let T : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | γ ∈ S ∧ Pγ γ}
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let E := matchingCylinderContourEquiv n Θ₁ Θ₂ M
  let vC : MatchingCylinderCube P := by
    simpa [MatchingCylinderCube, P, contourSectorLattice] using v
  have hvC : vC = v := by rfl
  have hgeomFill (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
      (E γ).filling = filling γ := by
    change (matchingSectorGeometricContour n Θ₁ Θ₂ M γ).filling = filling γ
    rfl
  have hgeomSize (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
      matchingCylinderContourSize (E γ) = mass γ := by
    change matchingCylinderContourSize
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) = mass γ
    exact matchingSectorGeometricContour_size n Θ₁ Θ₂ M γ
  have hsupportFill (δ : MatchingCylinderContour P) :
      filling (E.symm δ) = δ.filling := by
    simpa [E, matchingCylinderContourEquiv] using
      matchingCylinderSupportContour_filling n Θ₁ Θ₂ M δ
  have hsupportSize (δ : MatchingCylinderContour P) :
      mass (E.symm δ) = matchingCylinderContourSize δ := by
    simpa [E, matchingCylinderContourEquiv] using
      matchingCylinderSupportContour_mass n Θ₁ Θ₂ M δ
  let U : Set (MatchingCylinderContour P) :=
    {δ | δ.filling vC = true ∧ E.symm δ ∈ S ∧
      m < matchingCylinderContourSize δ}
  let V : Set (MatchingCylinderContour P) := {δ | δ.filling vC = true}
  have hU : U ⊆ V := by
    intro δ hδ
    exact hδ.1
  have hact (γ : T) :
      (contourBoltzmannActivity β γ.1 : ENNReal) =
        ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1)) := by
    have hreal : activity β γ.1 = matchingCylinderContourActivity β (E γ.1) := by
      calc
        activity β γ.1 = activity β (E.symm (E γ.1)) :=
          congrArg (activity β) (E.left_inv γ.1).symm
        _ = matchingCylinderContourActivity β (E γ.1) :=
          matchingCylinderSupportContour_activity n Θ₁ Θ₂ M β (E γ.1)
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (activity β γ.1) =
      ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1))
    exact congrArg ENNReal.ofReal hreal
  let e : T ≃ U := {
    toFun := fun γ => ⟨E γ.1, by
      refine ⟨?_, ?_, ?_⟩
      · rw [hgeomFill, hvC]
        exact γ.2.2.1
      · rw [E.symm_apply_apply]
        exact γ.2.1
      · rw [hgeomSize]
        exact γ.2.2.2⟩
    invFun := fun δ => ⟨E.symm δ.1, by
      refine ⟨δ.2.2.1, ?_, ?_⟩
      · change filling (E.symm δ.1) vC = true
        rw [hsupportFill]
        exact δ.2.1
      · rw [hsupportSize]
        exact δ.2.2.2⟩
    left_inv := by intro γ; apply Subtype.ext; exact E.left_inv γ.1
    right_inv := by intro δ; apply Subtype.ext; exact E.right_inv δ.1 }
  have hsum :
      (∑' γ : T, (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
        ∑' δ : V,
          if m < matchingCylinderContourSize δ.1 then
            ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 := by
    calc
      _ = ∑' γ : T,
          ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1)) := by
        apply tsum_congr
        intro γ
        exact hact γ
      _ = ∑' δ : U,
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) :=
        calc
          _ = ∑' γ : T,
              ENNReal.ofReal (matchingCylinderContourActivity β (e γ).1) := by
            apply tsum_congr
            intro γ
            rfl
          _ = _ := e.tsum_eq fun δ =>
            ENNReal.ofReal (matchingCylinderContourActivity β δ.1)
      _ = ∑' δ : U, if m < matchingCylinderContourSize δ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 := by
        apply tsum_congr
        intro δ
        simp [U, δ.2.2.2]
      _ ≤ ∑' δ : V, if m < matchingCylinderContourSize δ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 :=
        ENNReal.tsum_mono_subtype
          (fun δ : MatchingCylinderContour P =>
            if m < matchingCylinderContourSize δ then
              ENNReal.ofReal (matchingCylinderContourActivity β δ) else 0) hU
  have hdeletion := ContourGas.contourFamilyEventMass_exists_property_le_sum
    (π := π) S Pγ
  calc
    ContourGas.contourFamilyEventMass π
        (fun F => ∃ γ ∈ S, filling γ v = true ∧ m < mass γ ∧ γ ∈ F.val.val) ≤
        ∑' γ : T, (contourBoltzmannActivity β γ.1 : ENNReal) := by
      have hev :
          (fun F : ContourGas.GasAllowedFamily (G := G)
              (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) =>
            ∃ γ ∈ S, filling γ v = true ∧ m < mass γ ∧ γ ∈ F.val.val) =
          (fun F : ContourGas.GasAllowedFamily (G := G)
              (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) =>
            ∃ γ ∈ S, Pγ γ ∧ γ ∈ F.val.val) := by
        funext F
        apply propext
        constructor
        · rintro ⟨γ, hS, hfill, hmass, hF⟩
          exact ⟨γ, hS, ⟨hfill, hmass⟩, hF⟩
        · rintro ⟨γ, hS, hP, hF⟩
          exact ⟨γ, hS, hP.1, hP.2, hF⟩
      have hdel :
          ContourGas.contourFamilyEventMass π
            (fun F : ContourGas.GasAllowedFamily (G := G)
                (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) =>
              ∃ γ ∈ S, Pγ γ ∧ γ ∈ F.val.val) ≤
            ∑' γ : T, (contourBoltzmannActivity β γ.1 : ENNReal) := by
        exact hdeletion
      calc
        ContourGas.contourFamilyEventMass π
            (fun F : ContourGas.GasAllowedFamily (G := G)
                (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) =>
              ∃ γ ∈ S, filling γ v = true ∧ m < mass γ ∧ γ ∈ F.val.val) =
            ContourGas.contourFamilyEventMass π
              (fun F : ContourGas.GasAllowedFamily (G := G)
                  (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) =>
                ∃ γ ∈ S, Pγ γ ∧ γ ∈ F.val.val) :=
          congrArg (ContourGas.contourFamilyEventMass π) hev
        _ ≤ ∑' γ : T, (contourBoltzmannActivity β γ.1 : ENNReal) := hdel
    _ ≤ ∑' δ : V,
        if m < matchingCylinderContourSize δ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 := hsum
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) * β)) := by
      change (∑' δ : {δ : MatchingCylinderContour P // δ.filling vC = true},
          if m < matchingCylinderContourSize δ.1 then
            ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0) ≤ _
      exact htail n Θ₁ Θ₂ M β hβ vC m

/- Statement — `matchingSectorFixedReferenceLargeFilling_occurrence_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLargeFilling_occurrence_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (m : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
          let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
            fun γ => contourBoltzmannActivity β γ
          let π := ContourGas.finiteLaw (G := G) z S
          ContourGas.contourFamilyEventMass π
            (fun F => ∃ γ ∈ S, filling γ v = true ∧ m < mass γ ∧ γ ∈ F.val.val) ≤
              ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) * β))
```

- `C,c` are absolute and precede temperature, periods, sector, reference, cube, and cutoff.
- Deletion bounds the occurrence of a contour of mass greater than `m` filling the fixed cube
  by the infinite-cylinder filling activity tail. -/

/- Statement — `matchingSectorFixedReferenceLocalLimitKernel_windowConverges`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimitKernel_windowConverges
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    Tendsto (fun m => jointLimitTV
      (jointLimitWindowLaw
        (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
      (jointLimitWindowLaw
        (matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference) A ∅))
      atTop (𝓝 0)
```

- `β`, sector `M`, fixed reference, and finite spin window `A` are the parameters.
- The source cutoff is the explicit height-exhaustion index `m`.
- The conclusion is full total-variation convergence of each spin window in the consistent
  global limit; the paired empty coordinate is the one-point auxiliary base. -/

/- Statement — `matchingSectorFixedReferenceLocalLimitKernel`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
noncomputable def matchingSectorFixedReferenceLocalLimitKernel
    (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Kernel (Empty → Bool) (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
```

- `β` is in the uniform low-temperature regime.
- `M` and `reference` specify the matching cylinder and fixed interface.
- The kernel is the spin marginal of the unique concrete exhaustion limit. -/

end TiltedIsing.Impl.Ising
end
