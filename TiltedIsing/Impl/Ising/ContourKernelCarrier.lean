-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.GasRepresentation
public import TiltedIsing.Impl.Ising.ContourKernelSteps
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic

/-!
# Finite contour-gas laws and spin reconstruction

This module constructs the finite height-cutoff probability law that is used in the contour
kernel argument (§6.6.1 [`sec:ising-bubbles`]).  Contour families
are hard-core families avoiding a fixed interface, their weights are products of
`exp (-β |γ|)`, and the spin law is the push-forward under addition of the zero-end fillings
modulo two.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory ProbabilityTheory
open Filter Topology
open TiltedIsing.Impl.Tetris
open scoped BigOperators ENNReal

/-- The full ambient lattice translation group indexing physical translations in the
stationarity clause (the proof of Proposition 6.19 [`prop:physical-interface-law`]). The common-root operation acts on
physical interface histories; it is not itself the fixed site action below. -/
abbrev ContourKernelPhysicalTranslation (n Θ₁ Θ₂ : ℕ+) := Multiplicative Cube

instance contourKernelPhysicalTranslation_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (ContourKernelPhysicalTranslation n Θ₁ Θ₂) := by
  exact Countable.of_equiv Cube Multiplicative.ofAdd

instance (n Θ₁ Θ₂ : ℕ+) : SMul (ContourKernelPhysicalTranslation n Θ₁ Θ₂) Cube where
  smul g c := g.toAdd + c

instance contourKernelPhysicalTranslationAction (n Θ₁ Θ₂ : ℕ+) :
    MulAction (ContourKernelPhysicalTranslation n Θ₁ Θ₂) Cube where
  smul := fun g c => g.toAdd + c
  one_smul := by
    intro c
    exact zero_add c
  mul_smul := by
    intro g h c
    change g.toAdd + h.toAdd + c = g.toAdd + (h.toAdd + c)
    exact add_assoc _ _ _

/-- The ℓ∞ distance between two cubes in the covering lattice. -/
@[expose] def contourKernelCubeDistance (x y : Cube) : ℕ :=
  max (x.1 - y.1).natAbs
    (max (x.2.1 - y.2.1).natAbs (x.2.2 - y.2.2).natAbs)

/-- The unit-cell support of a contour and its filling, lifted to the covering lattice. -/
@[expose] def contourKernelRawFootprint
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : IsingContour n Θ₁ Θ₂ M) : Set Cube :=
  {c | contourFilling n Θ₁ Θ₂ M γ c = true} ∪
    {c | ∃ b ∈ γ.1, c = b.1 ∨ c = b.1 + TiltedIsing.unitVec b.2}

/-- The enlarged contour region `hatγ`, consisting of the contour, its filling, and their
unit neighborhood (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). This is the lift to the covering
lattice; the local neighborhood below is lifted by all cylinder periods. -/
@[expose] def contourKernelHat
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : IsingContour n Θ₁ Θ₂ M) : Set Cube :=
  {x | ∃ y ∈ contourKernelRawFootprint n Θ₁ Θ₂ M γ,
    contourKernelCubeDistance x y ≤ 1}

/-- The periodic lift of the radius-`r` neighborhood of a finite window in the tilted
cylinder. -/
@[expose] def contourKernelWindowNeighborhood
    (n Θ₁ Θ₂ : ℕ+) (A : Finset Cube) (r : ℕ) : Set Cube :=
  {x | ∃ a ∈ A, ∃ v : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v ∧
    contourKernelCubeDistance x (a + v) ≤ r}

/-- The actual geometric cutoff used for a restricted local gas: retain a contour only when its
enlarged region is inside the lifted radius-`r` neighborhood of `A`. -/
@[expose] def contourKernelAllowedNear
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) (r : ℕ) :
    IsingContour n Θ₁ Θ₂ M → Prop :=
  fun γ => contourKernelHat n Θ₁ Θ₂ M γ ⊆
    contourKernelWindowNeighborhood n Θ₁ Θ₂ A r

/-- Families from an allowed finite-height contour collection, compatible with each other and
with the fixed interface.  `allowed` is the cutoff rule; for the local restriction in
the proof of Proposition 6.25 [`prop:ising-contour-kernel`], it is instantiated by the condition that the contour,
its filling, and their unit neighborhood lie in the chosen neighborhood `D`. -/
abbrev ContourKernelFamily (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :=
  {F : Finset (IsingContour n Θ₁ Θ₂ M) //
    IsCompatibleContourFamily F ∧
      (∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) ∧
      ∀ γ ∈ F, allowed γ}

noncomputable instance contourKernelFamilyFintype
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    Fintype (ContourKernelFamily n Θ₁ Θ₂ M I allowed) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  exact Fintype.ofFinite _

/-- The product activity of a compatible family (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def contourKernelFamilyWeight
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop)
    (F : ContourKernelFamily n Θ₁ Θ₂ M I allowed) : ENNReal :=
  ∏ γ ∈ F.1, ENNReal.ofNNReal
    ⟨contourActivity n Θ₁ Θ₂ M β γ, Real.exp_nonneg _⟩

/-- The finite partition function for a hard-core contour family with cutoff `allowed`. -/
@[expose] def contourKernelPartitionFunction
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) : ENNReal :=
  ∑ F : ContourKernelFamily n Θ₁ Θ₂ M I allowed,
    contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed F

private theorem contourKernelFamilyWeight_ne_top
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop)
    (F : ContourKernelFamily n Θ₁ Θ₂ M I allowed) :
    contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed F ≠ ⊤ := by
  unfold contourKernelFamilyWeight
  apply ENNReal.prod_ne_top
  intro γ hγ
  exact ENNReal.coe_ne_top

/-- The empty family has unit weight, so every finite cutoff gas has a nonzero normalizer. -/
theorem contourKernelPartitionFunction_ne_zero
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    contourKernelPartitionFunction β n Θ₁ Θ₂ M I allowed ≠ 0 := by
  classical
  have hcompat : IsCompatibleContourFamily (∅ : Finset (IsingContour n Θ₁ Θ₂ M)) := by
    intro γ hγ δ hδ hne hbad
    simp at hγ
  have havoid : ∀ γ ∈ (∅ : Finset (IsingContour n Θ₁ Θ₂ M)),
      ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) := by
    intro γ hγ
    simp at hγ
  have hallowed : ∀ γ ∈ (∅ : Finset (IsingContour n Θ₁ Θ₂ M)), allowed γ := by
    intro γ hγ
    simp at hγ
  let F₀ : ContourKernelFamily n Θ₁ Θ₂ M I allowed := ⟨∅, hcompat, havoid, hallowed⟩
  have hweight : contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed F₀ = 1 := by
    simp [contourKernelFamilyWeight, F₀]
  have hle : contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed F₀ ≤
      contourKernelPartitionFunction β n Θ₁ Θ₂ M I allowed := by
    simpa [contourKernelPartitionFunction] using Finset.single_le_sum (s := Finset.univ)
      (f := fun F => contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed F)
      (fun F hF => bot_le) (Finset.mem_univ F₀)
  rw [hweight] at hle
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) hle)

theorem contourKernelPartitionFunction_ne_top
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    contourKernelPartitionFunction β n Θ₁ Θ₂ M I allowed ≠ ⊤ := by
  classical
  rw [contourKernelPartitionFunction]
  apply ENNReal.sum_ne_top.mpr
  intro F hF
  exact contourKernelFamilyWeight_ne_top β n Θ₁ Θ₂ M I allowed F

/-- The normalized finite gas on compatible contours avoiding the interface. -/
@[expose] def contourKernelFamilyPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    PMF (ContourKernelFamily n Θ₁ Θ₂ M I allowed) := by
  classical
  refine PMF.normalize
    (contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed) ?_ ?_
  · rw [tsum_fintype]
    exact contourKernelPartitionFunction_ne_zero β n Θ₁ Θ₂ M I allowed
  · rw [tsum_fintype]
    exact contourKernelPartitionFunction_ne_top β n Θ₁ Θ₂ M I allowed

/-- Each family has its product activity divided by the partition function. -/
theorem contourKernelFamilyPMF_apply
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop)
    (F : ContourKernelFamily n Θ₁ Θ₂ M I allowed) :
    contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed F =
      contourKernelFamilyWeight β n Θ₁ Θ₂ M I allowed F *
        (contourKernelPartitionFunction β n Θ₁ Θ₂ M I allowed)⁻¹ := by
  classical
  rw [contourKernelFamilyPMF, PMF.normalize_apply]
  simp [contourKernelPartitionFunction, tsum_fintype]

/-- Reconstruct spins by adding the family of contour fillings modulo two, with the
lower-end binary configuration of the interface as reference
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def contourKernelReconstruct
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop)
    (F : ContourKernelFamily n Θ₁ Θ₂ M I allowed) : Cube → Bool :=
  contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1

/-- The finite spin reconstruction kernel at height cutoff `M`, as a finite-support PMF on
binary configurations of the cover. -/
@[expose] def finiteHeightContourKernelPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) : PMF (Cube → Bool) :=
  (contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed).map
    (contourKernelReconstruct n Θ₁ Θ₂ M I allowed)

/-- The finite-height spin reconstruction kernel as a probability measure on binary
configurations of the covering lattice. -/
@[expose] def finiteHeightContourKernelMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) : Measure (Cube → Bool) :=
  (finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I allowed).toMeasure

noncomputable instance finiteHeightContourKernelMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    IsProbabilityMeasure (finiteHeightContourKernelMeasure β n Θ₁ Θ₂ M I allowed) := by
  unfold finiteHeightContourKernelMeasure
  infer_instance

/-- The joint finite-height law of reconstructed spins and their reference interface. Its first
coordinate is sampled from the contour gas and its second coordinate is the deterministic
reference configuration. -/
@[expose] def finiteHeightContourKernelJointPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    PMF ((Cube → Bool) × (Cube → Bool)) :=
  (contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed).map
    (fun F => (contourKernelReconstruct n Θ₁ Θ₂ M I allowed F, I.1.1))

/-- The joint finite-height contour/reference law as a probability measure. -/
@[expose] def finiteHeightContourKernelJointMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    Measure ((Cube → Bool) × (Cube → Bool)) :=
  (finiteHeightContourKernelJointPMF β n Θ₁ Θ₂ M I allowed).toMeasure

noncomputable instance finiteHeightContourKernelJointMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    IsProbabilityMeasure (finiteHeightContourKernelJointMeasure β n Θ₁ Θ₂ M I allowed) := by
  unfold finiteHeightContourKernelJointMeasure
  infer_instance

/-- The unnormalized finite-volume Ising weight used to sample a configuration before erasure
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def finiteHeightIsingConfigWeight
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) : ENNReal :=
  ENNReal.ofReal (Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ)))

theorem finiteHeightIsingConfigWeight_ne_top
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) :
    finiteHeightIsingConfigWeight β n Θ₁ Θ₂ M σ ≠ ⊤ := by
  exact ENNReal.ofReal_ne_top

/-- The Gibbs law on the finite cylinder, normalized before taking its erasure marginal. -/
@[expose] def finiteHeightIsingConfigPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : PMF (ErasureCylinderConfig n Θ₁ Θ₂ M) := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  refine PMF.normalize (finiteHeightIsingConfigWeight β n Θ₁ Θ₂ M) ?_ ?_
  · rw [tsum_fintype]
    apply ne_of_gt
    obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
    let s : ErasureCylinderConfig n Θ₁ Θ₂ M := ⟨σ, hσ⟩
    have hterm : 0 < finiteHeightIsingConfigWeight β n Θ₁ Θ₂ M s := by
      change 0 < ENNReal.ofReal
        (Real.exp (-β * (TiltedIsing.isingEnergy n s.1 : ℝ)))
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hle : finiteHeightIsingConfigWeight β n Θ₁ Θ₂ M s ≤
        ∑ t : ErasureCylinderConfig n Θ₁ Θ₂ M,
          finiteHeightIsingConfigWeight β n Θ₁ Θ₂ M t :=
      Finset.single_le_sum (fun t ht => by simp) (Finset.mem_univ _)
    exact hterm.trans_le hle
  · rw [tsum_fintype]
    apply (ENNReal.sum_ne_top).2
    intro σ hσ
    exact finiteHeightIsingConfigWeight_ne_top β n Θ₁ Θ₂ M σ

/-- The normalized finite-volume law of the erased interface, obtained by pushing the Gibbs
configuration law through the frozen erasure map. -/
@[expose] def finiteHeightErasureInterfacePMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : PMF (ErasureInterface n Θ₁ Θ₂ M) :=
  (finiteHeightIsingConfigPMF β n Θ₁ Θ₂ M).map
    (erasureInterfaceOfConfig n Θ₁ Θ₂ M)

/-- The finite-height annealed law of an erased interface together with its compatible contour
family (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def finiteHeightAnnealedContourFamilyPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF (ErasureInterface n Θ₁ Θ₂ M × Finset (IsingContour n Θ₁ Θ₂ M)) :=
  (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).bind fun I =>
    (contourKernelFamilyPMF β n Θ₁ Θ₂ M I (fun _ => True)).map fun F =>
      (I, F.1)

/-- The finite-height annealed coupling: sample the finite erased interface and its compatible
contour family, then add all zero-end contour fillings modulo two to reconstruct the spins
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def finiteHeightAnnealedContourKernelJointPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF ((Cube → Bool) × (Cube → Bool)) :=
  (finiteHeightAnnealedContourFamilyPMF β n Θ₁ Θ₂ M).map fun p =>
    (contourFamilyToggle n Θ₁ Θ₂ M p.1.1 p.2, p.1.1)

/-- The finite-height annealed interface/spin coupling as a probability measure. -/
@[expose] def finiteHeightAnnealedContourKernelJointMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Measure ((Cube → Bool) × (Cube → Bool)) :=
  (finiteHeightAnnealedContourKernelJointPMF β n Θ₁ Θ₂ M).toMeasure

noncomputable instance finiteHeightAnnealedContourKernelJointMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsProbabilityMeasure (finiteHeightAnnealedContourKernelJointMeasure β n Θ₁ Θ₂ M) := by
  unfold finiteHeightAnnealedContourKernelJointMeasure
  infer_instance

/- Statement — `finiteHeightAnnealedContourFamilyPMF` and
`finiteHeightAnnealedContourKernelJointPMF`
(§6.6.1 [`sec:ising-bubbles`]).

Verbatim Lean statements:

```lean
def finiteHeightAnnealedContourFamilyPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF (ErasureInterface n Θ₁ Θ₂ M × Finset (IsingContour n Θ₁ Θ₂ M))

def finiteHeightAnnealedContourKernelJointPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF ((Cube → Bool) × (Cube → Bool))
```

- Finite cylinder and height cutoff: `n Θ₁ Θ₂ M`.
- Erased-interface marginal: `finiteHeightErasureInterfacePMF`, the push-forward of the
  normalized Ising Gibbs law through `erasureInterfaceOfConfig`.
- Compatible contour-family conditional law: `contourKernelFamilyPMF` at the sampled
  interface, with the unrestricted cutoff `fun _ => True`.
- Finite contour-family coupling: `finiteHeightAnnealedContourFamilyPMF` samples the interface
  first and its contour family second.
- Reconstructed spin configuration: the joint law maps that sampled pair through
  `contourFamilyToggle`, adding the family fillings to the reference interface.
- This gives the concrete finite-volume coupling to which the exhaustion hypotheses must refer;
  the infinite-height limiting family law and simultaneous reconstruction are still separate.
-/

/-- The local spin law on a finite cube window. -/
@[expose] def finiteHeightContourKernelWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A : Finset Cube) : PMF (A → Bool) :=
  (finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I allowed).map
    (fun σ => A.restrict σ)

/-- The joint law of two finite windows under the same finite-height spin kernel. -/
@[expose] def finiteHeightContourKernelPairWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A B : Finset Cube) :
    PMF ((A → Bool) × (B → Bool)) :=
  (finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I allowed).map
    (fun σ => (A.restrict σ, B.restrict σ))

/-- The joint finite-height window law as a measure. -/
@[expose] def finiteHeightContourKernelPairWindowMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A B : Finset Cube) :
    Measure ((A → Bool) × (B → Bool)) :=
  (finiteHeightContourKernelPairWindowPMF β n Θ₁ Θ₂ M I allowed A B).toMeasure

noncomputable instance finiteHeightContourKernelPairWindowMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A B : Finset Cube) :
    IsProbabilityMeasure
      (finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B) := by
  unfold finiteHeightContourKernelPairWindowMeasure
  infer_instance

/-- The unrestricted finite-height contour gas compatible with `I`. -/
@[expose] def finiteHeightInterfaceContourKernelPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) :
    PMF (Cube → Bool) :=
  finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I (fun _ => True)

/-- The finite-height contour gas restricted to contours whose enlarged regions lie in the
lifted radius-`r` neighborhood of the finite window `A`. -/
@[expose] def finiteHeightRestrictedContourKernelPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset Cube) (r : ℕ) : PMF (Cube → Bool) :=
  finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I
    (contourKernelAllowedNear n Θ₁ Θ₂ M A r)

/-- The corresponding window law of the unrestricted finite-height contour gas. -/
@[expose] def finiteHeightInterfaceContourKernelWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset Cube) : PMF (A → Bool) :=
  finiteHeightContourKernelWindowPMF β n Θ₁ Θ₂ M I (fun _ => True) A

/-- The corresponding window law of the radius-restricted finite-height contour gas. -/
@[expose] def finiteHeightRestrictedContourKernelWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset Cube) (r : ℕ) : PMF (A → Bool) :=
  finiteHeightContourKernelWindowPMF β n Θ₁ Θ₂ M I
    (contourKernelAllowedNear n Θ₁ Θ₂ M A r) A

/-- The window PMF is precisely the push-forward of the compatible contour law under spin
reconstruction and restriction. -/
theorem finiteHeightContourKernelWindowPMF_apply
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A : Finset Cube) (η : A → Bool) :
    finiteHeightContourKernelWindowPMF β n Θ₁ Θ₂ M I allowed A η =
      ∑' F : ContourKernelFamily n Θ₁ Θ₂ M I allowed,
        if η = A.restrict (contourKernelReconstruct n Θ₁ Θ₂ M I allowed F) then
          contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed F else 0 := by
  classical
  change ((contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed).map
      (contourKernelReconstruct n Θ₁ Θ₂ M I allowed)).map
      (fun σ => A.restrict σ) η = _
  rw [PMF.map_comp, PMF.map_apply]
  apply tsum_congr
  intro F
  by_cases h : η = A.restrict (contourKernelReconstruct n Θ₁ Θ₂ M I allowed F)
  · simp [h, Function.comp_apply]
  · simp [h, Function.comp_apply]

/-- Regard the finite window PMF as a probability measure. The window is finite, so its
singleton sets are measurable. -/
@[expose] def finiteHeightContourKernelWindowMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A : Finset Cube) : Measure (A → Bool) :=
  (finiteHeightContourKernelWindowPMF β n Θ₁ Θ₂ M I allowed A).toMeasure

noncomputable instance finiteHeightContourKernelWindowMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A : Finset Cube) :
    IsProbabilityMeasure (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowed A) := by
  unfold finiteHeightContourKernelWindowMeasure
  infer_instance

/-- Concrete finite-height form of the restricted-gas switching bridge. Its sole conditional
input is the explicit path-weight estimate, instantiated at the two window measures constructed
above. Constants are fixed before the cylinder, interface, windows, and allowed contour classes;
they do not depend on the larger class or cutoff. -/
theorem isingContourKernel_finiteRestrictedGasTV_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (larger smaller : IsingContour n Θ₁ Θ₂ M → Prop) (A : Finset Cube)
    {P : Type*} (paths : Finset P) (weight size : P → ℝ) (exceptional : P → Prop)
    [DecidablePred exceptional] (β α r κβ : ℝ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I larger A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I smaller A)
      paths weight size exceptional A.card β α r κβ) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I larger A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I smaller A) ≤
      2 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r) := by
  have h := isingContourKernel_restrictedGasTV_of_pathWeightBound
    C₀ c₀ k δ hC₀ hc₀ hk
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I larger A)
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I smaller A)
    paths weight size exceptional A.card β α r κβ hβ hα hPath
  simpa using h

/-- The preceding concrete switching bridge for the source's actual radius-restricted gas.
The path-weight bound remains an explicit helper premise until the path-weight source node is
available. -/
theorem isingContourKernel_finiteRestrictedGasTV_nearWindow_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset Cube) {P : Type*} (paths : Finset P)
    (weight size : P → ℝ) (exceptional : P → Prop) [DecidablePred exceptional]
    (β α κβ : ℝ) (r : ℕ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightInterfaceContourKernelWindowPMF β n Θ₁ Θ₂ M I A).toMeasure
      (finiteHeightRestrictedContourKernelWindowPMF β n Θ₁ Θ₂ M I A r).toMeasure
      paths weight size exceptional A.card β α (r : ℝ) κβ) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightInterfaceContourKernelWindowPMF β n Θ₁ Θ₂ M I A).toMeasure
      (finiteHeightRestrictedContourKernelWindowPMF β n Θ₁ Θ₂ M I A r).toMeasure ≤
      2 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * (r : ℝ)) := by
  have h := isingContourKernel_restrictedGasTV_of_pathWeightBound
    C₀ c₀ k δ hC₀ hc₀ hk
    (finiteHeightInterfaceContourKernelWindowPMF β n Θ₁ Θ₂ M I A).toMeasure
    (finiteHeightRestrictedContourKernelWindowPMF β n Θ₁ Θ₂ M I A r).toMeasure
    paths weight size exceptional A.card β α (r : ℝ) κβ hβ hα hPath
  simpa using h

/- Statement — `prop:ising-contour-kernel#restricted-gas-tv`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement of the concrete conditional helper:

```lean
theorem isingContourKernel_finiteRestrictedGasTV_nearWindow_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset Cube) {P : Type*} (paths : Finset P)
    (weight size : P → ℝ) (exceptional : P → Prop) [DecidablePred exceptional]
    (β α κβ : ℝ) (r : ℕ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightInterfaceContourKernelWindowPMF β n Θ₁ Θ₂ M I A).toMeasure
      (finiteHeightRestrictedContourKernelWindowPMF β n Θ₁ Θ₂ M I A r).toMeasure
      paths weight size exceptional A.card β α (r : ℝ) κβ) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightInterfaceContourKernelWindowPMF β n Θ₁ Θ₂ M I A).toMeasure
      (finiteHeightRestrictedContourKernelWindowPMF β n Θ₁ Θ₂ M I A r).toMeasure ≤
      2 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * (r : ℝ))
```

- `I` is the fixed reference interface; `A` and `r` give its finite window and radius-`r`
  neighborhood. The laws are the actual unrestricted and radius-restricted finite-height
  contour-kernel laws on `A`.
- The conclusion is the source total-variation estimate, with explicit constants `2*C₀`
  and `k*δ` in place of its absolute `C,c`.
- `hPath` is the path-weight dependency, taken as a hypothesis of this conditional helper. This
  is not the unconditional graph-node declaration.
- The constants precede the interface, window, path carrier and inverse temperature, so
  they do not depend on the larger contour family or cutoff.
-/

/-- Concrete finite-height locality transfer through a common restricted contour law. The two
inputs are the restricted-gas estimates for the actual finite window measures, and the result is
the source triangle-inequality comparison. -/
theorem isingContourKernel_finiteHeightLocality_of_commonRestriction
    (C c β r : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube)
    (I J K : ErasureInterface n Θ₁ Θ₂ M)
    (allowedI allowedJ allowedK : IsingContour n Θ₁ Θ₂ M → Prop)
    (hI : TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M K allowedK A) ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r))
    (hJ : TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M K allowedK A) ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r)) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ≤
        2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  have h := isingContourKernel_localityVersions_of_commonRestriction C c
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A)
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M K allowedK A)
    A.card β r hI hJ
  simpa [mul_assoc] using h

/-- The two common-restriction estimates used in the locality argument, derived from the
path-weight bounds for the two interfaces. `ρ` is the common restricted-window law; its equality
for interfaces whose reference spins agree on the radius-`r` neighborhood is the finite locality
identification from the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem isingContourKernel_finiteHeightLocality_of_twoPathWeightBounds
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube)
    (I J : ErasureInterface n Θ₁ Θ₂ M)
    (allowedI allowedJ : IsingContour n Θ₁ Θ₂ M → Prop)
    {PathI PathJ : Type*}
    (ρ : Measure (A → Bool)) [IsProbabilityMeasure ρ]
    (pathsI : Finset PathI) (weightI sizeI : PathI → ℝ) (exceptionalI : PathI → Prop)
    [DecidablePred exceptionalI]
    (pathsJ : Finset PathJ) (weightJ sizeJ : PathJ → ℝ) (exceptionalJ : PathJ → Prop)
    [DecidablePred exceptionalJ]
    (β α r κβ : ℝ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPathI : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A) ρ
      pathsI weightI sizeI exceptionalI A.card β α r κβ)
    (hPathJ : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ρ
      pathsJ weightJ sizeJ exceptionalJ A.card β α r κβ) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ≤
        4 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r) := by
  have hI := isingContourKernel_restrictedGasTV_of_pathWeightBound
    C₀ c₀ k δ hC₀ hc₀ hk
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A) ρ
    pathsI weightI sizeI exceptionalI A.card β α r κβ hβ hα hPathI
  have hJ := isingContourKernel_restrictedGasTV_of_pathWeightBound
    C₀ c₀ k δ hC₀ hc₀ hk
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ρ
    pathsJ weightJ sizeJ exceptionalJ A.card β α r κβ hβ hα hPathJ
  have htri := isingContourKernel_twoCutoffTV_of_commonRestriction
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
    (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A)
    ρ (2 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r)) hI hJ
  calc
    _ ≤ 2 * (2 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r)) := htri
    _ = 4 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r) := by ring

/- Statement — `isingContourKernel_finiteHeightLocality_of_twoPathWeightBounds`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_finiteHeightLocality_of_twoPathWeightBounds
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube)
    (I J : ErasureInterface n Θ₁ Θ₂ M)
    (allowedI allowedJ : IsingContour n Θ₁ Θ₂ M → Prop)
    {PathI PathJ : Type*}
    (ρ : Measure (A → Bool)) [IsProbabilityMeasure ρ]
    (pathsI : Finset PathI) (weightI sizeI : PathI → ℝ) (exceptionalI : PathI → Prop)
    [DecidablePred exceptionalI]
    (pathsJ : Finset PathJ) (weightJ sizeJ : PathJ → ℝ) (exceptionalJ : PathJ → Prop)
    [DecidablePred exceptionalJ]
    (β α r κβ : ℝ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPathI : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A) ρ
      pathsI weightI sizeI exceptionalI A.card β α r κβ)
    (hPathJ : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ρ
      pathsJ weightJ sizeJ exceptionalJ A.card β α r κβ) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ≤
        4 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r)
```

- `I`, `J`, and `A` are the two finite-height interfaces and the finite spin window.
- `ρ` is their common restricted contour-gas window law, identified in the source when the
  lower-end reference spins agree on the radius-`r` neighborhood.
- `hPathI` and `hPathJ` are the two applications of the single path-weight estimate. The
  switching theorem gives each full-to-restricted estimate; the triangle inequality gives the
  displayed comparison. The path-weight result is the sole proof input represented by
  these two applications.
- `jointLimitTV` uses the source's full-`ℓ¹` convention.
-/

/- Statement — `prop:ising-contour-kernel#locality-versions`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement of the finite-height conditional helper:

```lean
theorem isingContourKernel_finiteHeightLocality_of_commonRestriction
    (C c β r : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube)
    (I J K : ErasureInterface n Θ₁ Θ₂ M)
    (allowedI allowedJ allowedK : IsingContour n Θ₁ Θ₂ M → Prop)
    (hI : TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M K allowedK A) ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r))
    (hJ : TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M K allowedK A) ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r)) :
    TiltedIsing.Impl.jointLimitTV
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowedI A)
      (finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M J allowedJ A) ≤
        2 * C * (A.card : ℝ) * Real.exp (-c * β * r)
```

- `A` is the finite spin window. `I` and `J` are compared through the common restricted
  finite-height law `K`.
- The conclusion is the triangle-inequality locality estimate from the source.
- Agreement of reference spins on `D`, cutoff containment, and periodic embedding are the
  geometric conditions used to establish `hI` and `hJ`; they are not derived by this helper.
- The same size cost for noncontractible contours and limiting-kernel measurability and
  covariance are not included here. This is a conditional bridge, not the graph-node result.
-/

/-- Conditional finite-height covariance estimate from the concrete joint window law. The
comparison is with the product of its two window marginals, so the only probabilistic input is
the switching/path-weight bound for that pair. -/
theorem isingContourKernel_finiteHeightCovariance_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A B : Finset Cube)
    {P : Type*} (paths : Finset P) (weight size : P → ℝ)
    (exceptional : P → Prop) [DecidablePred exceptional]
    (β α r κβ : ℝ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ) (Bf Bg : ℝ)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B)
      (Measure.prod
        ((finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B).map Prod.fst)
        ((finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B).map Prod.snd))
      paths weight size exceptional (A.card + B.card) β α r κβ) :
    |TiltedIsing.Impl.jointLimitCovariance
        (finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B)
        (fun p => f p.1) (fun p => g p.2)| ≤
      Bf * Bg * (2 * C₀ * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-(k * δ) * β * r)) := by
  let μ := finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B
  let μA := μ.map Prod.fst
  let μB := μ.map Prod.snd
  let ν := Measure.prod μA μB
  have hfmeas : Measurable f := by fun_prop
  have hgmeas : Measurable g := by fun_prop
  have hfirst : (∫ p, f p.1 ∂μ) = ∫ a, f a ∂μA := by
    dsimp [μA]
    exact (MeasureTheory.integral_map measurable_fst.aemeasurable
      hfmeas.aestronglyMeasurable).symm
  have hsecond : (∫ p, g p.2 ∂μ) = ∫ b, g b ∂μB := by
    dsimp [μB]
    exact (MeasureTheory.integral_map measurable_snd.aemeasurable
      hgmeas.aestronglyMeasurable).symm
  have hprod : (∫ p, f p.1 * g p.2 ∂ν) =
      (∫ a, f a ∂μA) * ∫ b, g b ∂μB := by
    exact MeasureTheory.integral_prod_mul f g
  have hcancel : TiltedIsing.Impl.jointLimitCovariance μ
      (fun p => f p.1) (fun p => g p.2) =
      (∫ p, f p.1 * g p.2 ∂μ) - ∫ p, f p.1 * g p.2 ∂ν := by
    unfold TiltedIsing.Impl.jointLimitCovariance
    rw [hfirst, hsecond, ← hprod]
  have hTV : TiltedIsing.Impl.jointLimitTV μ ν ≤
      2 * C₀ * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-(k * δ) * β * r) := by
    have h := isingContourKernel_restrictedGasTV_of_pathWeightBound
      C₀ c₀ k δ hC₀ hc₀ hk μ ν paths weight size exceptional
      (A.card + B.card) β α r κβ hβ hα hPath
    exact h
  exact isingContourKernel_covariance_of_switching μ ν
    (fun p => f p.1) (fun p => g p.2)
    (2 * C₀ * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-(k * δ) * β * r))
    Bf Bg hBf hBg (fun p => hf p.1) (fun p => hg p.2) hcancel hTV

/-- A bounded-observable covariance has the elementary bound `2‖f‖∞‖g‖∞` under any
probability law. -/
private theorem contourKernel_covariance_abs_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ)
    {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfB : ∀ x, |f x| ≤ Bf) (hgB : ∀ x, |g x| ≤ Bg) :
    |TiltedIsing.Impl.jointLimitCovariance μ f g| ≤ 2 * Bf * Bg := by
  have hprod : ∀ x, |f x * g x| ≤ Bf * Bg := by
    intro x
    rw [abs_mul]
    exact mul_le_mul (hfB x) (hgB x) (abs_nonneg _) hBf
  have hfg := TiltedIsing.Impl.jointLimit_integral_bound μ (fun x => f x * g x)
    (Bf * Bg) hprod
  have hfi := TiltedIsing.Impl.jointLimit_integral_bound μ f Bf hfB
  have hgi := TiltedIsing.Impl.jointLimit_integral_bound μ g Bg hgB
  unfold TiltedIsing.Impl.jointLimitCovariance
  calc
    _ ≤ |∫ x, f x * g x ∂μ| + |(∫ x, f x ∂μ) * ∫ x, g x ∂μ| := abs_sub _ _
    _ ≤ Bf * Bg + Bf * Bg := add_le_add hfg (by
      rw [abs_mul]
      exact mul_le_mul hfi hgi (abs_nonneg _) hBf)
    _ = 2 * Bf * Bg := by ring

/-- The finite contour covariance estimate feeds the annealed criterion after conditioning on
the reference interface. This lemma performs the averaging step: an almost-sure bound on the
conditional covariance gives the same bound on its expected absolute value. The almost-sure
bound is supplied by identifying the conditional law with the finite-height contour kernel and
applying `isingContourKernel_finiteHeightCovariance_of_pathWeightBound`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`], then Lemma 6.7 [`lem:joint-limit`]). -/
theorem isingContourKernel_jointLimitConditionalCovariance_le_of_ae
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (n : ℕ) (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (g : G)
    (ε : ℝ)
    (hcov : letI := D.probability n; ∀ᵐ p ∂D.P n,
      |TiltedIsing.Impl.jointLimitCovariance
        (TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2)
        f.eval (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    letI := D.probability n
    TiltedIsing.Impl.jointLimitConditionalCovariance (D.P n) f h g ≤ ε := by
  letI : IsProbabilityMeasure (D.P n) := D.probability n
  let hs := h.reindex (fun i => g⁻¹ • i)
  let K := TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n)
  have hprodMeas : Measurable (fun p : (Cube → Bool) × (Cube → Bool) =>
      ∫ s, f.eval s * hs.eval s ∂K p.2) := by
    exact ((f.measurable_eval.mul hs.measurable_eval).stronglyMeasurable.integral_kernel
      (κ := K)).measurable.comp measurable_snd
  have hfMeas : Measurable (fun p : (Cube → Bool) × (Cube → Bool) =>
      ∫ s, f.eval s ∂K p.2) := by
    exact (f.measurable_eval.stronglyMeasurable.integral_kernel (κ := K)).measurable
      |>.comp measurable_snd
  have hsMeas : Measurable (fun p : (Cube → Bool) × (Cube → Bool) =>
      ∫ s, hs.eval s ∂K p.2) := by
    exact (hs.measurable_eval.stronglyMeasurable.integral_kernel (κ := K)).measurable
      |>.comp measurable_snd
  have hmeas : Measurable (fun p : (Cube → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitCovariance (K p.2) f.eval hs.eval) := by
    unfold TiltedIsing.Impl.jointLimitCovariance
    exact hprodMeas.sub (hfMeas.mul hsMeas)
  have hbound : ∀ p : (Cube → Bool) × (Cube → Bool),
      |TiltedIsing.Impl.jointLimitCovariance (K p.2) f.eval hs.eval| ≤
        2 * f.bound * hs.bound := by
    intro p
    letI : IsProbabilityMeasure (K p.2) := by infer_instance
    exact contourKernel_covariance_abs_le (K p.2) f.eval hs.eval
      f.bound_nonneg hs.bound_nonneg
      f.eval_bound hs.eval_bound
  have hint : Integrable
      (fun p : (Cube → Bool) × (Cube → Bool) =>
        |TiltedIsing.Impl.jointLimitCovariance (K p.2) f.eval hs.eval|) (D.P n) := by
    apply TiltedIsing.Impl.jointLimit_bounded_integrable (D.P n) _
      (continuous_abs.measurable.comp hmeas) (2 * f.bound * hs.bound)
    intro p
    simpa only [Function.comp_apply, abs_abs] using hbound p
  have hle := MeasureTheory.integral_mono_ae hint (integrable_const ε) hcov
  change (∫ p, |TiltedIsing.Impl.jointLimitCovariance (K p.2) f.eval hs.eval| ∂D.P n) ≤ ε
  simpa [TiltedIsing.Impl.jointLimitConditionalCovariance, K, hs,
    TiltedIsing.Impl.jointLimitSurfaceConditional, TiltedIsing.Impl.JointLimitCylinder.reindex_eval]
    using hle

/- Statement — `isingContourKernel_jointLimitConditionalCovariance_le_of_ae`
(Lemma 6.7 [`lem:joint-limit`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_jointLimitConditionalCovariance_le_of_ae
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (n : ℕ) (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (g : G)
    (ε : ℝ)
    (hcov : letI := D.probability n; ∀ᵐ p ∂D.P n,
      |TiltedIsing.Impl.jointLimitCovariance
        (TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2)
        f.eval (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    letI := D.probability n
    TiltedIsing.Impl.jointLimitConditionalCovariance (D.P n) f h g ≤ ε
```

- The finite-volume laws, windows, translation, and tolerance occur in the first binders.
- `hcov` is the almost-sure finite-height covariance estimate after the conditional contour law
  has been identified with the deterministic-interface kernel.
- The conclusion is its expected absolute conditional covariance, the term in
  `lem:joint-limit`'s mixing hypothesis.
- This averaging lemma does not assert the conditional-law identification or the upstream
  mixing of rooted interfaces. -/

/-- Uniform finite-height conditional covariance decay supplies the conditional mixing field
of `lem:joint-limit`. The source-facing rooted-interface mixing premise is separate. -/
theorem isingContourKernel_jointLimitConditionalMixing_of_finiteHeightBounds
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (hbound : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ g : G in Filter.cofinite, ∀ᶠ n in Filter.atTop,
        letI := D.probability n;
        ∀ᵐ p ∂D.P n,
          |TiltedIsing.Impl.jointLimitCovariance
            (TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2)
            f.eval (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    TiltedIsing.Impl.JointLimitConditionalMixing (G := G) D := by
  intro f h ε hε
  filter_upwards [hbound f h ε hε] with g hg
  filter_upwards [hg] with n hn
  letI : IsProbabilityMeasure (D.P n) := D.probability n
  exact isingContourKernel_jointLimitConditionalCovariance_le_of_ae D n f h g ε hn

/- Statement — `isingContourKernel_jointLimitConditionalMixing_of_finiteHeightBounds`
(Lemma 6.7 [`lem:joint-limit`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_jointLimitConditionalMixing_of_finiteHeightBounds
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (hbound : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ g : G in Filter.cofinite, ∀ᶠ n in Filter.atTop,
        letI := D.probability n;
        ∀ᵐ p ∂D.P n,
          |TiltedIsing.Impl.jointLimitCovariance
            (TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2)
            f.eval (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    TiltedIsing.Impl.JointLimitConditionalMixing (G := G) D
```

- `D` is the concrete interface/spin coupling sequence and its annealed local-limit data.
- `hbound` is the finite-height estimate after applying the path-weight switching bound
  uniformly in the reference interface; the preceding theorem integrates it.
- `JointLimitConditionalMixing` is the exact conditional-covariance clause consumed by the
  joint-limit mixing transfer. -/

/-- Every atom of the finite spin reconstruction law is a configuration in the original
finite cylinder, provided the reference interface is. -/
theorem contourKernelReconstruct_mem_tiltedConfigs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop)
    (F : ContourKernelFamily n Θ₁ Θ₂ M I allowed) :
    contourKernelReconstruct n Θ₁ Θ₂ M I allowed F ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  exact contourFamilyToggle_mem_tiltedConfigs n Θ₁ Θ₂ M I.1.1 I.1.2 F.1

/-- The finite-height contour gas and its spin reconstruction form finite probability laws.
The family law uses the source activities and hard-core compatibility; the spin law is its
push-forward, so it is automatically a probability law as well. -/
structure FiniteHeightContourKernel (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) where
  allowed : IsingContour n Θ₁ Θ₂ M → Prop
  familyLaw : PMF (ContourKernelFamily n Θ₁ Θ₂ M I allowed)
  familyLaw_eq : familyLaw = contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed
  spinLaw : PMF (Cube → Bool)
  spinLaw_eq : spinLaw = finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I allowed

/-- The canonical finite-height contour gas and its spin reconstruction packaged as one
carrier. -/
@[expose] def finiteHeightContourKernel
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) :
    FiniteHeightContourKernel β n Θ₁ Θ₂ M I where
  allowed := allowed
  familyLaw := contourKernelFamilyPMF β n Θ₁ Θ₂ M I allowed
  familyLaw_eq := rfl
  spinLaw := finiteHeightContourKernelPMF β n Θ₁ Θ₂ M I allowed
  spinLaw_eq := rfl

/-- The window law read directly from the packaged finite-height kernel. This is the
push-forward of its reconstructed-spin PMF to `A`; it agrees with
`finiteHeightContourKernelWindowMeasure` for the canonical package. -/
@[expose] def FiniteHeightContourKernel.windowMeasure
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {I : ErasureInterface n Θ₁ Θ₂ M}
    (K : FiniteHeightContourKernel β n Θ₁ Θ₂ M I) (A : Finset Cube) :
    Measure (A → Bool) :=
  (K.spinLaw.map fun σ => A.restrict σ).toMeasure

noncomputable instance finiteHeightContourKernel_windowMeasure_probability
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {I : ErasureInterface n Θ₁ Θ₂ M}
    (K : FiniteHeightContourKernel β n Θ₁ Θ₂ M I) (A : Finset Cube) :
    IsProbabilityMeasure (K.windowMeasure A) := by
  unfold FiniteHeightContourKernel.windowMeasure
  infer_instance

/-- The canonical kernel package has exactly the already-used finite window law. -/
theorem finiteHeightContourKernel_windowMeasure_eq
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A : Finset Cube) :
    (finiteHeightContourKernel β n Θ₁ Θ₂ M I allowed).windowMeasure A =
      finiteHeightContourKernelWindowMeasure β n Θ₁ Θ₂ M I allowed A := by
  rfl

/-- The switching estimate stated directly for two packaged finite-height kernels over the
same interface. Its only nonalgebraic input is the explicit path-weight helper. -/
theorem isingContourKernel_finiteKernelRestrictedGasTV_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {I : ErasureInterface n Θ₁ Θ₂ M}
    (Klarge Ksmall : FiniteHeightContourKernel β n Θ₁ Θ₂ M I)
    (A : Finset Cube) {P : Type*} (paths : Finset P)
    (weight size : P → ℝ) (exceptional : P → Prop) [DecidablePred exceptional]
    (α r κβ : ℝ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ
      (Klarge.windowMeasure A) (Ksmall.windowMeasure A)
      paths weight size exceptional A.card β α r κβ) :
    TiltedIsing.Impl.jointLimitTV (Klarge.windowMeasure A) (Ksmall.windowMeasure A) ≤
      2 * C₀ * (A.card : ℝ) * Real.exp (-(k * δ) * β * r) := by
  exact isingContourKernel_restrictedGasTV_of_pathWeightBound
    C₀ c₀ k δ hC₀ hc₀ hk
    (Klarge.windowMeasure A) (Ksmall.windowMeasure A)
    paths weight size exceptional A.card β α r κβ hβ hα hPath

/-- The concrete annealed spin/interface law at each member of a height exhaustion. -/
@[expose] def finiteHeightAnnealedContourKernelSequence
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (cutoff : ℕ → ℕ) (m : ℕ) :
    Measure ((Cube → Bool) × (Cube → Bool)) :=
  finiteHeightAnnealedContourKernelJointMeasure β n Θ₁ Θ₂ (cutoff m)

theorem finiteHeightAnnealedContourKernelSequence_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (cutoff : ℕ → ℕ) (m : ℕ) :
    IsProbabilityMeasure (finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m) := by
  unfold finiteHeightAnnealedContourKernelSequence
  infer_instance

/-- Concrete data for exhausting the finite-height annealed contour couplings. The coupling
sequence is fixed by the definition below; the base local limit and finite-radius kernels are
named fields rather than being hidden in a `JointLimitHypotheses` value. `localSwitching` is the
almost-sure finite-volume estimate obtained after conditioning on the reference interface; its
integral is derived in `annealedApproximation`. The base convergence, local switching estimate,
and translated conditional-covariance decay are assumptions in this helper carrier; they are not
proved by the finite-height path-weight theorem alone in this module. Source: the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
structure ContourKernelHeightExhaustion (β : ℝ) (n Θ₁ Θ₂ : ℕ+) where
  cutoff : ℕ → ℕ
  cutoff_tendsto : Tendsto cutoff atTop atTop
  baseLimit : Measure (Cube → Bool)
  baseProbability : IsProbabilityMeasure baseLimit
  baseConverges : ∀ (C : Finset Cube) (η : Cube → Bool),
    Tendsto (fun m =>
      finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m
        {p | ∀ i ∈ C, p.2 i = η i}) atTop
      (𝓝 (baseLimit {φ | ∀ i ∈ C, φ i = η i}))
  B : Finset Cube → ℕ → Finset Cube
  K : (A : Finset Cube) → (r : ℕ) →
    Kernel (B A r → Bool) (A → Bool)
  markov : ∀ A r, IsMarkovKernel (K A r)
  delta : Finset Cube → ℕ → ℝ
  delta_zero : ∀ A, Tendsto (delta A) atTop (𝓝 0)
  localSwitching : ∀ (A : Finset Cube) (r : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ m in atTop,
      letI := finiteHeightAnnealedContourKernelSequence_probability
        β n Θ₁ Θ₂ cutoff m
      (Integrable
          (fun p => jointLimitTV
            (jointLimitConditional
              (finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m) A p.2)
            (K A r ((B A r).restrict p.2)))
          (finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m) ∧
        ∀ᵐ p ∂finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m,
          jointLimitTV
            (jointLimitConditional
              (finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m) A p.2)
            (K A r ((B A r).restrict p.2)) ≤ delta A r + ε)
  conditionalCovarianceDecay : ∀ (f h : JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ g : ContourKernelPhysicalTranslation n Θ₁ Θ₂ in Filter.cofinite,
      ∀ᶠ m in atTop,
      letI := finiteHeightAnnealedContourKernelSequence_probability
        β n Θ₁ Θ₂ cutoff m
      ∀ᵐ p ∂finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m,
        |jointLimitCovariance
          (jointLimitSurfaceConditional
            (finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ cutoff m) p.2)
          f.eval (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε

/- Statement — `ContourKernelHeightExhaustion`.

Verbatim carrier declaration fields are the structure's fields above.

- The fixed-parameter exhaustion is `cutoff` with `cutoff_tendsto`.
- The limiting rooted reference law and its finite-coordinate convergence are
  `baseLimit`, `baseProbability`, and `baseConverges`.
- The source's finite local kernels and vanishing errors are `B`, `K`, `markov`, `delta`, and
  `delta_zero`.
- `localSwitching` is the eventual AE local-TV estimate required to prove annealed approximation.
- `conditionalCovarianceDecay` is the eventual AE conditional covariance estimate under fixed
  ambient site translations. The source's state dependent common-root action on joint histories is
  not represented by this field; it needs a joint-history carrier before the generic transfer can
  establish the source mixing clause.
- The last two estimates and the base convergence remain assumptions of this helper carrier;
  the graph node's global contour-family convergence is not claimed here. -/

abbrev ContourKernelHeightExhaustion.coupling
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂) (m : ℕ) :=
  finiteHeightAnnealedContourKernelSequence β n Θ₁ Θ₂ D.cutoff m

/-- The pointwise local switching estimate yields the expected-TV hypothesis required by
`lem:joint-limit` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; Lemma 6.7 [`lem:joint-limit`]). -/
theorem ContourKernelHeightExhaustion.annealedApproximation
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂)
    (A : Finset Cube) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      letI := finiteHeightAnnealedContourKernelSequence_probability
        β n Θ₁ Θ₂ D.cutoff m
      (∫ p, jointLimitTV
        (jointLimitConditional (D.coupling m) A p.2)
        (D.K A r ((D.B A r).restrict p.2)) ∂D.coupling m) ≤ D.delta A r + ε := by
  filter_upwards [D.localSwitching A r ε hε] with m hm
  letI : IsProbabilityMeasure (D.coupling m) :=
    finiteHeightAnnealedContourKernelSequence_probability β n Θ₁ Θ₂ D.cutoff m
  letI : IsFiniteMeasure (D.coupling m) := inferInstance
  rcases hm with ⟨hint, hbound⟩
  have hle := MeasureTheory.integral_mono_ae hint (integrable_const (D.delta A r + ε)) hbound
  simpa [ContourKernelHeightExhaustion.coupling] using hle

/- Statement — `ContourKernelHeightExhaustion.annealedApproximation`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem ContourKernelHeightExhaustion.annealedApproximation
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂)
    (A : Finset Cube) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      letI := finiteHeightAnnealedContourKernelSequence_probability
        β n Θ₁ Θ₂ D.cutoff m
      (∫ p, jointLimitTV
        (jointLimitConditional (D.coupling m) A p.2)
        (D.K A r ((D.B A r).restrict p.2)) ∂D.coupling m) ≤ D.delta A r + ε
```

- `D`, `A`, `r`, `ε`, and positivity of `ε` are the binders.
- The eventual local conditional TV estimate is the conclusion.
- The proof integrates the almost-sure bound in `D.localSwitching`; `D.localSwitching` itself
  remains an input that must come from the source switching estimate. -/

/-- Build the abstract countable-data transfer record from the concrete finite-height laws and
the named base/kernel fields. The expected-TV clause is supplied by
`annealedApproximation`, not stored as a hidden record. -/
noncomputable def ContourKernelHeightExhaustion.toJointLimitHypotheses
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂) :
    TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool := by
  refine {
    P := D.coupling
    probability := ?_
    baseLimit := D.baseLimit
    baseProbability := D.baseProbability
    baseConverges := D.baseConverges
    B := D.B
    K := D.K
    markov := D.markov
    delta := D.delta
    delta_zero := D.delta_zero
    annealed := ?_ }
  · intro m
    exact finiteHeightAnnealedContourKernelSequence_probability β n Θ₁ Θ₂ D.cutoff m
  · intro A r ε hε
    exact D.annealedApproximation A r ε hε

/-- The local-limit transfer instantiated on the concrete finite-height annealed contour law. -/
theorem isingContourKernel_finiteHeightLocalLimit_of_exhaustion
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂) :
    (∃! Q : Measure ((Cube → Bool) × (Cube → Bool)),
      IsProbabilityMeasure Q ∧ TiltedIsing.Impl.jointLimitLocally D.coupling Q) ∧
    (∀ Q : Measure ((Cube → Bool) × (Cube → Bool)), IsProbabilityMeasure Q →
      TiltedIsing.Impl.jointLimitLocally D.coupling Q →
      ∀ (A : Finset Cube) (C : Finset Cube),
        Tendsto (fun m => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitWindowLaw (D.coupling m) A C)
          (TiltedIsing.Impl.jointLimitWindowLaw Q A C)) atTop (𝓝 0)) := by
  exact isingContourKernel_localLimitExistence_of_jointLimitHypotheses
    D.toJointLimitHypotheses

/- Statement — `prop:ising-contour-kernel#local-limit-existence`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement of the local-limit transfer helper:

```lean
theorem isingContourKernel_finiteHeightLocalLimit_of_exhaustion
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂) :
    (∃! Q : Measure ((Cube → Bool) × (Cube → Bool)),
      IsProbabilityMeasure Q ∧ TiltedIsing.Impl.jointLimitLocally D.coupling Q) ∧
    (∀ Q : Measure ((Cube → Bool) × (Cube → Bool)), IsProbabilityMeasure Q →
      TiltedIsing.Impl.jointLimitLocally D.coupling Q →
      ∀ (A : Finset Cube) (C : Finset Cube),
        Tendsto (fun m => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitWindowLaw (D.coupling m) A C)
          (TiltedIsing.Impl.jointLimitWindowLaw Q A C)) atTop (𝓝 0))
```

- Fixed `β,n,Θ₁,Θ₂` and the exhaustion data occur in the first binders.
- `D.coupling` is the finite-height annealed interface/spin law defined by
  `finiteHeightAnnealedContourKernelSequence`.
- The unique local limit and convergence of each finite pair of windows are the two conjuncts.
- `D.annealedApproximation` derives the expected-TV hypothesis of `JointLimitHypotheses` by
  integrating `D.localSwitching`'s eventual almost-sure bound. The local switching estimate,
  base convergence, and the local kernels remain explicit fields of `D`.
- This helper does not construct a limiting contour-family law or prove simultaneous spin
  reconstruction from limiting fillings; those source clauses in the proof of Proposition 6.25 [`prop:ising-contour-kernel`] are not proved by this helper. -/

/-- Mixing transfer for the concrete finite-height annealed coupling sequence. The rooted
interface mixing is the upstream input. The conditional-covariance field is derived by averaging
the finite-height conditional estimate stored in the concrete exhaustion data. -/
theorem isingContourKernel_finiteHeightMixing_of_exhaustion
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂)
    (Q : Measure ((Cube → Bool) × (Cube → Bool))) [IsProbabilityMeasure Q]
    (hQ : TiltedIsing.Impl.jointLimitLocally D.coupling Q)
    (hstat : ∀ (m : ℕ) (g : ContourKernelPhysicalTranslation n Θ₁ Θ₂),
      (D.coupling m).map (TiltedIsing.Impl.jointLimitTranslation g) = D.coupling m)
    (hbase : TiltedIsing.Impl.JointLimitBaseMixing
      (G := ContourKernelPhysicalTranslation n Θ₁ Θ₂) D.baseLimit) :
    TiltedIsing.Impl.JointLimitMixing
      (G := ContourKernelPhysicalTranslation n Θ₁ Θ₂) Q := by
  let Dlimit := D.toJointLimitHypotheses
  have hbound : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ g : ContourKernelPhysicalTranslation n Θ₁ Θ₂ in Filter.cofinite,
        ∀ᶠ m in Filter.atTop,
        letI := Dlimit.probability m
        ∀ᵐ p ∂Dlimit.P m,
          |TiltedIsing.Impl.jointLimitCovariance
            (TiltedIsing.Impl.jointLimitSurfaceConditional (Dlimit.P m) p.2)
            f.eval (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε := by
    intro f h ε hε
    simpa [Dlimit, ContourKernelHeightExhaustion.toJointLimitHypotheses,
      ContourKernelHeightExhaustion.coupling] using
      (D.conditionalCovarianceDecay f h ε hε)
  have hcond := isingContourKernel_jointLimitConditionalMixing_of_finiteHeightBounds
    (G := ContourKernelPhysicalTranslation n Θ₁ Θ₂) Dlimit hbound
  intro f h
  exact (isingContourKernel_mixing_of_localKernelMixing
    Dlimit Q hQ hstat hbase hcond) f h

/- Statement — `prop:ising-contour-kernel#mixing`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

The finite-height covariance bridge has the following verbatim statement:

```lean
theorem isingContourKernel_finiteHeightCovariance_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hk : 0 < k)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (allowed : IsingContour n Θ₁ Θ₂ M → Prop) (A B : Finset Cube)
    {P : Type*} (paths : Finset P) (weight size : P → ℝ)
    (exceptional : P → Prop) [DecidablePred exceptional]
    (β α r κβ : ℝ) (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ) (Bf Bg : ℝ)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ
      (finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B)
      (Measure.prod
        ((finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B).map Prod.fst)
        ((finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B).map Prod.snd))
      paths weight size exceptional (A.card + B.card) β α r κβ) :
    |TiltedIsing.Impl.jointLimitCovariance
        (finiteHeightContourKernelPairWindowMeasure β n Θ₁ Θ₂ M I allowed A B)
        (fun p => f p.1) (fun p => g p.2)| ≤
      Bf * Bg * (2 * C₀ * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-(k * δ) * β * r))
```

The exhaustion-level conditional transfer has this verbatim statement:

```lean
theorem isingContourKernel_finiteHeightMixing_of_exhaustion
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (D : ContourKernelHeightExhaustion β n Θ₁ Θ₂)
    (Q : Measure ((Cube → Bool) × (Cube → Bool))) [IsProbabilityMeasure Q]
    (hQ : TiltedIsing.Impl.jointLimitLocally D.coupling Q)
    (hstat : ∀ (m : ℕ) (g : ContourKernelPhysicalTranslation n Θ₁ Θ₂),
      (D.coupling m).map (TiltedIsing.Impl.jointLimitTranslation g) = D.coupling m)
    (hbase : TiltedIsing.Impl.JointLimitBaseMixing
      (G := ContourKernelPhysicalTranslation n Θ₁ Θ₂) D.baseLimit) :
    TiltedIsing.Impl.JointLimitMixing
      (G := ContourKernelPhysicalTranslation n Θ₁ Θ₂) Q
```

- `D.coupling` is the concrete finite-height annealed interface/spin sequence.
- `hQ` is a local limit, `hstat` is finite-height invariance under fixed ambient site shifts, and `hbase` is
  mixing of the rooted reference limit.
- `D.conditionalCovarianceDecay` supplies the eventual almost-sure finite-height conditional
  covariance bounds. The preceding averaging helper converts them to the conditional-mixing
  field of `lem:joint-limit`, and the abstract transfer proves mixing of `Q`.
- The finite-height conditional-law pushforward is established in
  `ContourKernelMixingConditionalLaw`. The uniform almost-sure mixing estimate for the
  finite-height contour-bit conditional laws, needed to establish
  `D.conditionalCovarianceDecay`, is not derived here from the fixed-reference local-limit
  mixing bound.

The rooted-interface mixing input comes from Corollary 6.14 [`cor:history-joint-diagonal`]
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the perturbed tiling and geometric history groups
converge jointly to a unique stationary mixing law, independently of approximating windings;
limiting groups are finite and planar, and horizontal-face conditioning has the same convergence.
Its graph node is still `LEAN_STATUS: NOT_STARTED`, and the needed history-group carrier is not
part of this module. Thus `hbase` is the exact base-mixing consequence needed here, kept
conditional; this helper does not claim the upstream corollary. The graph child
`cor:history-joint-diagonal#joint-limit-application` supplies the annealed and
conditional hypotheses used in that upstream corollary. -/

/- Statement for `FiniteHeightContourKernel`.

Verbatim carrier:
`FiniteHeightContourKernel β n Θ₁ Θ₂ M I`.

Source correspondence:
- Fixed finite cylinder and height cutoff: parameters `n Θ₁ Θ₂ M`.
- Fixed bubble-free interface: `I : ErasureInterface n Θ₁ Θ₂ M`.
- Activity `zβ(γ)=exp(-β|γ|):` `contourKernelFamilyWeight`.
- Pairwise compatibility and incompatibility with `I`: `ContourKernelFamily`.
- Normalized finite probability law: `familyLaw`, defined by `PMF.normalize` and the empty
  family's unit weight.
- Sample the gas and XOR its fillings into the interface: `spinLaw_eq` and
  `contourKernelReconstruct`.
- Height or geometric restrictions: `allowed`; for the local restriction it is the actual
  contour/filling/unit-neighborhood containment predicate selected by the caller. -/

end TiltedIsing.Impl.Ising

end
