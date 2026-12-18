-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointDiagonalCorollary
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional

/-! # The perturbed interface joint diagonal limit, on the cylinder carrier

Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the perturbed
interface tiling and its geometric history groups converge jointly to a unique stationary mixing
law, every limiting group is finite and planar, and horizontal-face conditioning has the same
convergence.

This module proves a conditional variant of the corollary on its own carrier `InterfaceJointSample`,
whose base datum at a site is the orientation of the reference lozenge together with its absolute
diagonal height (see the carrier note at the end of this file). It uses the product (cylinder)
sigma-algebra on base and surface data, as in the countable discrete cylinder convention of
Lemma 6.7 [`lem:joint-limit`], and an `Option` surface datum
whose `none` records that some group anchored at the site is not finite planar. The exceptional
value is what makes finiteness and planarity of the limiting groups (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) a statement about
the limit rather than a property of the carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter Topology TiltedIsing.Impl

instance : Countable InterfaceColumnTransitionData :=
  Function.Injective.countable
    (f := fun d : InterfaceColumnTransitionData => (d.lowerTail, d.heights))
    (by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

instance : Countable InterfaceJointLimitGroup :=
  Function.Injective.countable
    (f := fun g : InterfaceJointLimitGroup =>
      (g.pattern, g.firstStageChanges, g.secondStageChanges, g.thirdStageColumns, g.excess))
    (by
      rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

/-- The base datum of this variant carrier at a site of the diagonal plane: the orientation of the
reference lozenge and its absolute diagonal height. The carrier `InterfaceJointLimitConfiguration`
records the orientation only (`InterfaceJointLimitBase`). -/
abbrev InterfaceJointBase := Fin 3 × ℤ

/-- The surface datum at a site: the finite set of finite planar geometric groups anchored there,
or `none` when some group anchored there is not finite planar (it wraps the torus, or is not
contained in a finite window). -/
abbrev InterfaceJointSurface := Option (Finset InterfaceJointLimitGroup)

instance : MeasurableSpace InterfaceJointSurface := ⊤

instance : DiscreteMeasurableSpace InterfaceJointSurface := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The joint reference-and-groups carrier with the product sigma-algebra. -/
abbrev InterfaceJointSample := JointDiagonalConfig InterfaceJointBase InterfaceJointSurface

/-- The horizontal face: the reference lozenge at the origin has orientation `2`. -/
def interfaceHorizontalFaceBase : Set InterfaceJointBase := {b | b.1 = 2}

/-- The statement of Corollary 6.14 [`cor:history-joint-diagonal`] for a sequence `P` of finite-volume
joint laws on the cylinder carrier. -/
def InterfaceJointDiagonalLimitStatementProd (P : ℕ → Measure InterfaceJointSample) : Prop :=
  JointDiagonalLimitStatement P (fun w : InterfaceJointSurface => w.isSome)
    interfaceHorizontalFaceBase

/-- Corollary 6.14 [`cor:history-joint-diagonal`] at depth three (the interface histories, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), from its named inputs.

This is the proof of the corollary at depth three, by the argument the paper also uses at depth one
(HMSOS) and depth two (SOS), with the
interface-specific inputs kept as hypotheses, stated on the carrier `InterfaceJointSample`, whose
base datum also records the absolute diagonal height:

* `hstat`, `hface`: the finite-volume coupling is stationary under translations of the diagonal
  torus, and the horizontal face has limiting probability `ρ = ρ₃ > 0`
  (Proposition 6.19 [`prop:physical-interface-law`]);
* `hbaseConv`, `hbaseMix`: the base marginal, orientations together with absolute diagonal heights,
  converges locally to a mixing law `ν`. Theorem 5.1 [`thm:coefficient-rg`] gives a unique stationary
  mixing limit of the matchings, that is of the orientations, and does not assert stationarity or
  mixing of absolute heights. On this carrier `hbaseMix`, and `hstat` for the height coordinate, are
  therefore stronger than the inputs used in the proof of the corollary (stationary finite laws and
  a unique mixing limit of the reference tiling); the orientation-only carrier is
  `InterfaceJointLimitConfiguration`;
* `hann'`, `hcov`: the annealed approximation and its covariance counterpart
  (`prop:interface-perturbed-conditional-locality`, eq. (6.29) [`eq:sos-annealed-locality`],
  Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]), with errors `Ca * |A| * ε r` and `Cc * ‖F‖ ‖G‖ * |A| * ε r`, `ε r → 0`
  (`ε r = e^{-cβ^{3/10} r} + e^{-cRr}`);
* `hlift`, `hKplanar`: the restricted kernel is a probability law on finite planar groups,
  determined by a finite base window, and equal to its planar version for large periods
  (`#kernel-law`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], anchored lifting).

Conclusion (`#joint-limit-application`, `#limit-groups-finite-planar`, `#horizontal-conditioning`,
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the unique stationary mixing local limit, every limiting group finite and planar,
and convergence of the horizontal-face conditioning. -/
theorem interfacePerturbedJointDiagonal_of_annealedLocality
    (P : ℕ → Measure InterfaceJointSample) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (hstat : ∀ (n : ℕ) (g : JointDiagonalShift),
      (P n).map (jointLimitTranslation (V := InterfaceJointBase) (W := InterfaceJointSurface) g) =
        P n)
    (ν : Measure ((ℤ × ℤ) → InterfaceJointBase)) [hν : IsProbabilityMeasure ν]
    (hbaseConv : ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → InterfaceJointBase),
      Tendsto (fun n => P n {p | ∀ i ∈ C, p.2 i = η i}) atTop
        (𝓝 (ν {φ | ∀ i ∈ C, φ i = η i})))
    (hbaseMix : JointLimitBaseMixing (G := JointDiagonalShift) ν)
    (Good : Finset (ℤ × ℤ) → ℕ → Prop) (hgood : ∀ A, ∀ᶠ r in atTop, Good A r)
    (B : Finset (ℤ × ℤ) → ℕ → Finset (ℤ × ℤ))
    (K : (A : Finset (ℤ × ℤ)) → (r : ℕ) →
      Kernel (B A r → InterfaceJointBase) (A → InterfaceJointSurface))
    [hK : ∀ A r, IsMarkovKernel (K A r)]
    (Kt : ℕ → (A : Finset (ℤ × ℤ)) → (r : ℕ) →
      Kernel (B A r → InterfaceJointBase) (A → InterfaceJointSurface))
    (Ca Cc : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hann' : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∫ p, jointLimitTV (jointLimitConditional (P n) A p.2)
        (Kt n A r ((B A r).restrict p.2)) ∂P n ≤ Ca * A.card * ε r + η)
    (hlift : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ᶠ n in atTop,
      ∀ᵐ p ∂P n, Kt n A r ((B A r).restrict p.2) = K A r ((B A r).restrict p.2))
    (hcov : ∀ (f h : JointLimitCylinder (ℤ × ℤ) InterfaceJointSurface) (r : ℕ)
      (g : JointDiagonalShift),
      (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
        jointLimitConditionalCovariance (P n) f h g ≤
          Cc * f.bound * h.bound * f.window.card * ε r + η)
    (hKplanar : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ (b : B A r → InterfaceJointBase),
      ∀ᵐ s ∂(K A r b), ∀ x : A, (s x).isSome)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hface : Tendsto (fun n => (P n).real (jointDiagonalFace interfaceHorizontalFaceBase)) atTop
      (𝓝 ρ)) :
    InterfaceJointDiagonalLimitStatementProd P :=
  jointDiagonal_of_annealedLocality_of_kernelLaw P hstat ν hbaseConv hbaseMix Good hgood B K Kt
    Ca Cc ε hε hann' hlift hcov (fun w : InterfaceJointSurface => w.isSome) hKplanar
    interfaceHorizontalFaceBase ρ hρ hface

/-!
## Statement — `interfacePerturbedJointDiagonal_of_annealedLocality`

Source: Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (statement),
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (proof; steps `#kernel-law` §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], `#joint-limit-application` §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`],
`#limit-groups-finite-planar` §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], `#horizontal-conditioning` §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
This theorem is conditional (name contains `_of_`) and does not count as a source result.

Lean conclusion, verbatim:

```lean
def InterfaceJointDiagonalLimitStatementProd (P : ℕ → Measure InterfaceJointSample) : Prop :=
  JointDiagonalLimitStatement P (fun w : InterfaceJointSurface => w.isSome)
    interfaceHorizontalFaceBase
```

Unfolding (see `JointDiagonalLimitStatement` in `Probability/JointDiagonalCorollary.lean`) to: there is
a probability measure `Q` on `(ℤ² → Option (Finset InterfaceJointLimitGroup)) × (ℤ² → Fin 3 × ℤ)` with
the product sigma-algebra such that `P` converges locally to `Q`, window marginals converge in total
variation with tight window laws (countable data, including third-stage transition heights),
`Q` is stationary under `ℤ²` and mixing against all measurable events, `Q`-a.e. no anchored group
list is `none` (every limiting group is finite and planar), horizontal-face conditioning
(`orientation = 2` at the origin) has positive limit probability and preserves convergence on all
finite windows, and `Q` is the only probability measure that `P` converges to locally.

Quantifier order and constants: see the statement in `JointDiagonalCorollary.lean`. `β`, the
perturbation `U` and the slopes are fixed before `P` (they are not quantified here because `P` is
their output); `Ca, Cc` stand for the source's `C`, and `ε r` for
`e^{-cβ^{3/10} r} + e^{-cRr}`.

Premises, none discharged here: `hstat`, `hface` (`prop:physical-interface-law`); `hbaseConv`,
`hbaseMix` (stated for orientations and absolute heights; Theorem 5.1 [`thm:coefficient-rg`] concerns the
orientations only); `hann'`, `hcov`
(`prop:interface-perturbed-conditional-locality`, eq. (6.29) [`eq:sos-annealed-locality`]);
`hlift`, `hKplanar` (`#kernel-law`, anchored lifting). The sequence `P` itself, the encoder of the
actual finite-volume histories into `InterfaceJointSample`, is also not constructed.

Carrier note: `InterfaceJointDiagonalLimitStatement` (`InterfaceTheoremConditional.lean`) is stated
on `InterfaceJointLimitConfiguration` (`InterfaceJointCarrier.lean`), which also carries the product
sigma-algebra and the exceptional value `none`, but whose base datum is the orientation alone. It is
derived for the interface joint laws by `interfaceJointDiagonalLimit_of_imageWitnessTail` and used in
`Theorem1InterfaceCoupling.lean`, without the theorem of this module. Besides the base datum, the
present statement indexes the laws by `ℕ` and also asserts total-variation convergence and
tightness of the window marginals.
-/

end TiltedIsing.Impl.Transfer

end
