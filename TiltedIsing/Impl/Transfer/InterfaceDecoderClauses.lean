-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointCarrier
public import TiltedIsing.Impl.Transfer.InterfacePhysicalHistoryCarrier

/-! # The substantive clauses of the source's decoding map, stated as the source states them

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and Lemma 6.15 [`lem:physical-reconstruction`]. The weaker `InterfaceJointPhysicalDecoderStatement` was satisfied by a constant all-plus decoder, because it
asserted neither agreement with the finite-volume construction, nor translation covariance, nor the
`A₃(o)` conditioning, nor the domain of the Tetris maps. This file defines the clauses that are
independent of the finite-volume laws:

* `InterfacePhysicalHistoryFiberEnds`: the source's `T₃ I = S`, `T₂ S = H`, `T₁ H = φ` presuppose that
  the three Tetris maps are defined on their sources (Definition 2.1 [`def:tetris-charge`]: domain = configurations with
  fiber ends); the Lean `tetris` is a total extension (`sorted` of a fiber without ends is the graph
  column of charge `0`).
* `InterfaceDecodedIntegerJointConvergence`: the decoded integer `S(x)` converges jointly with the
  history (eq. (6.19) [`eq:palm-reference-slopes`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`]); `columnHeight` is not a cylinder function, so this is
  not a consequence of local convergence of the histories.
* `InterfaceDecoderLocalDetermination`, `InterfaceDecoderTranslationCovariant`,
  `InterfaceDecoderFiniteVolumeAgreement`: the three properties of the decoding map, under the
  conditioned law `μJ(· | A₃(o))` (Lemma 6.15 [`lem:physical-reconstruction`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory
open TiltedIsing.Impl.Tetris

/-! ## The ends clause and the root of the finite-volume laws -/

/-- The three Tetris maps of the source are defined on the three spin fields: the interface has
vertical fiber ends (`T₃ I` is defined), the sorting field has `e₂`-fiber ends (`T₂ S` is defined),
and the middle field has `e₁`-fiber ends (`T₁ H` is defined).  Source: Definition 2.1 [`def:tetris-charge`] (the domain of the
Tetris map) and Theorem 6.3 [`thm:interface-gff-complete`]. -/
def InterfacePhysicalHistoryFiberEnds (h : InterfacePhysicalHistory) : Prop :=
  HasFiberEnds 2 h.interface ∧ HasFiberEnds 1 h.sorting ∧ HasFiberEnds 0 h.middle

/-! ## The decoded integer converges jointly with the history -/

/-- The decoded integer `S(x) = columnHeight (T₃ I) x` converges jointly with the history, without
loss of mass (Lemma 6.15 [`lem:physical-reconstruction`]: "a further vertical rerooting by a decoded
integer preserves local convergence"; the proof restricts the integer to `[-L,L]` and lets
`L → ∞`, the proof of Lemma 6.15 [`lem:physical-reconstruction`]; Theorem 6.4 [`thm:ising-gff-complete`] states local convergence of the history rooted by `S(o) = 0`).  Elementary form of weak convergence on `ℤ × (history carrier)` with the
discrete topology on `ℤ`: (i) every cylinder event jointly with `S(x) = k` converges; (ii) the
integer is tight under the finite-volume laws. -/
def InterfaceDecodedIntegerJointConvergence
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory) : Prop :=
  (∀ (x : ℤ × ℤ) (k : ℤ) (A : Finset Cube) (η : Cube → Bool × Bool × Bool × Bool),
    Tendsto (fun n => (Q n).real
        ({h | TiltedIsing.columnHeight h.sorting x = k} ∩ interfacePhysicalHistoryCylinder A η))
      atTop
      (𝓝 (μ.real ({h | TiltedIsing.columnHeight h.sorting x = k} ∩
        interfacePhysicalHistoryCylinder A η)))) ∧
  ∀ (x : ℤ × ℤ) (ε : ℝ), 0 < ε → ∃ K : ℕ,
    ∀ᶠ n in atTop, (Q n).real {h | (K : ℤ) < |TiltedIsing.columnHeight h.sorting x|} < ε

/-- Local determination (the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.15 [`lem:physical-reconstruction`]: "almost surely the data in every finite physical window are determined by a finite diagonal patch and a finite list of finite plane defects with values in a countable discrete space"), under the conditioned law: for every
finite set `A` of cubes, almost surely in `x` there is a finite diagonal patch `B`, depending on
`x`, such that every `y` agreeing with `x` on `B` has the same decoded fields on `A`. -/
def InterfaceDecoderLocalDetermination
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (decode : InterfaceJointLimitConfiguration → InterfacePhysicalHistory) : Prop :=
  ∀ A : Finset Cube,
    ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
      ∃ B : Finset (ℤ × ℤ),
        ∀ y : InterfaceJointLimitConfiguration,
          (∀ z ∈ B, x.1 z = y.1 z ∧ x.2 z = y.2 z) →
          ∀ c ∈ A,
            (decode x).interface c = (decode y).interface c ∧
            (decode x).sorting c = (decode y).sorting c ∧
            (decode x).middle c = (decode y).middle c ∧
            (decode x).reference c = (decode y).reference c

/-- The diagonal site of the horizontal face over the physical column `v` of a rooted decoded
history: the diagonal projection `(v₁ - φ(v), v₂ - φ(v))` of the horizontal face of the reference
surface over `v` (`physicalHorizontalAnchor`, `Transfer/PhysicalReconstructionPalmGeometry.lean`;
the origin column is anchored at the origin site because `φ(0) = 0`). -/
def interfaceColumnAnchorSite (φ : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1 - φ v, v.2 - φ v)

/-- Translation covariance of the decoding (Lemma 6.15 [`lem:physical-reconstruction`]: "Assume this decoding is translation covariant"; the proof of Lemma 6.15 [`lem:physical-reconstruction`]: "On the proper lift these are two physical base squares, and moving between them is exactly a physical translation followed by common rerooting"): under the conditioned law,
almost surely, for every physical translation `v` the horizontal face over the column `v` of the
decoded reference lies at the diagonal site `w = interfaceColumnAnchorSite φ v` (orientation `2`
there), and decoding the configuration seen from `w` is the physical translation of the decoded
history followed by the common rerooting. -/
def InterfaceDecoderTranslationCovariant
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (decode : InterfaceJointLimitConfiguration → InterfacePhysicalHistory) : Prop :=
  ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
    ∀ v : ℤ × ℤ,
      let w := interfaceColumnAnchorSite
        (TiltedIsing.columnHeight (decode x).reference) v
      x.2 w = 2 ∧
        decode (interfaceJointLimitShift w x) = interfacePhysicalHistoryShift v (decode x)

/-- Agreement with the finite-volume construction (the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`];
Lemma 6.15 [`lem:physical-reconstruction`]: the hypothesis that the decoding "gives the same data in every sufficiently large volume with the specified patch and defect list"), at the level of laws: for every cylinder event of
the physical history, the finite-volume physical law `Q n` and the decoded finite-volume joint law
conditioned on `A₃(o)` have asymptotically equal masses.  (With the finite-volume encoder this is
the statement that the decoder reproduces the physical interface on the specified patch.) -/
def InterfaceDecoderFiniteVolumeAgreement
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (Q : ℕ+ → Measure InterfacePhysicalHistory)
    (decode : InterfaceJointLimitConfiguration → InterfacePhysicalHistory) : Prop :=
  ∀ (A : Finset Cube) (η : Cube → Bool × Bool × Bool × Bool),
    Tendsto (fun n =>
      |(Q n).real (interfacePhysicalHistoryCylinder A η) -
        ((P n : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]).real
          (decode ⁻¹' interfacePhysicalHistoryCylinder A η)|) atTop (𝓝 0)


end TiltedIsing.Impl.Transfer

end
