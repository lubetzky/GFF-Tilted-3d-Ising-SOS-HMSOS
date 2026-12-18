-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeLocalLimit
public import TiltedIsing.Impl.Ising.ContourKernelConcreteLimit
public import TiltedIsing.Impl.Ising.ContourKernelGraphEmbedding
public import TiltedIsing.Impl.Ising.ContourKernelMixingTransport
public import TiltedIsing.Impl.Ising.ContourKernelMixingNode
public import TiltedIsing.Impl.Ising.ContourKernelCommonRootCarrier
public import TiltedIsing.Impl.Ising.ContourKernelExhaustionSteps
public import TiltedIsing.Impl.Ising.ContourKernelInfiniteHeightConditionalCovariance

import Mathlib.Tactic

/-! # Source-facing locality versions

The locality Prop below states the three comparisons in Proposition 6.25 [`prop:ising-contour-kernel`]. The periodic hypothesis uses the graph-embedding reading on the
radius neighborhood. The Prop is proved unconditionally by
`isingContourKernel_localityVersionsStatement`, in a module not included in this release.

The last section of this file (`PropositionOf` and the declarations after it) is a DEPRECATED
conditional assembly of the first parent. The final parent is `isingContourKernel_parentFinal`, also in a module not
included in this release. -/

@[expose] public section
noncomputable section

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

namespace TiltedIsing.Impl.Ising

/-- Pull back the periodic local-limit spin law to the planar finite window using the canonical
quotient map. This is the comparison carrier in the periodic clause of locality
(Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def matchingSectorLocalLimitPlanarPullbackWindowMeasure
    (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset Cube) : Measure (A → Bool) :=
  (matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference).map
    (fun p => fun a : A => p.1 (QuotientAddGroup.mk a.1))

instance matchingSectorLocalLimitPlanarPullbackWindowMeasure_probability
    (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset Cube) :
    IsProbabilityMeasure
      (matchingSectorLocalLimitPlanarPullbackWindowMeasure
        β hβ n Θ₁ Θ₂ M reference A) := by
  let Q := matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference
  letI : IsProbabilityMeasure Q :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability
      β hβ n Θ₁ Θ₂ M reference
  unfold matchingSectorLocalLimitPlanarPullbackWindowMeasure
  infer_instance

/-- Translate a cube class by a fixed period-cube on its quotient cylinder. -/
@[expose] def contourKernelPeriodicCubeTranslationEquiv
    {L : AddSubgroup Cube} (g : CubeClass L) : CubeClass L ≃ CubeClass L where
  toFun x := x + g
  invFun x := x - g
  left_inv x := by simp
  right_inv x := by simp

/-- The corresponding translate of a reference spin field on a periodic cylinder. -/
@[expose] def contourKernelPeriodicReferenceTranslate
    {L : AddSubgroup Cube} (g : CubeClass L) (reference : CubeClass L → Bool) :
    CubeClass L → Bool := fun x => reference (x - g)

/-- The coordinate equivalence between a finite window and its periodic translate. -/
@[expose] noncomputable def contourKernelPeriodicWindowEquiv
    {L : AddSubgroup Cube} (g : CubeClass L) (A : Finset (CubeClass L)) :
    (A → Bool) ≃
      (A.map (contourKernelPeriodicCubeTranslationEquiv g).toEmbedding → Bool) := by
  classical
  let e := contourKernelPeriodicCubeTranslationEquiv g
  refine {
    toFun := fun σ y => σ ⟨e.symm y.1, ?_⟩
    invFun := fun τ x => τ ⟨e x.1,
      Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    have hpre : e.symm y.1 = x := by
      have hh := congrArg e.symm hxy.symm
      simpa [e] using hh
    rw [hpre]
    exact hx
  · intro σ
    funext x
    apply congrArg σ
    apply Subtype.ext
    simp [e]
  · intro τ
    funext y
    apply congrArg τ
    apply Subtype.ext
    simp [e]

/-- The periodic finite-window covariance for the local-limit spin kernels, stated on the
finite window measures used by this module (Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def ContourKernelPeriodicTranslationCovarianceStatement : Prop :=
  ∃ β₀ : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
    ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
        (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
        (g : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)),
        let hβlimit := hβ₀.trans hβ
        let e := contourKernelPeriodicWindowEquiv g A
        let A' := A.map (contourKernelPeriodicCubeTranslationEquiv g).toEmbedding
        ((matchingSectorFixedReferenceLocalLimitJointMeasure
          β hβlimit n Θ₁ Θ₂ M reference).map
          (fun p => A.restrict p.1)).map e =
          (matchingSectorFixedReferenceLocalLimitJointMeasure
            β hβlimit n Θ₁ Θ₂ M
            (contourKernelPeriodicReferenceTranslate g reference)).map
            (fun p => A'.restrict p.1)

/-- The one-Prop statement of the full-lattice reference, cutoff, periodic locality and
translation-covariance claims (Proposition 6.25 [`prop:ising-contour-kernel`]). Its common constants are independent of
the reference, cutoff height, and periods. The periodic chart uses the quotient graph embedding
 and compares the periodic law after pullback to the planar window. -/
def IsingContourKernelLocalityVersionsStatement : Prop :=
  ∃ β₀ : ℝ,
    ∃ hβ₀full : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ hβ₀periodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          (∀ (β : ℝ) (hβ : β₀ ≤ β)
            (reference reference' : Cube → Bool) (A : Finset Cube) (r : ℕ),
            (∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) →
            jointLimitTV
              (fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀full hβ) reference A)
              (fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀full hβ) reference' A) ≤
              C * (A.card : ℝ) * Real.exp (-c * β * r)) ∧
          (∀ (β : ℝ) (hβ : β₀ ≤ β)
            (n Θ₁ Θ₂ : ℕ+)
            (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
            (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
            (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
            (r : ℕ) (H : ℕ+),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M H reference →
            jointLimitTV
              (matchingSectorFixedReferenceCutoffWindowPMF
                β n Θ₁ Θ₂ M H reference A).toMeasure
              (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                β (le_trans hβ₀periodic hβ) n Θ₁ Θ₂ M reference A) ≤
              C * (A.card : ℝ) * Real.exp (-c * β * r)) ∧
          (∀ (β : ℝ) (hβ : β₀ ≤ β)
            (n Θ₁ Θ₂ : ℕ+)
            (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
            (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
            (reference : Cube → Bool)
            (reference' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
            (A : Finset Cube) (r : ℕ),
            IsContourKernelLocalGraphEmbedding
              (contourSectorLattice n Θ₁ Θ₂ M)
              (planarCubeNeighborhood A r) →
            (∀ x ∈ planarCubeNeighborhood A r,
              reference x = reference' (QuotientAddGroup.mk x)) →
            jointLimitTV
              (fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀full hβ) reference A)
              (matchingSectorLocalLimitPlanarPullbackWindowMeasure
                β (le_trans hβ₀periodic hβ) n Θ₁ Θ₂ M reference' A) ≤
              C * (A.card : ℝ) * Real.exp (-c * β * r)) ∧
          ContourKernelFullLatticeTranslationCovarianceStatement ∧
          ContourKernelPeriodicTranslationCovarianceStatement

/- Statement — `IsingContourKernelLocalityVersionsStatement`
(Proposition 6.25 [`prop:ising-contour-kernel`]; graph-embedding reading).

Verbatim Lean statement:

```lean
def IsingContourKernelLocalityVersionsStatement: Prop :=
 ∃ β₀ : ℝ,
 ∃ hβ₀full: fullLatticeContourKernelThreshold ≤ β₀,
 ∃ hβ₀periodic: matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
 ∃ C c: ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
 (∀ (β : ℝ) (hβ : β₀ ≤ β)
 (reference reference' : Cube → Bool) (A: Finset Cube) (r: ℕ),
 (∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) →
 jointLimitTV
 (fullLatticeContourKernelWindowMeasure β
 (le_trans hβ₀full hβ) reference A)
 (fullLatticeContourKernelWindowMeasure β
 (le_trans hβ₀full hβ) reference' A) ≤
 C * (A.card: ℝ) * Real.exp (-c * β * r)) ∧
 (∀ (β : ℝ) (hβ : β₀ ≤ β)
 (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (reference: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
 (A: Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
 (r: ℕ) (H: ℕ+),
 matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
 matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M H reference →
 jointLimitTV
 (matchingSectorFixedReferenceCutoffWindowPMF
 β n Θ₁ Θ₂ M H reference A).toMeasure
 (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
 β (le_trans hβ₀periodic hβ) n Θ₁ Θ₂ M reference A) ≤
 C * (A.card: ℝ) * Real.exp (-c * β * r)) ∧
 (∀ (β : ℝ) (hβ : β₀ ≤ β)
 (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hM: M ∈ gammaCompatible n Θ₁ Θ₂)
 (reference: Cube → Bool)
 (reference' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
 (A: Finset Cube) (r: ℕ),
 IsContourKernelLocalGraphEmbedding
 (contourSectorLattice n Θ₁ Θ₂ M)
 (planarCubeNeighborhood A r) →
 (∀ x ∈ planarCubeNeighborhood A r,
 reference x = reference' (QuotientAddGroup.mk x)) →
 jointLimitTV
 (fullLatticeContourKernelWindowMeasure β
 (le_trans hβ₀full hβ) reference A)
 (matchingSectorLocalLimitPlanarPullbackWindowMeasure
 β (le_trans hβ₀periodic hβ) n Θ₁ Θ₂ M reference' A) ≤
 C * (A.card: ℝ) * Real.exp (-c * β * r)) ∧
 ContourKernelFullLatticeTranslationCovarianceStatement ∧
 ContourKernelPeriodicTranslationCovarianceStatement
```

- Threshold and common constants: the outer existential binders and positivity clauses.
- Full-lattice reference agreement and bound: the first universal clause.
- Cutoff containment and cutoff/infinite-height bound: the second universal clause.
- Periodic graph embedding, reference agreement, pullback, and bound: the third universal clause.
- Uniformity in references, cutoff, and periods: the constants precede all those data.
- The periodic window map is the canonical quotient map on every cube of `A`; `hM` records the
 compatible matching sector.
- Full-lattice window-measure translation covariance is the final conjunct and is used to bridge
 finite-window law covariance to conditional-mean covariance on cylinder observables.
- Periodic local-limit window-measure translation covariance is the last conjunct. -/

/-- DEPRECATED: the `Prop` of a proof term, which makes a step
statement depend on the proof. Replaced by closed step Props. Kept only because
`IsingContourKernelParentConditionalStatement` uses it. -/
def PropositionOf {P : Prop} (_proof : P) : Prop := P

/-- DEPRECATED: first conditional parent package. Its last
conjunct is the degenerate `IsingContourKernelP67bStatement`, and two conjuncts go through
`PropositionOf`. Its replacement `IsingContourKernelParentFinalStatement`, stated with closed Props and the joint-limit
clause `IsingContourKernelP67bJointLimitStatement`, is in a module not included in this release. -/
def IsingContourKernelParentConditionalStatement : Prop :=
  IsingContourKernelLocalityVersionsStatement ∧
    PropositionOf TiltedIsing.Impl.Ising.isingContourKernel_localLimitExistence ∧
    PropositionOf TiltedIsing.Impl.Ising.isingContourKernel_mixing_fixedReference_commonConstants ∧
    IsingContourKernelP67bStatement

/-- DEPRECATED: the degenerate clause
`IsingContourKernelP67bStatement` follows from the locality package. It is not the source's clause
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]); the source form is `IsingContourKernelP67bJointLimitStatement`, proved from the locality package by
`isingContourKernelP67bJointLimit_of_localityVersions`; both are in a module not included in this release. -/
theorem isingContourKernel_infiniteHeightCommonRootJointMixing_of_P67a
    (hlocality : IsingContourKernelLocalityVersionsStatement) :
    IsingContourKernelP67bStatement := by
  rcases hlocality with ⟨_, _, _, _, _, _, _, _, hclauses⟩
  rcases hclauses with ⟨_, _, _, hwindowCovariance, _⟩
  exact contourKernelInfiniteHeightCommonRootJointMixing_of_windowCovariance hwindowCovariance

/-- DEPRECATED: see `IsingContourKernelParentConditionalStatement`. The final parent
`isingContourKernel_parentFinal` is in a module not included in this release. -/
theorem isingContourKernel_parent_conditional_on_localityVersions
    (hlocality : IsingContourKernelLocalityVersionsStatement) :
    IsingContourKernelParentConditionalStatement := by
  refine ⟨hlocality, TiltedIsing.Impl.Ising.isingContourKernel_localLimitExistence,
    TiltedIsing.Impl.Ising.isingContourKernel_mixing_fixedReference_commonConstants,
    isingContourKernel_infiniteHeightCommonRootJointMixing_of_P67a hlocality⟩

/- DEPRECATED statement — first conditional assembly of `prop:ising-contour-kernel`
(Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_parent_conditional_on_localityVersions
 (hlocality: IsingContourKernelLocalityVersionsStatement):
 IsingContourKernelParentConditionalStatement
```

- The exact `#locality-versions` node statement is the sole named premise (it is proved by
 `isingContourKernel_localityVersionsStatement`, and the premise is discharged in
 `isingContourKernel_parentFinal`; both are in modules not included in this release).
- The local-limit and factors are the compiled dependency declarations.
- The factor applies the joint-action mixing consumer to the infinite-height common-root
 history/spin law. Its only source hypothesis is mixing of the rooted-history marginal. -/

end TiltedIsing.Impl.Ising
end
