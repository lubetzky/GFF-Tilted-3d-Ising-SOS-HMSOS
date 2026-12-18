-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FiberPartition
public import TiltedIsing.Impl.Tetris.PolymerFactorization
public import TiltedIsing.Impl.Lozenge.TorusLattice

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- The transverse square of a cube when sorting along coordinate `i`. -/
def axisPlanePoint (i : Fin 3) (c : Cube) : Square :=
  match i with
  | 0 => (c.2.1, c.2.2)
  | 1 => (c.1, c.2.2)
  | 2 => (c.1, c.2.1)

/-- The additive projection onto the plane transverse to sorting coordinate `i`. -/
def axisProjection (i : Fin 3) : Cube →+ Square where
  toFun := axisPlanePoint i
  map_zero' := by fin_cases i <;> rfl
  map_add' _ _ := by fin_cases i <;> rfl

/-- The period map projected onto the plane transverse to direction `i`. -/
def axisPeriodMap (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) : Square →+ Square :=
  (axisProjection i).comp (physicalPeriods n Θ₁ Θ₂)

/-- The direction-specific transverse quotient torus. In particular, the outer and inner
supports inhabit the quotients for directions `0` and `1`, respectively, and are never
identified (§3.2 [`sec:sos`]). -/
abbrev AxisSquareTorus (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :=
  Square ⧸ (axisPeriodMap n Θ₁ Θ₂ i).range

/-- A periodic surface in the source's fixed tilted sector. The finite slab cutoff is
existentially hidden, so it is not an additional parameter of a history
(Definition 3.13 [`def:two-step-history`]). -/
abbrev PeriodicTorusSurface (n Θ₁ Θ₂ : ℕ+) :=
  {σ : Cube → Bool // ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}

/-- Star adjacency on a quotient square torus, witnessed by adjacent lifted squares. -/
def AxisQuotientSqStarAdj {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (q r : AxisSquareTorus n Θ₁ Θ₂ i) : Prop :=
  ∃ x y : Square,
    (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) = q ∧
      (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) = r ∧ SqStarAdj x y

/-- The lift of a quotient support to the corresponding transverse covering plane. -/
def axisSupportLift {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Set Square :=
  (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ⁻¹' D

/-- Star-connectedness within a support on the direction-specific transverse torus: every edge
in each witnessing path has both endpoints in the support. -/
def AxisQuotientSqStarConnected {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Prop :=
  ∀ q r, q ∈ D → r ∈ D →
    Relation.ReflTransGen
      (fun a b => a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b) q r

/-- A family of supports is pairwise disjoint and non-star-adjacent on its quotient torus. -/
def PairwiseHistorySeparated {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {k : ℕ}
    (D : Fin k → Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Prop :=
  ∀ a b, a ≠ b → ∀ q ∈ D a, ∀ r ∈ D b,
    ¬ (q = r ∨ AxisQuotientSqStarAdj i q r)

/-- The support on the transverse plane where a configuration differs from its reference along
sorting fibers in direction `i`. -/
def axisDefectSupport (i : Fin 3) (σ φ : Cube → Bool) : Set Square :=
  {v | axisFiber i σ v ≠ axisFiber i φ v}
where
  axisFiber (i : Fin 3) (σ : Cube → Bool) (v : Square) : ℤ → Bool :=
    fiber i σ (axisFiberBase i v)
  axisFiberBase (i : Fin 3) (v : Square) : Cube :=
    match i with
    | 0 => (0, v.1, v.2)
    | 1 => (v.1, 0, v.2)
    | 2 => (v.1, v.2, 0)

/-- A one-step defect on a finite tilted carrier. Its support is connected on the quotient
transverse torus; `supportLiftEq` identifies every disagreement fiber with the lift of that
support. The Tetris image and retained configuration record the source's `D`-defect. -/
structure AxisTorusDefect (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (φ : Cube → Bool) where
  configuration : Cube → Bool
  support : Set (AxisSquareTorus n Θ₁ Θ₂ i)
  periodicBubbleFree : ∃ M : ℕ,
    configuration ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M configuration
  tetrisImage : tetris i configuration = φ
  supportLiftEq : axisDefectSupport i configuration φ = axisSupportLift i support
  connected : AxisQuotientSqStarConnected i support

/-- Two defects in one family have disjoint, non-star-adjacent supports on their common quotient.
-/
def AxisDefectFamilySeparated {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
    ∀ q ∈ d.support, ∀ r ∈ e.support,
      ¬ (q = r ∨ AxisQuotientSqStarAdj i q r)

/-- Combine an unordered family of inverse-step defects by using the defect configuration on the
lift of its support and the reference elsewhere. The source families have separated supports, so
at most one family member supplies a value at any quotient square (Definition 3.13 [`def:two-step-history`]). -/
noncomputable def combineAxisDefectFamily (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (φ : Cube → Bool)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) (c : Cube) : Bool := by
  classical
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  by_cases h : ∃ d, d ∈ D ∧ q ∈ d.support
  · have hUnique : ∃! d, d ∈ D ∧ q ∈ d.support := by
      rcases h with ⟨d, hd, hq⟩
      refine ⟨d, ⟨hd, hq⟩, ?_⟩
      intro e he
      by_contra hne
      exact (hD d hd e he.1 (Ne.symm hne) q hq q he.2) (Or.inl rfl)
    exact (Classical.choose hUnique).configuration c
  · exact φ c

/-- A two-step SOS history over a monotone periodic reference. Its outer and inner defect families
are finsets of defects, so their order and repetitions do not encode extra histories. Each support
is nonempty, and supports within a family are pairwise disjoint and non-star-adjacent. The two
families live on the distinct direction-`0` and direction-`1` quotient tori. Their patch
combinations are the intermediate HMSOS surface and final SOS surface. The excess is
`E₁(H;φ)+E₂(S;H)` (Definition 3.13 [`def:two-step-history`]). -/
structure twoStepHistory (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφMonotone : IsMonotoneSurface φ.1) where
  outerDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1)
  outerSupportsNonempty : ∀ d ∈ outerDefects, d.support.Nonempty
  outerSeparated : AxisDefectFamilySeparated outerDefects
  intermediate : Cube → Bool
  intermediatePeriodic : ∃ M : ℕ,
    intermediate ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  intermediateHmsos : IsHMSOSSurface intermediate
  intermediateIsPatch : intermediate =
    combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 outerDefects outerSeparated
  outerTetris : tetris 0 intermediate = φ.1
  innerDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 intermediate)
  innerSupportsNonempty : ∀ d ∈ innerDefects, d.support.Nonempty
  innerSeparated : AxisDefectFamilySeparated innerDefects
  finalSurface : Cube → Bool
  finalPeriodic : ∃ M : ℕ, finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  finalSos : IsSosInputSurface finalSurface
  finalIsPatch : finalSurface =
    combineAxisDefectFamily n Θ₁ Θ₂ 1 intermediate innerDefects innerSeparated
  innerTetris : tetris 1 finalSurface = intermediate

/-- The retained excess of a two-step history, namely `E₁(H;φ)+E₂(S;H)` on the periodic
carrier (Definition 3.13 [`def:two-step-history`]). -/
noncomputable def twoStepHistory.excess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone) : ℝ :=
  ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
      TiltedIsing.isingEnergy n φ.1) +
    ((TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
      TiltedIsing.isingEnergy n h.intermediate)

end TiltedIsing.Impl.Sos

end
