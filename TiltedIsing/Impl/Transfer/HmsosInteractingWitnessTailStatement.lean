-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InteractingWitnessCount
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
public import TiltedIsing.Impl.Lozenge.TorusExactSector
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMomentsStatement

/-! # Interacting witness tails on the RG carrier

Statement for Theorem 5.48 [`thm:interacting-witness-tail`].
The finite sums use all edge-orbit matchings and all marked witnesses,
including zero-activity witnesses and witnesses that do not lift to the plane.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- Unnormalized canonical weight at liquid weights `(a,b,c)`, with
orientation multipliers `(c,b,a)`, §5.1 [`sec:fat-determinant`]; §5.6 [`sec:interacting-witnesses`]. -/
def interactingWitnessCanonicalWeight {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  rgTorusPatternCompletion coeff M.1 *
    ∏ e ∈ M.1, if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a

/-- Canonical expectation of the witness count of §5.6 [`sec:interacting-witnesses`]. -/
def interactingWitnessCanonicalExpectation {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (w : LiquidHoneycombWeights)
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) : ℝ :=
  (∑' M : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight coeff w M * interactingWitnessCount family x s M.1) /
    (∑' M : RGTorusPerfectEdgeMatching T, interactingWitnessCanonicalWeight coeff w M)

/-- Indicator-restricted completion weight for the prescribed orientation
counts. The liquid edge product cancels inside this sector, the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. -/
def interactingWitnessSectorWeight {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (k : Fin 3 → ℕ)
    (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  if (fun i => (M.1.filter (fun e => e.2 = i)).card) = k then
    rgTorusPatternCompletion coeff M.1
  else 0

/-- Prescribed-sector probability of the witness event, Theorem 5.48 [`thm:interacting-witness-tail`]. -/
def interactingWitnessSectorProbability {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (k : Fin 3 → ℕ)
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) : ℝ :=
  (∑' M : RGTorusPerfectEdgeMatching T,
    interactingWitnessSectorWeight coeff k M *
      interactingWitnessIndicator (interactingWitnessEvent family x s M.1)) /
    (∑' M : RGTorusPerfectEdgeMatching T, interactingWitnessSectorWeight coeff k M)

/-- Exponential and all-order polynomial bounds with a shared volume
regime. The finite-volume variables are introduced by the supplied branch. -/
def InteractingWitnessUniformBounds (branch : ℝ → (ℕ → ℝ → Prop) → Prop)
    (B : ℝ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ᶠ β : ℝ in atTop, branch β (fun s value =>
      value ≤ C * Real.exp (-c * max (s : ℝ) (B β)))) ∧
    ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
      ∀ᶠ β : ℝ in atTop, branch β (fun s value => value ≤ Cq * (1 + (s : ℝ)) ^ (-q))

/-- Theorem 5.48 [`thm:interacting-witness-tail`]. The two branches
fix their respective compact sets before the uniform bounds. Admissible
tori supply the bounded shape regime. -/
def InteractingWitnessTailStatement : Prop :=
  ∀ (Ξ : Type) [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedWitnessBounds D),
    (∀ K : Set NormalizedLiquidWeight, IsCompact K →
      InteractingWitnessUniformBounds
        (fun β bound => β ∈ D.betaRange → ∃ N : ℕ,
          ∀ ξ ∈ D.parameterRange, ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
            N ≤ (T.scale : ℕ) → ∀ w ∈ K,
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              bound s (interactingWitnessCanonicalExpectation
                (D.torusCoefficient β ξ T hT) w.toLiquidHoneycombWeights
                (marked.marked β ξ T hT) x s)) D.fatSize) ∧
    (∀ K : Set (ℝ × ℝ), CompactPositiveSlopes K →
      InteractingWitnessUniformBounds
        (fun β bound => β ∈ D.betaRange → ∃ N : ℕ,
          ∀ ξ ∈ D.parameterRange, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
            (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
            ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
              T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
              ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
                bound s (interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
                  (physicalTorusOrientationCounts n Θ₁ Θ₂) (marked.marked β ξ T hT) x s))
        D.fatSize)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement

```lean
def InteractingWitnessTailStatement : Prop :=
  ∀ (Ξ : Type) [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedWitnessBounds D),
    (∀ K : Set NormalizedLiquidWeight, IsCompact K →
      InteractingWitnessUniformBounds
        (fun β bound => β ∈ D.betaRange → ∃ N : ℕ,
          ∀ ξ ∈ D.parameterRange, ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
            N ≤ (T.scale : ℕ) → ∀ w ∈ K,
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              bound s (interactingWitnessCanonicalExpectation
                (D.torusCoefficient β ξ T hT) w.toLiquidHoneycombWeights
                (marked.marked β ξ T hT) x s)) D.fatSize) ∧
    (∀ K : Set (ℝ × ℝ), CompactPositiveSlopes K →
      InteractingWitnessUniformBounds
        (fun β bound => β ∈ D.betaRange → ∃ N : ℕ,
          ∀ ξ ∈ D.parameterRange, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
            (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
            ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
              T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
              ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
                bound s (interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
                  (physicalTorusOrientationCounts n Θ₁ Θ₂) (marked.marked β ξ T hT) x s))
        D.fatSize)
```

* §5.6 [`sec:interacting-witnesses`]: `D` and `marked` carry bounded shapes and the marked-family
  condition. Both branches fix the compact set before choosing constants.
* Theorem 5.48 [`thm:interacting-witness-tail`]: the first branch estimates the full canonical expected count.
* Theorem 5.48 [`thm:interacting-witness-tail`]: the second branch restricts the completion to the physical
  orientation counts and estimates the event for every triangle and size.
* Theorem 5.48 [`thm:interacting-witness-tail`]: `InteractingWitnessUniformBounds` includes the all-order
  polynomial bound. No embedding or activity filter occurs in either event.
-/
