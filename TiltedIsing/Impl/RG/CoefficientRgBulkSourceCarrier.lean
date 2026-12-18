-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftMeanSlope
public import TiltedIsing.Impl.RG.DefsAdmissible
public import Mathlib.Analysis.Analytic.Basic

/-!
# Cumulant and response carriers for coefficient-RG

The source coefficients in this carrier are the conclusion of
`thm:bulk-source-functional` (Theorem 5.34 [`thm:bulk-source-functional`]). The local carrier makes
the law-side cumulant and the diameter appearing in `eq:bulk-response-decay`
explicit. It does not pretend that the abstract `SourceCycleKernel` model
has been identified with the actual extracted kernels `W_{j,m}`; that
identification is not made here.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer
open scoped BigOperators

noncomputable section

/-- An anchored oriented edge of the plane honeycomb. -/
abbrev CoefficientRgEdge := HexCoord × Fin 3

/-- The indicator of the oriented edge at a black triangle. -/
def coefficientRgEdgeIndicator (M : PlaneHoneycombMatching)
    (e : CoefficientRgEdge) : ℝ :=
  if M.val (blackVertex e.1) = e.2 then 1 else 0

/-- The raw block moment of a finite collection of edge observations, with
repeated coordinates retained, Theorem 5.34 [`thm:bulk-source-functional`]. -/
noncomputable def coefficientRgEdgeBlockMoment
    (L : StationaryErgodicLozengeLaw) {m : ℕ}
    (e : Fin m → CoefficientRgEdge) (B : Finset (Fin m)) : ℝ :=
  ∫ M, ∏ i ∈ B, coefficientRgEdgeIndicator M (e i) ∂L.measure

/-- A finite set partition of the labeled occurrences in an edge tuple. -/
def IsCoefficientRgSetPartition {m : ℕ}
    (π : Finset (Finset (Fin m))) : Prop :=
  (∀ B ∈ π, B.Nonempty) ∧
  π.biUnion (fun B => B) = Finset.univ ∧
  ∀ B ∈ π, ∀ C ∈ π, B ≠ C → Disjoint B C

/-- Joint edge cumulant, in its moment–partition formula. Labels in `Fin m`
are retained, so coincident edge arguments are not identified, Theorem 5.34 [`thm:bulk-source-functional`]. -/
noncomputable def coefficientRgEdgeCumulant
    (L : StationaryErgodicLozengeLaw) (m : ℕ)
    (e : Fin m → CoefficientRgEdge) : ℝ := by
  classical
  exact if hm : m = 0 then 0 else
    ∑ π ∈ (Finset.univ : Finset (Finset (Finset (Fin m)))).filter
        IsCoefficientRgSetPartition,
      ((-1 : ℝ) ^ (π.card - 1) * (Nat.factorial (π.card - 1) : ℝ)) *
        ∏ B ∈ π, coefficientRgEdgeBlockMoment L e B

/-- Diameter of the ordered edge-anchor tuple, using the Euclidean distance
between the lattice anchors as in the definition preceding
`eq:bulk-response-decay`, §5.5.1 [`sec:bulk-sources`]. -/
noncomputable def coefficientRgEdgeTupleDiameter {m : ℕ}
    (e : Fin m → CoefficientRgEdge) : ℝ :=
  if hm : m = 0 then 0 else
    (Finset.univ : Finset (Fin m × Fin m)).sup'
      (by
        have hm' : 0 < m := Nat.pos_of_ne_zero hm
        exact ⟨(⟨0, hm'⟩, ⟨0, hm'⟩), Finset.mem_univ _⟩)
      (fun ij : Fin m × Fin m =>
        Real.sqrt
          ((((e ij.1).1.1 - (e ij.2).1.1 : ℤ) : ℝ) ^ 2 +
           (((e ij.1).1.2 - (e ij.2).1.2 : ℤ) : ℝ) ^ 2))

/-! ### The analytic finite-source functional of `thm:bulk-source-functional` -/

/-- Finite source vectors supported on a fixed finite edge set. The norm is
the finite-dimensional sup norm, so its open balls are precisely source
polydiscs, Theorem 5.34 [`thm:bulk-source-functional`]. -/
abbrev CoefficientRgFiniteSource (F : Finset CoefficientRgEdge) :=
  {e : CoefficientRgEdge // e ∈ F} → ℂ

/-- The truncation `S_<J = S_UV + ∑_{j<J} S_j`, Theorem 5.34 [`thm:bulk-source-functional`]. -/
noncomputable def coefficientRgSourceTruncation
    (F : Finset CoefficientRgEdge)
    (Suv : CoefficientRgFiniteSource F → ℂ)
    (Sj : ℕ → CoefficientRgFiniteSource F → ℂ)
    (J : ℕ) (A : CoefficientRgFiniteSource F) : ℂ :=
  Suv A + ∑ j ∈ Finset.range J, Sj j A

/-- Extend a source supported on `F` by zero to a larger finite edge set
`G`, preserving the same physical source assignments. -/
def coefficientRgSourceExtend {F G : Finset CoefficientRgEdge}
    (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F) :
    CoefficientRgFiniteSource G :=
  fun e => if h : e.1 ∈ F then A ⟨e.1, h⟩ else 0

/-- The actual analytic source-series output of `thm:bulk-source-functional`.
The radius, uniform tail on a smaller closed polydisc, vanishing at zero,
and analytic dependence are all part of the source conclusion,
Theorem 5.34 [`thm:bulk-source-functional`]. -/
structure CoefficientRgFiniteSourceFunctional
    (F : Finset CoefficientRgEdge) where
  ultraviolet : CoefficientRgFiniteSource F → ℂ
  scaleTerm : ℕ → CoefficientRgFiniteSource F → ℂ
  limit : CoefficientRgFiniteSource F → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  smallerRadius : ℝ
  smallerRadius_pos : 0 < smallerRadius
  smallerRadius_lt : smallerRadius < radius
  scale_summable : ∀ A : CoefficientRgFiniteSource F,
    ‖A‖ < radius → Summable (fun j => scaleTerm j A)
  series_eq : ∀ A : CoefficientRgFiniteSource F, ‖A‖ < radius →
    limit A = ultraviolet A + ∑' j, scaleTerm j A
  analytic : AnalyticOnNhd ℂ limit {A : CoefficientRgFiniteSource F | ‖A‖ < radius}
  vanishes_at_zero : limit 0 = 0
  tailConstant : ℝ
  tailConstant_pos : 0 < tailConstant
  infrared_tail : ∀ A : CoefficientRgFiniteSource F, ‖A‖ ≤ smallerRadius →
    ∀ J : ℕ,
      ‖limit A - coefficientRgSourceTruncation F ultraviolet scaleTerm J A‖ ≤
        tailConstant * (2 : ℝ) ^ (-(3 : ℝ) * (J : ℝ) / 4)

/-- The bulk-source response output at a stationary law: source coefficients
are derivatives of the analytic `S∞` source functional, agree with the law's
edge cumulants, are translation covariant, and satisfy the one-source and
response bounds of `thm:bulk-source-functional` and `eq:bulk-response-decay`,
Theorem 5.34 [`thm:bulk-source-functional`]. -/
structure CoefficientRgBulkSourceResponseData
    (L : StationaryErgodicLozengeLaw) where
  sourceFunctional : ∀ F : Finset CoefficientRgEdge,
    CoefficientRgFiniteSourceFunctional F
  source_restriction_compatible : ∀ (F G : Finset CoefficientRgEdge)
      (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F),
    (sourceFunctional F).limit A =
      (sourceFunctional G).limit (coefficientRgSourceExtend hFG A)
  coefficient : ∀ m : ℕ, (Fin m → CoefficientRgEdge) → ℂ
  cumulant_eq : ∀ (m : ℕ) (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge),
    Complex.ofReal (coefficientRgEdgeCumulant L m e) = coefficient m e
  translation_covariant : ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge)
      (d : HexCoord),
    coefficient m (fun i => ((e i).1 + d, (e i).2)) = coefficient m e
  C : ℝ
  C_pos : 0 < C
  s₀ : ℝ
  s₀_pos : 0 < s₀
  one_source_bound : ∀ e : CoefficientRgEdge, ‖coefficient 1 (fun _ => e)‖ ≤ C
  response_decay : ∀ (m : ℕ), 2 ≤ m → ∀ e : Fin m → CoefficientRgEdge,
    ‖coefficient m e‖ ≤ (Nat.factorial m : ℝ) * C ^ m *
      (1 + s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ))
  pair_response_decay : ∀ e : Fin 2 → CoefficientRgEdge,
    ‖coefficient 2 e‖ ≤ C *
      (1 + s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ))
  coefficient_is_source_derivative : ∀ (F : Finset CoefficientRgEdge)
      (m : ℕ) (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge)
      (he : ∀ i, e i ∈ F),
    coefficient m e = iteratedFDeriv ℂ m
      (sourceFunctional F).limit 0
      (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ))

end

end TiltedIsing.Impl.RG

end
