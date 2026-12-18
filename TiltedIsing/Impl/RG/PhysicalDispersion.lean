-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowDefs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Physical dressed-dispersion formula

The moving Fermi points, adapted cutoff, compensating jets, and dressed dispersion are the
definitions in §5.4.3 [`sec:physical-matching`]. Momentum is represented on the universal
cover `ℝ × ℝ`; `physicalTorusChartDifference` chooses the centered representative of a torus
displacement, so the local summands are periodically extended by zero through the compactly
supported cutoff.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### `eq:physical-dispersion` -/

/-- Convert the real momentum-plane coordinates to the complex coordinate used by the chart
`p(y)` (§5.4.3 [`sec:physical-matching`]). -/
def physicalPlaneToComplex (q : ℝ × ℝ) : ℂ := q.1 + q.2 * Complex.I

/-- Return the centered representative of a displacement on the `2π` momentum torus. This
implements the source's periodic chart extension (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalTorusChartDifference (k p : ℝ × ℝ) : ℝ × ℝ :=
  (k.1 - p.1 - 2 * Real.pi *
      (⌊(k.1 - p.1 + Real.pi) / (2 * Real.pi)⌋ : ℤ),
    k.2 - p.2 - 2 * Real.pi *
      (⌊(k.2 - p.2 + Real.pi) / (2 * Real.pi)⌋ : ℤ))

/-- Source data for the physical dispersion display. The bare symbol, its simple plus zero,
the local inverse chart, and the shell radial cutoff are those of the preceding source sections
(§5.4.3 [`sec:physical-matching`]). -/
structure PhysicalDispersionSetup where
  D : BareDispersion
  p0 : ℂ
  hp0 : IsSimpleDispersionZero D p0
  s0 : {x : ℝ // 0 < x}
  y : PhysicalChartParameter
  yInChart : y ∈ physicalParameterChartDomain D p0 hp0 s0
  chi : ℝ × ℝ → ℝ
  chiGevreyTwo : IsGevreyTwo chi
  chiEven : ∀ q, chi (-q) = chi q
  chiRadial : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r
  chi_one : ∀ q, momentumNorm q ≤ 1 → chi q = 1
  chi_zero : ∀ q, 2 ≤ momentumNorm q → chi q = 0
  mu : ℝ × ℝ → ℂ
  mu_eq : ∀ k, mu k = D.μ (physicalPlaneToComplex k)
  mu_periodic : ∀ (k : ℝ × ℝ) (m n : ℤ),
    mu (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = mu k

/-- The plus Fermi point `p(y)=π(s₀ y₀)` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionPlusPoint (P : PhysicalDispersionSetup) : ℂ :=
  physicalChartPosition
    (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y

/-- The moving differential `ℓ(y)=∇μ(p(y))-y₁` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionLinearCoefficient (P : PhysicalDispersionSetup) :
    ℂ × ℂ :=
  physicalChartLinearCoefficient P.D
    (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y

/-- The two paired points `p⁺=p(y)` and `p⁻=-p(y)` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionPoint (P : PhysicalDispersionSetup) (ω : Fin 2) : ℂ :=
  if ω = 0 then physicalDispersionPlusPoint P else -physicalDispersionPlusPoint P

/-- The plus linearized dispersion `L_{y,+}(q)=ℓ(y)·q` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionLinearPlus (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℂ :=
    (physicalDispersionLinearCoefficient P).1 * (q.1 : ℂ) +
    (physicalDispersionLinearCoefficient P).2 * (q.2 : ℂ)

/-- The minus linearized dispersion `L_{y,-}(q)=-conj(ℓ(y))·q`
(§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionLinearMinus (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℂ :=
  -(star (physicalDispersionLinearCoefficient P).1 * (q.1 : ℂ) +
      star (physicalDispersionLinearCoefficient P).2 * (q.2 : ℂ))

/-- The real coordinate matrix `A_y q=(Re L_{y,+}(q), Im L_{y,+}(q))`
(§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionCoordinateMap (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((physicalDispersionLinearPlus P q).re, (physicalDispersionLinearPlus P q).im)

/-- The adapted cutoff `χ_y(q)=χ(A_yq/s₀)` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionAdaptedCutoff (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℝ :=
  P.chi ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
    (physicalDispersionCoordinateMap P q).2 / P.s0.1)

/-- The plus compensating jet `J_{y,+}(q)=s₀y₀+y₁·q` (eq. (5.21) [`eq:physical-dispersion`]). -/
def physicalDispersionJetPlus (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℂ :=
  (P.s0.1 : ℂ) * P.y.1 + P.y.2.1 * (q.1 : ℂ) + P.y.2.2 * (q.2 : ℂ)

/-- The conjugate minus compensating jet `J_{y,-}(q)=conj(J_{y,+}(-q))`
(eq. (5.21) [`eq:physical-dispersion`]). -/
def physicalDispersionJetMinus (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℂ :=
  star (physicalDispersionJetPlus P (-q.1, -q.2))

/-- The moving cutoff `X_y` on the torus, using the centered local representatives at the two
paired points (eq. (5.21) [`eq:physical-dispersion`]). -/
noncomputable def physicalDispersionCutoff (P : PhysicalDispersionSetup) (k : ℝ × ℝ) : ℝ :=
  physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k
        (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) +
    physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k
        (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1)))

/-- The dressed physical dispersion `D_y=μ-Σ_ω χ_y J_{y,ω}` on the torus
(eq. (5.21) [`eq:physical-dispersion`]). -/
noncomputable def physicalDressedDispersion (P : PhysicalDispersionSetup)
    (k : ℝ × ℝ) : ℂ :=
  P.mu k -
    physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k
          (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) *
      physicalDispersionJetPlus P
        (physicalTorusChartDifference k
          (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) -
    physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k
          (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))) *
      physicalDispersionJetMinus P
        (physicalTorusChartDifference k
          (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1)))

/-- The complete formula convention in `eq:physical-dispersion`
(§5.4.3 [`sec:physical-matching`]). -/
theorem physicalDispersion_sourceFormula
    (P : PhysicalDispersionSetup) (q k : ℝ × ℝ) :
    physicalDispersionPoint P 0 =
        physicalChartPosition
          (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y ∧
      physicalDispersionPoint P 1 = -physicalChartPosition
          (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y ∧
      physicalDispersionLinearCoefficient P =
        bareGradientCoordinates P.D (physicalChartPosition
          (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y) - P.y.2 ∧
      physicalDispersionLinearPlus P q =
        (physicalDispersionLinearCoefficient P).1 * (q.1 : ℂ) +
          (physicalDispersionLinearCoefficient P).2 * (q.2 : ℂ) ∧
      physicalDispersionLinearMinus P q =
        -(star (physicalDispersionLinearCoefficient P).1 * (q.1 : ℂ) +
            star (physicalDispersionLinearCoefficient P).2 * (q.2 : ℂ)) ∧
      physicalDispersionAdaptedCutoff P q = P.chi
        ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
          (physicalDispersionCoordinateMap P q).2 / P.s0.1) ∧
      physicalDispersionJetPlus P q =
        (P.s0.1 : ℂ) * P.y.1 + P.y.2.1 * (q.1 : ℂ) + P.y.2.2 * (q.2 : ℂ) ∧
      physicalDispersionJetMinus P q =
        star (physicalDispersionJetPlus P (-q.1, -q.2)) ∧
      physicalDispersionCutoff P k =
        physicalDispersionAdaptedCutoff P
            (physicalTorusChartDifference k
              (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) +
          physicalDispersionAdaptedCutoff P
            (physicalTorusChartDifference k
              (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))) ∧
      physicalDressedDispersion P k =
        P.mu k -
          physicalDispersionAdaptedCutoff P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) *
            physicalDispersionJetPlus P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) -
          physicalDispersionAdaptedCutoff P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))) *
            physicalDispersionJetMinus P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))) := by
  exact ⟨by simp [physicalDispersionPoint, physicalDispersionPlusPoint],
    by simp [physicalDispersionPoint, physicalDispersionPlusPoint], rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end TiltedIsing.Impl.RG

/-!
## `eq:physical-dispersion`

Verbatim Lean declaration:

```lean
theorem physicalDispersion_sourceFormula
    (P : PhysicalDispersionSetup) (q k : ℝ × ℝ) :
    physicalDispersionPoint P 0 =
        physicalChartPosition
          (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y ∧
      physicalDispersionPoint P 1 = -physicalChartPosition
          (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y ∧
      physicalDispersionLinearCoefficient P =
        bareGradientCoordinates P.D (physicalChartPosition
          (physicalParameterLocalInverseData P.D P.p0 P.hp0).π P.s0 P.y) - P.y.2 ∧
      physicalDispersionLinearPlus P q =
        (physicalDispersionLinearCoefficient P).1 * (q.1 : ℂ) +
          (physicalDispersionLinearCoefficient P).2 * (q.2 : ℂ) ∧
      physicalDispersionLinearMinus P q =
        -(star (physicalDispersionLinearCoefficient P).1 * (q.1 : ℂ) +
            star (physicalDispersionLinearCoefficient P).2 * (q.2 : ℂ)) ∧
      physicalDispersionAdaptedCutoff P q = P.chi
        ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
          (physicalDispersionCoordinateMap P q).2 / P.s0.1) ∧
      physicalDispersionJetPlus P q =
        (P.s0.1 : ℂ) * P.y.1 + P.y.2.1 * (q.1 : ℂ) + P.y.2.2 * (q.2 : ℂ) ∧
      physicalDispersionJetMinus P q =
        star (physicalDispersionJetPlus P (-q.1, -q.2)) ∧
      physicalDispersionCutoff P k =
        physicalDispersionAdaptedCutoff P
            (physicalTorusChartDifference k
              (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) +
          physicalDispersionAdaptedCutoff P
            (physicalTorusChartDifference k
              (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))) ∧
      physicalDressedDispersion P k =
        P.mu k -
          physicalDispersionAdaptedCutoff P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) *
            physicalDispersionJetPlus P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))) -
          physicalDispersionAdaptedCutoff P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))) *
            physicalDispersionJetMinus P
              (physicalTorusChartDifference k
                (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1)))
```

* Chart `y ↦ p(y),ℓ(y)` and paired points: the first two conjuncts give `p⁺=p(y)`,
  `p⁻=-p(y)`; the third conjunct gives `ℓ(y)=∇μ(p(y))-y₁`.
* `ω∈{+,-}`: the two cases `0` and `1` in `physicalDispersionPoint`.
* `q` in the corresponding local chart: `q : ℝ × ℝ`.
* Linearized forms `L_{y,+}` and `L_{y,-}`: the fourth and fifth conjuncts.
* Coordinate map `A_yq`: `physicalDispersionCoordinateMap` in the sixth conjunct.
* Adapted radial cutoff `χ_y(q)=χ(A_yq/s₀)`: the sixth conjunct.
* Compensating jets `J_{y,+}` and `J_{y,-}`: the seventh and eighth conjuncts.
* Moving cutoff `X_y`: the ninth conjunct.
* Dressed dispersion `D_y`: the tenth conjunct.
* Summands use the centered `2π`-periodic chart representative and vanish outside the radial
  support by `PhysicalDispersionSetup.chi_zero`, implementing periodic zero extension.
-/

