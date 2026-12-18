-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimCarry
import Mathlib.Tactic

/-! # Coordinate expansion of the Taylor replacements

Each summand is a single generator with unchanged color and chirality.
The scalar carries the sampling row and the precise displacement power
of the Taylor remainder.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster TwoBlock

/-- The three sampled replacement rules used after Taylor subtraction. -/
inductive TaylorReplacement
  | first
  | second
  | derivative (axis : Bool)

namespace TaylorReplacement

/-- Number of new powers of the displacement in a replacement. -/
def moment : TaylorReplacement → ℕ
  | .second => 2
  | _ => 1

/-- Derivative order of each coordinate contribution. The third
contribution of either first difference has coefficient zero. -/
def order : TaylorReplacement → Fin 3 → TaylorJetOrder
  | .first, i => if i = 1 then (0, 1) else (1, 0)
  | .second, i => if i = 0 then (2, 0) else if i = 1 then (1, 1) else (0, 2)
  | .derivative true, i => if i = 1 then (0, 2) else (1, 1)
  | .derivative false, i => if i = 1 then (1, 1) else (2, 0)

/-- Directional coefficients of the chosen Taylor rule. -/
noncomputable def direction (R : TaylorReplacement) (plus : Bool)
    (d : ℝ × ℝ) (i : Fin 3) : ℂ :=
  match R with
  | .second => -(if i = 0 then (d.1 : ℂ)^2
      else if i = 1 then 2 * (d.1 : ℂ) * (d.2 : ℂ) else (d.2 : ℂ)^2)
  | .first | .derivative _ =>
    (if plus then Complex.I else -Complex.I) *
      (if i = 0 then (d.1 : ℂ) else if i = 1 then (d.2 : ℂ) else 0)

/-- The scalar sampling row, including the Taylor integral. -/
noncomputable def row (R : TaylorReplacement) (c0 L : ℝ) (N k : ℕ)
    (plus : Bool) (x d : ℝ × ℝ) (j : Fin N × Fin N) : ℂ :=
  fourierProbeRow c0 L N plus
    ((match R with
      | .second => secondTaylorProbeMultiplier L plus
      | _ => firstTaylorProbeMultiplier L plus) (taylorTrimCutoff c0 k) x d) j

/-- The sampled part of a replacement from the signed word rule. -/
noncomputable def field (R : TaylorReplacement) (c0 L : ℝ) (k : ℕ)
    {N : ℕ} (a b : TaylorTrimLeg N) : Algebra (taylorJetDim N) :=
  match R with
  | .first => taylorTrimFirstDifference c0 L k a b
  | .second => taylorTrimSecondDifference c0 L k a b
  | .derivative axis => taylorTrimDerivativeDifference c0 L k a b axis

/-- The new generator at a sample point with its prescribed derivative
order and the original color and chirality. -/
def leg (R : TaylorReplacement) {N : ℕ} (b : TaylorTrimLeg N)
    (j : Fin N × Fin N) (i : Fin 3) : TaylorTrimLeg N :=
  ⟨b.plus, ((j, b.site.1.2), R.order i)⟩

/-- The first difference has order one, and the affine remainder or
first difference of an incoming derivative has order two. -/
theorem degree_order (R : TaylorReplacement) (i : Fin 3) :
    taylorJetDegree (R.order i) = match R with
      | .first => 1
      | _ => 2 := by
  cases R with
  | first => fin_cases i <;> rfl
  | second => fin_cases i <;> rfl
  | derivative axis => cases axis <;> fin_cases i <;> rfl

/-- The directional expansion spends at most twice the Euclidean
coordinate moment in the maximum norm used for the square torus. -/
theorem norm_direction_le (R : TaylorReplacement) (plus : Bool) (d : ℝ × ℝ) (i : Fin 3) :
    ‖R.direction plus d i‖ ≤ 2 * ‖d‖ ^ R.moment := by
  have h₁ : |d.1| ≤ ‖d‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have h₂ : |d.2| ≤ ‖d‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have h₁sq : |d.1|^2 ≤ ‖d‖^2 := pow_le_pow_left₀ (abs_nonneg _) h₁ _
  have h₂sq : |d.2|^2 ≤ ‖d‖^2 := pow_le_pow_left₀ (abs_nonneg _) h₂ _
  have h₁₂ : |d.1| * |d.2| ≤ ‖d‖^2 := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)
  rw [← abs_pow, abs_sq] at h₁sq h₂sq
  cases R <;> cases plus <;> fin_cases i <;>
    simp [direction, moment, norm_mul, norm_pow, Real.norm_eq_abs] <;>
    linarith [norm_nonneg d, sq_nonneg ‖d‖]

/-- Expand a signed sampled field as a sum of coordinate generators.
This preserves the ordering of the surrounding word when multiplied in. -/
theorem field_eq_sum (R : TaylorReplacement) (c0 L : ℝ) (k : ℕ)
    {N : ℕ} (a b : TaylorTrimLeg N) :
    let x := samplePoint L N a.point
    let d := nearestTaylorDisplacement L (a.displacement L b)
    R.field c0 L k a b = ∑ j, ∑ i : Fin 3,
      (a.liftSign L b * R.row c0 L N k b.plus x d j * R.direction b.plus d i) •
        (R.leg b j i).field := by
  dsimp only
  let d := nearestTaylorDisplacement L (a.displacement L b)
  let x := samplePoint L N a.point
  let f := a.liftSign L b
  change _ = ∑ j, ∑ i : Fin 3,
    (f * R.row c0 L N k b.plus x d j * R.direction b.plus d i) • (R.leg b j i).field
  cases R with
  | first =>
    simp only [field, taylorTrimFirstDifference, firstTaylorJetField, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.sum_univ_three, row, leg, TaylorTrimLeg.field, order, direction, directionalJetOne,
      smul_add, smul_smul, d, x, f, mul_assoc]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_assoc]
    rfl
  | second =>
    simp only [field, taylorTrimSecondDifference, secondTaylorJetField, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.sum_univ_three, row, leg, TaylorTrimLeg.field, order, direction, directionalJetTwo,
      smul_add, smul_smul, d, x, f, mul_assoc]
  | derivative axis =>
    simp only [field, taylorTrimDerivativeDifference, firstTaylorDerivativeJetField,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases axis <;>
      simp [Fin.sum_univ_three, row, leg, TaylorTrimLeg.field, order, direction, coordinateDirectionalJet,
        smul_add, smul_smul, d, x, f, mul_assoc] <;>
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_assoc] <;> rfl

end TaylorReplacement

end TiltedIsing.Impl.Reference.GMT20Parameters
