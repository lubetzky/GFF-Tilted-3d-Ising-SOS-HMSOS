-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumFreeMarks
import Mathlib.Tactic

/-! # Actual thin, fat and free activities for the vacuum tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Weak51
open scoped ENNReal

/-- The thin and fat parts of the original coefficient are retained.
A free edge has a single identity-patch coefficient. -/
@[expose] noncomputable def vacuumPlanarSplitCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (c : Bool) (P : TorusFirstTreesPlanarInput) : ℝ :=
  match P with
  | .inl p => ‖firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,c)‖
  | .inr _ => if c then 0 else
      ‖P.bareCoefficient D β ξ * ∏ e ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e‖

/-- Both split coefficients have nonnegative mass. -/
theorem vacuumPlanarSplitCoefficient_nonneg
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (c : Bool) (P : TorusFirstTreesPlanarInput) :
    0 ≤ vacuumPlanarSplitCoefficient Q w c P := by
  cases P <;> cases c <;> simp only [vacuumPlanarSplitCoefficient, Bool.false_eq_true,
    ite_false, ite_true] <;> positivity

/-- The allocation at a free edge changes the original coefficient by a
factor of norm at most one. The interaction bound uses the literal split. -/
theorem vacuumPlanar_allocatedAmplitude_norm_le_sum_split
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (P : TorusFirstTreesPlanarInput) (es : List CoefficientRgEdge) :
    ‖vacuumPlanarAllocatedAmplitude D β ξ w P es‖ ≤ ∑ c : Bool, vacuumPlanarSplitCoefficient Q w c P := by
  classical
  rw [Fintype.sum_bool]
  cases P with
  | inl p =>
    rw [add_comm]
    exact vacuumPlanar_allocatedAmplitude_norm_le_split Q w p es
  | inr e =>
    let P : TorusFirstTreesPlanarInput := .inr e
    let incidence (x : CoefficientRgEdge) : ℂ := if torusFirstStepSourceEdge x ∈ P.edges then 1 else 0
    have hprod (es : List CoefficientRgEdge) : ‖(es.map incidence).prod‖ ≤ 1 := by
      induction es with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : torusFirstStepSourceEdge x ∈ P.edges
        · simpa [incidence, hx] using ih
        · simp [incidence, hx]
    change ‖vacuumPlanarAllocatedAmplitude D β ξ w P es‖ ≤
      0 + ‖P.bareCoefficient D β ξ * ∏ a ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) a‖
    rw [zero_add]
    unfold vacuumPlanarAllocatedAmplitude
    split
    · exact norm_zero.trans_le (norm_nonneg _)
    · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hprod es)

/-- The complete degree-zero activity retains the patch determinant
quotient, the absorbed Gram cost and the small reserve on free inputs. -/
@[expose] noncomputable def vacuumPlanarSplitActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (B : CorrectGramBlackForm → CorrectGramSpace) (u m a : ℝ) (c : Bool)
    (P : TorusFirstTreesPlanarInput) : ℝ≥0∞ :=
  let S := (vacuumPlanarInputPatch L M c P).2.2
  ENNReal.ofReal (((if P.isRight then a else 1) * vacuumPlanarSplitCoefficient Q w c P) /
    ‖(selectedPatchMatrix S w).det‖ * vacuumPlanarPatchGramCost (u := u) (M := m) S w B)

end TiltedIsing.Impl.RG.Packet3

