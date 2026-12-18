-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUndividedRowBudget
import TiltedIsing.Impl.Reference.PositionKineticBranchSum

/-! # The engineering budget of the single-vertex quartic error -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The pretrim price of one slot selection and its incoming vertex is
bounded by the undivided order-zero budget and the incoming activity.
In particular this applies to the canonical full-retained selection in
the signed single-vertex quartic discrepancy. -/
theorem nativePositionOneVertex_pretrimMass_le_engineering
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ A : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    (hρ : 0 ≤ ρ) (hA : ρ * Real.sqrt (1/2) ≤ A) (U : NativePositionWords labels)
    (k : ∀ p : NativePositionShellTuple I 0 0,
      {u : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (u l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) u}) :
    let T := packet7InitialRadius D/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let K (p : NativePositionShellTuple I 0 0) :=
      nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) (k p)
    let dirs (p : NativePositionShellTuple I 0 0) := fun l => labels.directions _ (p l)
    let B := ∑' p : NativePositionShellTuple I 0 0,
      nativePositionUndividedTupleEngineeringMass labels D g j L κ (ρ * Real.sqrt (1/2)) U p
    let E := nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) (U 0)
    (∑' p, (ordinaryJetMass T κ ρ (R/2) R ((K p).directions (dirs p))
        (nativePositionUndividedTupleRow labels D g j L U p (k p)) +
      ordinaryJetMass T κ ρ (R/2) R (dirs p 0) (U 0 (p 0)))) ≤
      ENNReal.ofReal (4/R^2) * B + 4 * E := by
  classical
  intro T R K dirs B E
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  rw [ENNReal.tsum_add]
  apply add_le_add
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [← nativeJetMass_zeroSources]
    refine (nativeJetMass_pretrim_le_engineering (K p).degree_even _ T κ ρ R hρ hR _).trans ?_
    apply mul_le_mul' le_rfl
    let Slot := {u : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (u l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) u}
    let subset (u : Slot) :=
      nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) u
    let M (u : Slot) :=
      ENNReal.ofReal ((ρ * Real.sqrt (1/2) * Real.sqrt R)^(subset u).degree *
        R^(ordinaryJetOrder ((subset u).directions (dirs p)))) *
      ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂
        (nativePositionUndividedTupleRow labels D g j L U p u).variation
    change M (k p) ≤ ∑ u, M u
    exact Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_univ _)
  · rw [← (nativePositionRootedTupleEquiv (I := I) 0 0).tsum_eq, ENNReal.tsum_prod']
    unfold E nativeJetFamilyMass
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → I 0)
      (fun t ht => (ht (funext fun i => i.elim0)).elim)]
    change ordinaryJetMass T κ ρ (R/2) R (labels.directions 0 l) (U 0 l) ≤ _
    rw [← nativeJetMass_zeroSources]
    refine (nativeJetMass_pretrim_le_engineering (labels.even 0 l) _ T κ ρ R hρ hR _).trans ?_
    let f := labels.degree 0 l
    let d := ordinaryJetOrder (labels.directions 0 l)
    let mass := ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • z i) ∂(U 0 l).variation
    change ENNReal.ofReal (4/R^2) *
      (ENNReal.ofReal ((ρ * Real.sqrt (1/2) * Real.sqrt R)^f * R^d) * mass) ≤
      (4 : ℝ≥0∞) * (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^d/R^2) * mass)
    let x := (ρ * Real.sqrt (1/2) * Real.sqrt R)^f * R^d
    let y := A^f * (Real.sqrt R)^f * R^d/R^2
    have hxy : (4/R^2) * x ≤ 4*y := by
      calc
        _ = 4 * ((ρ * Real.sqrt (1/2))^f * (Real.sqrt R)^f * R^d / R^2) := by
          dsimp only [x]
          rw [mul_pow]
          ring
        _ ≤ _ := by dsimp only [y]; gcongr
    change ENNReal.ofReal (4/R^2) * (ENNReal.ofReal x * mass) ≤
      (4 : ℝ≥0∞) * (ENNReal.ofReal y * mass)
    calc
      _ = ENNReal.ofReal ((4/R^2)*x) * mass := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4/R^2)]
      _ ≤ ENNReal.ofReal (4*y) * mass := mul_le_mul' (ENNReal.ofReal_le_ofReal hxy) le_rfl
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]; norm_num

end TiltedIsing.Impl.Reference.Packet7R1
