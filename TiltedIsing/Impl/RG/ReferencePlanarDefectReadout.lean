-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarDefectCarry
import Mathlib.Tactic

/-! # Extracting a single source-free coefficient from the defect norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The joint defect norm bounds every individual weighted coefficient
on the same quotient chart. The factorials are already included in the
coefficient measures entering this norm. -/
theorem referencePlanar_p115_defectVariation_mul_le_jointNorm
    (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (N : ℕ)
    (σ δ ε : ℝ) [Fact (0 < σ*L)] (γ : ℝ≥0∞)
    (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) :
    let A := referenceUV_fermionFugacity ε h
    let τ := referenceUV_uvNormScale h
    let χ : Fin 0 → Bool := Fin.elim0
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by have := hf.1; omega⟩
    let X := referencePlanar_p115_defectVariation w L hL v M h N σ δ
    (τ * γ^r * ENNReal.ofReal (A^f)) * X r 0 f χ α j ≤
      referencePlanar_p115_sourceFreeDefectNorm w L hL v M h N σ δ ε γ := by
  classical
  intro A τ χ j X
  let m := referencePlanar_p115_inputMass A X
  have hle (r q f : ℕ) : γ^r * (0 : ℝ≥0∞)^q * m r q f ≤ referenceUV_uvJointMass γ 0 m := by
    unfold referenceUV_uvJointMass
    exact (ENNReal.le_tsum (f := fun i => γ^r * (0 : ℝ≥0∞)^q * m r q i) f).trans
      ((ENNReal.le_tsum (f := fun k => ∑' i, γ^r * (0 : ℝ≥0∞)^k * m r k i) q).trans
        (ENNReal.le_tsum (f := fun l => ∑' k, ∑' i, γ^l * (0 : ℝ≥0∞)^k * m l k i) r))
  have hm : ENNReal.ofReal (A^f) * X r 0 f χ α j ≤ m r 0 f := by
    unfold m referencePlanar_p115_inputMass
    rw [dite_eq_left hf]
    apply mul_le_mul' le_rfl
    exact (Finset.single_le_sum (f := fun β => X r 0 f χ β j) (fun _ _ => zero_le)
      (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ β, X r 0 f c β j) (fun _ _ => zero_le)
        (Finset.mem_univ χ))
  calc
    _ = (τ * γ^r) * (ENNReal.ofReal (A^f) * X r 0 f χ α j) := mul_assoc _ _ _
    _ ≤ (τ * γ^r) * m r 0 f := mul_le_mul' le_rfl hm
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      simpa only [pow_zero, mul_one] using hle r 0 f

end TiltedIsing.Impl.RG
