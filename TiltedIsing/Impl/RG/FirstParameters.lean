-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Ordered choices in the first integration

Numerical infrastructure for Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. The exceptional constant
may be an arbitrary function of `u,d`: its size is paid only after those
parameters have been fixed.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- Explicit exponent from the occurrence calculation (Step 3 of the proof of Proposition 5.12 [`st:first-node`]).
`C` depends only on the fixed external-degree weight and cutoff profile;
`A` is the exceptional-occurrence cost `C_{u,d,c}`. -/
noncomputable def firstNodeExponent (P η ε u C d A : ℝ) : ℝ :=
  -(P-η)/2+ε+(u^2/2+C*Real.sqrt d)+η*Real.log A

/-- Choose `u`, then `d`, then the exceptional fraction, then the allowed
coefficient error. No bound on how the exceptional cost depends on `u,d`
is imposed. This is a numerical helper, not the rooted-activity node. -/
theorem firstNode_parameters_of_exceptionalCost (P C : ℝ) (hP : 0 < P)
    (hC : 0 ≤ C) (A : ℝ → ℝ → ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ η ε : ℝ, 0 ≤ η → η ≤ η₀ → ε ≤ ε₀ →
          firstNodeExponent P η ε u C d (A u d) ≤ -P/4 := by
  let u := Real.sqrt (P/16)
  let r := P/(32*(C+1))
  let d := min (1/4) (r^2)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := by dsimp [r]; positivity
  have hd : 0 < d := lt_min (by norm_num) (sq_pos_of_pos hr)
  have hd₁ : d ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hsd : Real.sqrt d ≤ r := (Real.sqrt_le_iff).mpr ⟨hr.le,min_le_right _ _⟩
  have hCd : C*Real.sqrt d ≤ P/32 := by
    calc
      C*Real.sqrt d ≤ C*r := mul_le_mul_of_nonneg_left hsd hC
      _ ≤ (C+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = P/32 := by dsimp [r]; field_simp
  let B := 1+|Real.log (A u d)|
  have hB : 0 < B := by dsimp [B]; positivity
  let η₀ := P/(16*B)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  refine ⟨u,hu,d,hd,hd₁,η₀,hη₀,P/16,by positivity,?_⟩
  intro η ε hη hη₁ hε
  have hlog : 1/2+Real.log (A u d) ≤ B := by
    dsimp [B]
    linarith [le_abs_self (Real.log (A u d))]
  have hηB : η*(1/2+Real.log (A u d)) ≤ P/16 := by
    calc
      _ ≤ η*B := mul_le_mul_of_nonneg_left hlog hη
      _ ≤ η₀*B := mul_le_mul_of_nonneg_right hη₁ hB.le
      _ = P/16 := by dsimp [η₀]; field_simp
  have hu₂ : u^2 = P/16 := Real.sq_sqrt (by positivity)
  unfold firstNodeExponent
  nlinarith

end TiltedIsing.Impl.RG
