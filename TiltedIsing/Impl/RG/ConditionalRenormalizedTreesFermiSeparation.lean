-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSmallRadius
import Mathlib.Tactic

/-! # Separation of the actual liquid Fermi neighborhoods

§5.4.1 [`sec:infrared-scales`]. The first-step radius has both the
angular and the boundary margin at the same witness.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The two actual liquid roots in the flavor order of the initial split. -/
@[expose] noncomputable def initialEndpoint_fermiPoints (w : LiquidHoneycombWeights) :
    Fin 2 → ℝ × ℝ := ![liquidRootPlus w, liquidRootMinus w]

private theorem abs_fst_le_momentum (q : ℝ × ℝ) : |q.1| ≤ momentumNorm q := by
  simpa only [Real.norm_eq_abs] using (norm_fst_le q).trans (momentumProductNorm_le q)

/-- The first coordinate alone gives a positive reciprocal-lattice
separation; the second coordinate is retained in the Euclidean norm. -/
theorem initialEndpoint_fermiDistance_lower (w : LiquidHoneycombWeights)
    (ω ω' : Fin 2) (hne : ω ≠ ω') :
    2 * min (liquidRootAngle₁ w) (Real.pi - liquidRootAngle₁ w) ≤
      momentumTorusDistance (initialEndpoint_fermiPoints w ω) (initialEndpoint_fermiPoints w ω') := by
  let θ := liquidRootAngle₁ w
  have hθ := (liquidRootAngles_mem_Ioo w).1.1
  have hπ := Real.pi_pos
  unfold momentumTorusDistance
  apply le_csInf
  · exact ⟨_, ⟨0,0,rfl⟩⟩
  · rintro t ⟨m,n,rfl⟩
    apply le_trans _ (abs_fst_le_momentum _)
    have hmin₀ := min_le_left θ (Real.pi-θ)
    have hmin₁ := min_le_right θ (Real.pi-θ)
    fin_cases ω <;> fin_cases ω' <;> try contradiction
    · change 2 * min θ (Real.pi-θ) ≤ |θ - -θ - 2*Real.pi*(m : ℝ)|
      rcases le_or_gt m 0 with hm | hm
      · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        have hmul := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2*Real.pi by positivity) hm'
        nlinarith [le_abs_self (θ - -θ - 2*Real.pi*(m : ℝ))]
      · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hmul := mul_le_mul_of_nonneg_left hm' (show (0 : ℝ) ≤ 2*Real.pi by positivity)
        nlinarith [neg_le_abs (θ - -θ - 2*Real.pi*(m : ℝ))]
    · change 2 * min θ (Real.pi-θ) ≤ |-θ - θ - 2*Real.pi*(m : ℝ)|
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hmul := mul_nonneg (show (0 : ℝ) ≤ 2*Real.pi by positivity) hm'
        nlinarith [neg_le_abs (-θ - θ - 2*Real.pi*(m : ℝ))]
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        have hmul := mul_le_mul_of_nonneg_left hm' (show (0 : ℝ) ≤ 2*Real.pi by positivity)
        nlinarith [le_abs_self (-θ - θ - 2*Real.pi*(m : ℝ))]

/-- The original first-step cutoff radius gives separated physical
neighborhoods. No second radius or later temperature-dependent choice is used. -/
theorem initialEndpoint_fermiPoints_separated
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w/4)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi) :
    ∀ ω ω' : Fin 2, ω ≠ ω' →
      2*d < momentumTorusDistance (initialEndpoint_fermiPoints w ω) (initialEndpoint_fermiPoints w ω') := by
  intro ω ω' hne
  have hn : liquidRootAngle₁ w ≤ ‖liquidRootPlus w‖ := by
    have h := norm_fst_le (liquidRootPlus w)
    have hθ := (liquidRootAngles_mem_Ioo w).1.1
    simpa only [liquidRootPlus, Real.norm_eq_abs, abs_of_pos hθ] using h
  have hb := le_max_left ‖liquidRootPlus w‖ ‖liquidRootMinus w‖
  apply lt_of_lt_of_le _ (initialEndpoint_fermiDistance_lower w ω ω' hne)
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 2)
  rw [lt_min_iff]
  constructor <;> linarith

end TiltedIsing.Impl.RG
