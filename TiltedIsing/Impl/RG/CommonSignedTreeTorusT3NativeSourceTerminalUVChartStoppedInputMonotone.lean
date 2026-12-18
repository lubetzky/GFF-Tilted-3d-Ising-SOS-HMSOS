-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- Restrict the winding disc and absorb a larger forcing price or a slower
rate while retaining the same signed UV charts. -/
theorem physicalT3_uvSmoothAlternatingWindingAt_mono
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (E : Finset CoefficientRgEdge) {κ ρ s c C B c' C' B' : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hC : 0 < C) (hB : 0 ≤ B) (hC' : C ≤ C') (hB' : B ≤ B') (hc' : c' ≤ c)
    (hWind : physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O cut r o E
      κ ρ s c C B hκ hρ hs) :
    physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O cut r o E
      κ ρ s c' C' B' hκ hρ hs := by
  let R (C : ℝ) := 1 / (2 * ((E.card : ℝ) + 1) * C)
  let F := Real.exp (κ * Real.sqrt (s * planarTupleDiameter
    (fun e : E => torusFirstStepModeCoordinates e.val.1)))
  have hDen : 0 < 2 * ((E.card : ℝ) + 1) := by positivity
  have hRad : R C' ≤ R C :=
    one_div_le_one_div_of_le (mul_pos hDen hC) (mul_le_mul_of_nonneg_left hC' hDen.le)
  have hRad' : 0 ≤ R C' :=
    (div_pos one_pos (mul_pos hDen (hC.trans_le hC'))).le
  have hPrice : B * F ≤ B' * F := mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _)
  have hRate : Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (s / 2))) ≤
      Real.exp (-c' * Real.sqrt ((T.scale : ℝ) * (s / 2))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc') (Real.sqrt_nonneg _))
  have hBudget {I : (m : ℕ) → (Fin (m + 1) → E) → Type}
      (row : PhysicalT3RootedSourceIndex E I → SourcedJetChart (torusFirstStepModePeriodLattice T))
      (h : PhysicalT3RootedSourceBudget (R C) (B * F) row) :
      PhysicalT3RootedSourceBudget (R C') (B' * F) row := by
    intro U
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hRad' hRad (i.1 + 1)) (norm_nonneg _)).trans ((h U).trans hPrice)
  obtain ⟨hTor, hPlane, hCompare⟩ := hWind
  refine ⟨hBudget _ hTor, hBudget _ hPlane, fun X hX => (hCompare X (hX.trans hRad)).trans ?_⟩
  exact mul_le_mul hPrice hRate (Real.exp_nonneg _) (mul_nonneg (hB.trans hB') (Real.exp_nonneg _))

end TiltedIsing.Impl.RG.Packet3
