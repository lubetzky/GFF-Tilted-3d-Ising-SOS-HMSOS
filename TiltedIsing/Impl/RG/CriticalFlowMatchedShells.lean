-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCurvatureShells
public import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import Mathlib.Tactic

/-! # Common physical shell controls on the matched reference ratios -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The literal native-shell estimate applies to the matched real
normalization at every depth. The spatial weight is uniform on the
supplied members (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_matchedShells_of_supportBound (support : ℝ) (hsupport : 0 < support) :
    ∃ S e κ c₁ cΓ : ℝ, 0 < S ∧ 0 < e ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          let D' := criticalHalfCutoff D
          ∀ (z : ℕ → ℝ), z 0 = 0 → (∀ k, |z k| ≤ e) →
          ∀ j, SourceRGShellBounds D j κ c₁ cΓ
            (criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
              z (criticalCumulativeNormalization z) false j) := by
  obtain ⟨e,S,κ,c₁,cΓ,_,_,_,he,hS,hκ,h₁,hΓ,_,_,_,hBounds⟩ :=
    physicalPacketFour_curvatureShells_on_member support hsupport
  refine ⟨S,e,κ,c₁,cΓ,hS,he,hκ,h₁,hΓ,?_⟩
  intro W s b P hs i y D D' z hz₀ hz j
  have hZ (k : ℕ) : ‖(z k : ℂ)‖ ≤ e := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hz k
  rw [← criticalComplexShells_ofReal D z hz₀ false j]
  exact ((hBounds W s b P hs i y).2 (fun k => (z k : ℂ)) hZ j).1

end TiltedIsing.Impl.RG.Packet3
