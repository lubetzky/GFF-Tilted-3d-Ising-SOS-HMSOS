-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardHorizonWindingMemory
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- A signed ordinary comparison with uniformly bounded shell
amplification gives an activity bound through the volume-scale
horizon. The plane activity and the total defect share the budget. -/
theorem wardHorizon_ordinaryActivity_of_windingComparison
    (β a : ℝ) (hβ : 0 ≤ β) (ha : 0 < a) :
    ∃ C > 0, ∀ (c L κ ρ A B M : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1) (hκ : 0 ≤ κ)
      (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ),
    Real.pi / (4*c) ≤ L/(2 : ℝ)^N →
    ∀ {I : ℕ → Fin 2 → Type*} (labels : ∀ j, NativePositionWordLabels (I j))
      (U V : ∀ j, NativePositionWords (labels j)),
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let T := (c/2)*L
    let plane j := nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
      ((labels j).directions 0) (V j 0)
    let mass j := nativeJetFamilyMassAt ((labels j).degree 0) T κ ρ (R j) (R j)
      ((labels j).directions 0)
    let Δ j := mass j (U j 0 - V j 0)
    (∀ j ≤ N, plane j ≤ ENNReal.ofReal M) →
    Δ 0 ≤ ENNReal.ofReal (B * Real.exp (-a * Real.sqrt L)) →
    (∀ j < N, mass j (U j 0) ≤ ENNReal.ofReal M + ENNReal.ofReal ((A+B)*C) →
      Δ (j+1) ≤ ENNReal.ofReal β * Δ j +
        ENNReal.ofReal (A * Real.exp (-a * Real.sqrt (L / (2 : ℝ)^(j+1))))) →
    ∀ j ≤ N, Δ j ≤ ENNReal.ofReal ((A+B)*C * Real.exp (-(a/2) * Real.sqrt (L / (2 : ℝ)^j))) ∧
      mass j (U j 0) ≤ ENNReal.ofReal M + ENNReal.ofReal ((A+B)*C) := by
  obtain ⟨C, hC, hMemory⟩ := wardHorizon_difference_le_of_amplifiedWindingStep β a
    (Real.pi/4) hβ ha (by positivity [Real.pi_pos])
  refine ⟨C, hC, ?_⟩
  intro c L κ ρ A B M hc hc₁ hκ hA hB N hCut I labels U V R T plane mass Δ hPlane hSeed hStep
  have hCut' : Real.pi/4 ≤ L/(2 : ℝ)^N := by
    refine le_trans ?_ hCut
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity : 0 < 4*c) (by linarith)
  have hL : 0 < L := by
    have h := (show 0 < Real.pi/4 by positivity [Real.pi_pos]).trans_le hCut'
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mp h
  have hAct (j : ℕ) (hj : j ≤ N) (hΔ : Δ j ≤ ENNReal.ofReal ((A+B)*C)) :
      mass j (U j 0) ≤ ENNReal.ofReal M + ENNReal.ofReal ((A+B)*C) := by
    have hRT : 0 < R j*T := by dsimp [R, T]; positivity
    letI : Fact (0 < R j*T) := ⟨hRT⟩
    have hProj : mass j (V j 0) ≤ plane j := nativeJetFamilyMassAt_le_plane
      ((labels j).degree 0) (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩)
        T κ ρ (R j) (R j) hκ ((labels j).directions 0) (V j 0)
    have hTri : mass j (U j 0) ≤ Δ j + mass j (V j 0) := by
      have h := nativeJetFamilyMass_sub_le ((labels j).degree 0) T κ ρ (R j) (R j)
        ((labels j).directions 0) (U j 0) (V j 0) 0
      simpa only [Δ, mass, nativeJetFamilyMassAt, dite_eq_left hRT, Pi.sub_def, Pi.zero_apply,
        sub_zero] using h
    exact (hTri.trans (add_le_add hΔ (hProj.trans (hPlane j hj)))).trans_eq (add_comm _ _)
  have hBound := hMemory L A B N Δ (ENNReal.ofReal ((A+B)*C)) hCut' hA hB le_rfl
    (by simpa only [pow_zero, div_one] using hSeed)
    (fun j hj hΔ => hStep j hj (hAct j hj.le hΔ))
  intro j hj
  refine ⟨hBound j hj, hAct j hj ((hBound j hj).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (Real.sqrt_nonneg _))) (by positivity)).trans_eq (mul_one _)

end TiltedIsing.Impl.RG.Weak51.WardMerger
