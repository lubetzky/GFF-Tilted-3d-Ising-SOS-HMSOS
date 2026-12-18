-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8VacuumDisc

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51

/-- A lower bound on the packing constant makes the full UV packing disc
a subset of the selected vacuum disc. The constant is fixed before the
temperature, the support, or the frame. -/
theorem s8Stopped_uvVacuumDisc_of_preflight_at_packingRadius
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {lo : ℝ} {hlo : 0 < lo}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo) :
    ∃ K > 0, ∀ᶠ β : ℝ in atTop,
    ∀ _ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N ≤ p.T.scale →
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∀ (r C : ℝ), r ≠ 0 → K ≤ C →
      let vac (X : CoefficientRgFiniteSource E) := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val
        p.hT p.G p.frame (S.P.O p.i p.y) (S.P.cut p.i) r p.G.sites X 0
      ∃ Bvac ≥ 0, ∀ X, ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * C) →
        Summable (fun k => ‖vac X k‖) ∧ (∑' k, ‖vac X k‖) ≤ Bvac := by
  obtain ⟨R, hR, hVac⟩ := s8Stopped_uvVacuumDisc_of_preflight hCap
  let K := 1 / (2 * R)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, hVac.mono ?_⟩
  intro β hβ hb
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, ?_⟩
  intro Nseed p hSize E hE r C hr hC vac
  obtain ⟨B, hB, hOrders⟩ := hN p hSize E hE r hr
  refine ⟨B, hB, fun X hX => hOrders X (hX.trans ?_)⟩
  have hCard : 0 < (E.card : ℝ) + 1 := by positivity
  have hCpos : 0 < C := hK.trans_le hC
  have hCR : 1 ≤ C * (2 * R) :=
    (div_le_iff₀ (mul_pos (by norm_num) hR)).mp hC
  apply (div_le_div_iff₀ (by positivity) hCard).mpr
  calc
    _ = (E.card : ℝ) + 1 := one_mul _
    _ ≤ (C * (2 * R)) * ((E.card : ℝ) + 1) := le_mul_of_one_le_left hCard.le hCR
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

end
