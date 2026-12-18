-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSlottedWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVReceivingWordComparison
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput
import Mathlib.Tactic

/-! # Signed subtraction of two words in the same degree chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- With a common ordered label embedding, the chart norm of the difference
is the weighted mass of the signed coefficient difference. -/
theorem sourcedJetChartOfDegree_slottedWord_sub_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4)
    (F G : (Fin (n+2) → Fin 2) → (Fin (n+2) → Q[Γ]) → ℂ) :
    let L (w : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (w i), JetMultiIndex.zero)
    let R H a x := ((n+2).factorial : ℂ) * Function.extend L (fun w => H w x) (fun _ => 0) a
    let chart H := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n (R H)
    ‖chart F - chart G‖ = (∑ w, ∑ x, (ρ * Real.sqrt s)^(n+2) / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) * ‖F w x - G w x‖)) := by
  classical
  intro L R chart
  have hL : Function.Injective L := by
    intro w v h
    funext i
    exact (label i).injective (congrArg Prod.fst (congrFun h i))
  have hR (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[Γ]) :
      R F a x - R G a x = R (F - G) a x := by
    by_cases h : ∃ w, L w = a
    · obtain ⟨w, rfl⟩ := h
      simp only [R, hL.extend_apply, Pi.sub_apply, mul_sub]
    · simp only [R, Function.extend_apply' _ _ _ h, mul_zero, sub_zero]
  have hDecode (u v : SourcedJetChart Γ) :
      sourcedJetChartDecode Γ e 2 κ ρ s (u - v) =
        sourcedJetChartDecode Γ e 2 κ ρ s u - sourcedJetChartDecode Γ e 2 κ ρ s v := by
    funext k a x
    simp only [sourcedJetChartDecode, lp.coeFn_sub, Pi.sub_apply, sub_div]
  have hChart : chart F - chart G = chart (F - G) := by
    apply sourcedJetChartDecode_injective Γ e 2 κ ρ s hρ hs
    rw [hDecode]
    simp only [chart, sourcedJetChartOfDegree_decode]
    funext k a x
    change sourcedJetRowsOfDegree Γ n (R F) k a x -
      sourcedJetRowsOfDegree Γ n (R G) k a x = sourcedJetRowsOfDegree Γ n (R (F-G)) k a x
    by_cases hk : n = k
    · subst k
      simpa [sourcedJetRowsOfDegree] using hR a x
    · simp [sourcedJetRowsOfDegree, hk]
  rw [hChart]
  exact (sourcedJetChartOfDegree_slottedWord_readout_and_norm Γ e κ ρ s hρ hs
    (Nat.lt_succ_self n) (d := 0) (fun _ _ => 0) label (F-G)).2

/-- Encode both receiving words with the same exterior labels and source
sites. The change of receiving coordinates is a translation on the
finite quotient, so it preserves the complete weighted comparison. -/
theorem physicalT3_uvReceivingWord_sub_encodedChart_norm_le_of_slotBounds
    {T : RGTorusShape} {n m : ℕ}
    (e : Fin m → Q[torusFirstStepModePeriodLattice T])
    (z : Fin (n+2) → Q[torusFirstStepModePeriodLattice T]) (b : ℂ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4) :
    let Γ := torusFirstStepModePeriodLattice T
    let W := firstStepTorusWeightedNorm Γ (κ * Real.sqrt s)
    ∀ (u v : Fin (n+2) → Fin 2 → Q[Γ] → ℂ) (cap : Fin (n+2) → ℝ) (gain : ℝ),
    (∀ j w, W (u j w) ≤ cap j) → (∀ j w, W (v j w) ≤ cap j) →
    (∀ j w, W (fun x => u j w x - v j w x) ≤ gain * cap j) →
    let L (w : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (w i), JetMultiIndex.zero)
    let F q (w : Fin (n+2) → Fin 2) (x : Fin (n+2) → Q[Γ]) :=
      b * ∏ j, q j (w j) (x j - z j)
    let R H a x := ((n+2).factorial : ℂ) * Function.extend L (fun w => H w x) (fun _ => 0) a
    let chart q := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n (R (F q))
    ‖chart u - chart v‖ ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) * ‖b‖ *
        ((ρ * Real.sqrt s)^(n+2) / s^2 * (((n+2 : ℕ) : ℝ) * (gain * ∏ j, 2 * cap j))) := by
  classical
  intro Γ W u v cap gain hu hv hd L F R chart
  have hnorm := sourcedJetChartOfDegree_slottedWord_sub_norm Γ e κ ρ s hρ hs label (F u) (F v)
  change ‖chart u - chart v‖ = _ at hnorm
  rw [hnorm]
  refine le_trans (le_of_eq ?_) (physicalT3_uvReceivingWord_sub_chartMass_le_of_slotBounds
    e z b hκ hρ.le hs u v cap gain hu hv hd)
  apply Finset.sum_congr rfl
  intro w _
  let term (x : Fin (n+2) → Q[Γ]) :=
    (ρ * Real.sqrt s)^(n+2) / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) *
        ‖F u w x - F v w x‖)
  change (∑ x, term x) = _
  rw [show (∑ x, term x) = ∑ x, term (x + z) from (Equiv.sum_comp (Equiv.addRight z) term).symm]
  simp only [term, F, Pi.add_apply, add_sub_cancel_right, mul_sub]
  rfl

end TiltedIsing.Impl.RG.Packet3
