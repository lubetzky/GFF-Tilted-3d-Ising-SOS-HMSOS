-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTorusMovingRatio
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.Reference.LabelledTorusDomination
import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import Mathlib.Tactic

/-! # Coordinate normalization of the finite-window Wick entries -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51
open Filter
open scoped Topology

private theorem nativeOrdinaryOccurrenceJet_contract_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (χ ψ : Bool) (u v : ℝ × ℝ) (d e : List (ℝ × ℝ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let M (w : ℤˣ) (p : ℝ × ℝ) :=
      nativeOrdinaryJetMultiplier true d (s⁻¹ • p) *
        P.shellMultiplier c j z w p *
        nativeOrdinaryJetMultiplier false e (s⁻¹ • p)
    (∑ i, nativeOrdinaryOccurrenceJet c L T a (χ,true) d u (phiIdx i false) *
      P.shellCovariance c L j z i *
      nativeOrdinaryOccurrenceJet c L T a (ψ,false) e v (phiIdx i true)) =
      if χ = ψ then -(P.sqrtDisc : ℂ) / (s : ℂ) *
        torusProbeKernel c L (M (if χ then 1 else -1)) (s⁻¹ • (v-u)) else 0 := by
  intro P c s T a M
  have hs : 0 < s := half_pos (packet7InitialRadius_pos D)
  have hc : 2*s = c := by dsimp [s]; ring
  let m (w : ℤˣ) (q : ℝ × ℝ) := (s : ℂ) *
    P.shellMultiplier c j z w (s • q)
  have hC (i : Fin (irDim c L)) :
      P.shellCovariance c L j z i =
        ((L : ℂ)^2 / (s : ℂ)) *
          m ((irEquiv c L).symm i).2 (adaptedMode T ((irEquiv c L).symm i).1.val) := by
    dsimp only [m, T]
    rw [← nativeUVC3_adaptedMode_dilate s L hs hL, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
    simp only [GMT20Parameters.shellCovariance, GMT20Parameters.shellMultiplier,
      modeMomentum, mul_div_assoc, c]
  simp_rw [hC]
  have H := nativeOrdinaryOccurrenceJet_contract_of_multiplier P s L hs hL m χ ψ u v d e
  dsimp only at H
  rw [hc] at H
  rw [H]
  by_cases h : χ = ψ
  · simp only [h, ite_true]
    have hM (w : ℤˣ) (p : ℝ × ℝ) :
        nativeOrdinaryJetMultiplier true d p * m w p * nativeOrdinaryJetMultiplier false e p =
          (s : ℂ) * M w (s • p) := by
      simp only [M, m, inv_smul_smul₀ hs.ne']
      ring
    simp_rw [hM]
    rw [torusProbeKernel_dilate s L hs hL, hc]
    ring
  · simp only [h, ite_false]

/-- The finite-window Wick entry at the prescribed ratio, expressed in
normalized spatial coordinates with the derivative and chirality factors. -/
theorem nativeOrdinaryOccurrenceJet_contract_units_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (χ ψ : Bool) (u v : ℝ × ℝ) (d e : List (Fin 2)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    (∑ i, nativeOrdinaryOccurrenceJet c L T a (χ,true) (d.map E) u (phiIdx i false) *
      P.shellCovariance c L j z i *
      nativeOrdinaryOccurrenceJet c L T a (ψ,false) (e.map E) v (phiIdx i true)) =
      if χ = ψ then
        (-(P.sqrtDisc : ℂ) / (s : ℂ)) *
          (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length) *
          absorbedTorusShellCoordinate P c L j z (if χ then 1 else -1)
            (d.count 0+e.count 0) (d.count 1+e.count 1) (s⁻¹ • (v-u))
      else 0 := by
  intro P c s T a E
  rw [nativeOrdinaryOccurrenceJet_contract_atRatio D z hL j χ ψ u v (d.map E) (e.map E)]
  by_cases h : χ = ψ
  · simp only [h, ite_true]
    have hM (w : ℤˣ) (p : ℝ × ℝ) :
        nativeOrdinaryJetMultiplier true (d.map E) (s⁻¹ • p) *
          P.shellMultiplier c j z w p *
          nativeOrdinaryJetMultiplier false (e.map E) (s⁻¹ • p) =
        (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length) *
          (infraredMomentumPower (d.count 0+e.count 0) (d.count 1+e.count 1) p *
            P.shellMultiplier c j z w p) := by
      simp only [E, nativeOrdinaryJetMultiplier_smul, nativeOrdinaryJetMultiplier_units,
        Complex.ofReal_inv, List.length_map, ite_true, Bool.false_eq_true, ite_false, one_pow, one_mul,
        infraredMomentumPower, pow_add]
      ring
    let w : ℤˣ := if ψ then 1 else -1
    change (-(P.sqrtDisc : ℂ) / (s : ℂ)) * torusProbeKernel c L
      (fun p => nativeOrdinaryJetMultiplier true (d.map E) (s⁻¹ • p) *
        P.shellMultiplier c j z w p *
        nativeOrdinaryJetMultiplier false (e.map E) (s⁻¹ • p)) (s⁻¹ • (v-u)) = _
    simp_rw [hM]
    change _ = (-(P.sqrtDisc : ℂ) / (s : ℂ)) *
      (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length) *
      absorbedTorusShellCoordinate P c L j z w
        (d.count 0+e.count 0) (d.count 1+e.count 1) (s⁻¹ • (v-u))
    simp only [torusProbeKernel, absorbedTorusShellCoordinate, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · simp only [h, ite_false]

/-- The finite-window differentiated Wick matrix converges to the plane
placement matrix when the incoming ratio converges inside the guarded disc. -/
theorem selectedTorusWickMatrix_tendsto_of_moving_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (j : ℕ) (z : ℝ → ℂ) (z₀ : ℂ)
    (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : ‖z₀‖ < 1 / 4)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) (hd : ∀ k, (d k).length ≤ 2)
    (he : ∀ k, (e k).length ≤ 2) :
    let D := packet7C3SelectedChart P i
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let σ := c/2
    let a : ℂ := (Real.sqrt (σ^3 * Q.sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    Tendsto (fun L : ℝ => (Matrix.of fun k l => ∑ n,
      nativeOrdinaryOccurrenceJet c L (σ*L) a (χ k,true) ((d k).map E) (u k) (phiIdx n false) *
        Q.shellCovariance c L j (z L) n *
        nativeOrdinaryOccurrenceJet c L (σ*L) a (ψ l,false) ((e l).map E) (v l) (phiIdx n true) :
        Matrix (Fin q) (Fin q) ℂ)) atTop
      (𝓝 (nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ u v d e)) := by
  intro D Q c σ a E
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => ?_
  let K : ℂ := (-(Q.sqrtDisc : ℂ) / (σ : ℂ)) *
    (((σ : ℂ)⁻¹)^((d k).length+(e l).length) * (-1 : ℂ)^(d k).length)
  by_cases h : χ k = ψ l
  · have horder : (d k).count 0 + (e l).count 0 + ((d k).count 1 + (e l).count 1) ≤ 4 := by
      have hk := count_coordinates_eq (d k)
      have hl := count_coordinates_eq (e l)
      have hdk := hd k
      have hel := he l
      omega
    have H := selectedOrdinary_torusCoordinate_tendsto_of_moving_ratio P i j z z₀ hz hz₀
      (if χ k then 1 else -1) _ _ horder (σ⁻¹ • (v l-u k))
    simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_left h]
    refine (H.const_mul K).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (by simpa only [ite_eq_left h] using
      (nativeOrdinaryOccurrenceJet_contract_units_atRatio D (z L) hL j (χ k) (ψ l)
        (u k) (v l) (d k) (e l)).symm)
  · simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_right h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (by simpa only [ite_eq_right h] using
      (nativeOrdinaryOccurrenceJet_contract_units_atRatio D (z L) hL j (χ k) (ψ l)
        (u k) (v l) (d k) (e l)).symm)

end TiltedIsing.Impl.Reference.Packet7R1
