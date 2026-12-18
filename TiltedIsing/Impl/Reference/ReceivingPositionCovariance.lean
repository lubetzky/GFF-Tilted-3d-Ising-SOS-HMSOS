-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.ContinuumShellDeterminant
import Mathlib.Tactic

/-! # The finite native receiving covariance in position units -/

public section

open Finset
open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The integrated position field on the finite infrared carrier, in
adapted coordinates. A plus field carries the positive phase of
`GMT20Parameters.modePhase`. -/
@[expose] noncomputable def receivingIntegratedPositionField (c L : ℝ) (plus : Bool)
    (w : ℤˣ) (x : ℝ × ℝ) : Alg (irDim c L) :=
  ((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ (irModes c L).attach,
    Complex.exp (Complex.I * ((momentumPairing (adaptedMode L n.val)
      (if plus then x else -x) : ℝ) : ℂ)) • xi plus (irEquiv c L (n, w))

/-- Applying the actual finite receiving Wick map to the ordered pair
gives the position propagator. The two field factors and the covariance
leave one inverse torus area. Different chiralities give zero. -/
theorem scalarPart_nativeReceiving_positionPair (D : AdaptedInfraredCutoffData)
    (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ) (u v : ℤˣ) (x y : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    scalarPart (partialWick (nativeReceivingCovariance D g L j)
      (receivingIntegratedPositionField c L false u x * receivingIntegratedPositionField c L true v y)) =
    if u = v then P.positionPropagator c L j (nativeStepRatio D g j) u (y - x) else 0 := by
  classical
  intro c P
  let A := ((L : ℂ) ^ 2)
  let S := (irModes c L).attach
  let E := irEquiv c L
  let cov := nativeReceivingCovariance D g L j
  let phase (n : ℤ × ℤ) (x : ℝ × ℝ) := Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))
  let F := scalarPart.comp (partialWick cov)
  have hpair (n k : {n // n ∈ irModes c L}) :
      F (xi false (E (n, u)) * xi true (E (k, v))) = if n = k ∧ u = v then cov (E (n, u)) else 0 := by
    simp only [F, LinearMap.comp_apply, partialWick_xi_pair, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    split <;> simp [scalarPart_one]
  have hF : F (receivingIntegratedPositionField c L false u x * receivingIntegratedPositionField c L true v y) =
      (A⁻¹ * A⁻¹) * ∑ n ∈ S, ∑ k ∈ S,
        (phase n.val (-x) * phase k.val y) * (if n = k ∧ u = v then cov (E (n, u)) else 0) := by
    simp only [receivingIntegratedPositionField, Bool.false_eq_true, ite_false, ite_true]
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
      smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
    exact congrArg (fun z => (phase n.val (-x) * phase k.val y) * z) (hpair n k)
  change F _ = _
  rw [hF]
  by_cases h : u = v
  · simp only [h, and_true]
    have hinner (n : {n // n ∈ irModes c L}) :
        (∑ k ∈ S, (phase n.val (-x) * phase k.val y) *
          (if n = k then cov (E (n, v)) else 0)) =
          (phase n.val (-x) * phase n.val y) * cov (E (n, v)) := by
      rw [sum_eq_single n]
      · simp
      · intro k _ hk
        simp [hk.symm]
      · exact fun hn => (hn (mem_attach _ _)).elim
    simp_rw [hinner]
    have hphase (n) : phase n (-x) * phase n y = phase n (y - x) := by
      dsimp only [phase]
      rw [← Complex.exp_add]
      congr 1
      simp [momentumPairing]
      ring
    have hcov (n : {n // n ∈ irModes c L}) : cov (E (n, v)) =
        A * P.shellMultiplier c j (nativeStepRatio D g j) v (adaptedMode L n.val) := by
      simp only [cov, E, nativeReceivingCovariance, GMT20Parameters.shellCovariance,
        Equiv.symm_apply_apply, GMT20Parameters.shellMultiplier, A, mul_div_assoc, modeMomentum, P, c]
    have hA : A ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
    simp_rw [hphase, hcov]
    have hterm (n : {n // n ∈ irModes c L}) :
        phase n.val (y - x) * (A * P.shellMultiplier c j (nativeStepRatio D g j) v (adaptedMode L n.val)) =
          A * (P.shellMultiplier c j (nativeStepRatio D g j) v (adaptedMode L n.val) * phase n.val (y - x)) := by
      ring
    simp_rw [hterm]
    rw [← mul_sum, ← mul_assoc, mul_assoc A⁻¹, inv_mul_cancel₀ hA, mul_one]
    unfold positionPropagator
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    exact sum_attach (irModes c L) (fun n =>
      P.shellMultiplier c j (nativeStepRatio D g j) v (adaptedMode L n) * phase n (y - x))
  · simp [h]

/-- At fixed depth the ordered finite receiving pair converges to the
same absorbed planar entry, with the plus position first in the displacement. -/
theorem tendsto_nativeReceiving_positionPair (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ < 1) (u v : ℤˣ) (x y : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    Tendsto (fun L : ℝ => scalarPart (partialWick (nativeReceivingCovariance D g L j)
      (receivingIntegratedPositionField c L false u x * receivingIntegratedPositionField c L true v y)))
      atTop (𝓝 (absorbedPlanarShellEntry P c j (nativeStepRatio D g j) (u, y) (v, x))) := by
  intro c P
  have hc : 0 < c := by
    unfold c packet7InitialRadius
    exact div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hlim : Tendsto (fun L : ℝ => if u = v then
      P.positionPropagator c L j (nativeStepRatio D g j) u (y - x) else 0)
      atTop (𝓝 (absorbedPlanarShellEntry P c j (nativeStepRatio D g j) (u, y) (v, x))) := by
    by_cases h : u = v
    · simpa only [absorbedPlanarShellEntry, ite_eq_left h] using
        tendsto_positionPropagator_absorbedPlanarShell P hc hz j u (y - x)
    · simpa only [absorbedPlanarShellEntry, ite_eq_right h] using
        (tendsto_const_nhds (x := (0 : ℂ)) : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (scalarPart_nativeReceiving_positionPair D g hL j u v x y).symm

end TiltedIsing.Impl.Reference.Packet7R1
