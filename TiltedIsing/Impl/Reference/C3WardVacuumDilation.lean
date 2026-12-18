-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumLine
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import Mathlib.Tactic

/-! # Scalar shell contractions in the UV coefficient length units -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem wardRetainedPositionProbe_apply
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) (i : Fin (irDim c L)) :
    let m := (irEquiv c L).symm i
    packet7C3RetainedPositionProbe c L T a β x (phiIdx i (!β.2)) =
      if decide (m.2 = 1) = β.1 then
        (if β.2 then -a⁻¹ else a⁻¹) * ((T : ℂ)^2)⁻¹ *
          Complex.exp (referenceDensityTorusRawFourierPhase T m.1.val (if β.2 then x else -x))
      else 0 := by
  classical
  intro m
  unfold packet7C3RetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single m]
  · rw [show irEquiv c L m = i from (irEquiv c L).apply_symm_apply i]
    simp only [ite_true, mul_one]
    split_ifs <;> ring
  · intro k _ hk
    have he : phiIdx (irEquiv c L k) (!β.2) ≠ phiIdx i (!β.2) := by
      intro h
      exact hk ((irEquiv c L).injective
        ((phiIdx_inj.mp h).1.trans ((irEquiv c L).apply_symm_apply i).symm))
    rw [if_neg (Ne.symm he), mul_zero, mul_zero]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

/-- After rescaling the period by `s`, the outgoing scalar shell has
the same momentum labels and cutoff at radius two. The diagonal
covariance in the original exterior units contributes `L²/s`. -/
theorem packet7C3WardShellVacuumCovariance_dilate
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (i : Fin (irDim (2*s) L)) :
    let m := (irEquiv (2*s) L).symm i
    packet7C3WardShellVacuumCovariance P (2*s) L j z i =
      ((L : ℂ)^2 / (s : ℂ)) * packet7C3WardVacuumMultiplier P 2 j z m.2
        (adaptedMode (s*L) m.1.val) := by
  intro m
  let q := adaptedMode (s*L) m.1.val
  have hχ (k : ℕ) : P.irCutoff (2*s) k (adaptedMode L m.1.val) = P.irCutoff 2 k q :=
    nativeUVC3_irCutoff_dilate P s L hs hL k m.1.val
  have hShell : P.irShell (2*s) j (adaptedMode L m.1.val) = P.irShell 2 j q := by
    simp only [irShell, hχ]
  have hD : P.dispersion m.2 (P.modeMomentum L m.1.val) =
      (s : ℂ) * P.dispersion m.2 (P.chart q) := by
    rw [modeMomentum, nativeUVC3_adaptedMode_dilate s L hs hL, dispersion_chart_smul]
  change ((P.irShell (2*s) j (adaptedMode L m.1.val) : ℝ) : ℂ) /
        (1 + z * (P.irCutoff (2*s) (j+1) (adaptedMode L m.1.val) : ℂ)) /
        (P.dispersion m.2 (P.modeMomentum L m.1.val) / (L : ℂ)^2) = _
  rw [hShell, hχ, hD, packet7C3WardVacuumMultiplier]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem wardTransportedProbe_phase_mul (T : ℝ) (n : ℤ × ℤ) (x y : ℝ × ℝ) :
    Complex.exp (referenceDensityTorusRawFourierPhase T n x) *
      Complex.exp (referenceDensityTorusRawFourierPhase T n (-y)) =
      Complex.exp (Complex.I * (momentumPairing (adaptedMode T n) (y-x) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  have he : referenceDensityShellMomentum T n = adaptedMode T n := rfl
  simp only [referenceDensityTorusRawFourierPhase, he, momentumPairing,
    Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- The signed retained probes used in the ordinary UV coefficient
contract on the actual scalar shell to the outgoing-cutoff line in
the rescaled period. Their inverse field factors exactly cancel the
three powers of the change of length. -/
theorem packet7C3WardRetainedVacuumProbe_contract
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (χ ψ : Bool) (x y : ℝ × ℝ) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    (∑ i, packet7C3RetainedPositionProbe c L T a (χ,true) x (phiIdx i false) *
      packet7C3WardShellVacuumCovariance P c L j z i *
      packet7C3RetainedPositionProbe c L T a (ψ,false) y (phiIdx i true)) =
      if χ = ψ then -(P.sqrtDisc : ℂ) *
        packet7C3WardVacuumPosition P 2 T j z (if χ then 1 else -1) (y-x) else 0 := by
  classical
  intro c T a
  let u (χ : Bool) : ℤˣ := if χ then 1 else -1
  have hunit (k : ℤˣ) (b : Bool) : decide (k = 1) = b ↔ k = u b := by
    cases b <;> rcases Int.units_eq_one_or k with h | h <;> simp [u,h]
  have hβ (i : Fin (irDim c L)) :
      packet7C3RetainedPositionProbe c L T a (χ,true) x (phiIdx i false) =
        if ((irEquiv c L).symm i).2 = u χ then
          (-a⁻¹) * ((T : ℂ)^2)⁻¹ *
            Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val x)
        else 0 := by
    simpa only [hunit, Prod.snd, Prod.fst, Bool.not_true, ite_true] using
      wardRetainedPositionProbe_apply c L T a (χ,true) x i
  have hψ (i : Fin (irDim c L)) :
      packet7C3RetainedPositionProbe c L T a (ψ,false) y (phiIdx i true) =
        if ((irEquiv c L).symm i).2 = u ψ then
          a⁻¹ * ((T : ℂ)^2)⁻¹ *
            Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val (-y))
        else 0 := by
    simpa only [hunit, Prod.snd, Prod.fst, Bool.not_false, Bool.false_eq_true, ite_false] using
      wardRetainedPositionProbe_apply c L T a (ψ,false) y i
  have hC (i : Fin (irDim c L)) :
      packet7C3WardShellVacuumCovariance P c L j z i =
        ((L : ℂ)^2 / (s : ℂ)) * packet7C3WardVacuumMultiplier P 2 j z
          ((irEquiv c L).symm i).2 (adaptedMode T ((irEquiv c L).symm i).1.val) :=
    packet7C3WardShellVacuumCovariance_dilate P s L hs hL j z i
  simp_rw [hβ, hC, hψ]
  rw [← (irEquiv c L).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_irrel]
  by_cases h : χ = ψ
  · subst ψ
    rw [if_pos rfl, Finset.sum_eq_single (u χ)]
    · rw [packet7C3WardVacuumPosition, ← mul_assoc, Finset.mul_sum]
      change _ = ∑ n ∈ irModes 2 T, _
      rw [← nativeUVC3_irModes_dilate s L hs hL, ← Finset.sum_coe_sort (irModes c L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [if_pos rfl]
      have ha : a⁻¹ ^ 2 = (s : ℂ)^3 * (P.sqrtDisc : ℂ) := by
        dsimp only [a]
        rw [inv_inv, ← Complex.ofReal_pow,
          Real.sq_sqrt (by have := P.sqrtDisc_pos; positivity), Complex.ofReal_mul, Complex.ofReal_pow]
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hs hL).ne'
      rw [show (if χ then (1 : ℤˣ) else -1) = u χ from rfl]
      conv_rhs => rw [← wardTransportedProbe_phase_mul]
      push_cast
      calc
        _ = -(a⁻¹ ^ 2) * (((T : ℂ)^2)⁻¹)^2 * ((L : ℂ)^2 / (s : ℂ)) *
            (packet7C3WardVacuumMultiplier P 2 j z (u χ) (adaptedMode T n.val) *
              (Complex.exp (referenceDensityTorusRawFourierPhase T n.val x) *
               Complex.exp (referenceDensityTorusRawFourierPhase T n.val (-y)))) := by ring
        _ = _ := by
          rw [ha]
          simp only [T, Complex.ofReal_mul]
          field_simp [hs',hL',hT']
    · intro k _ hk
      simp [hk]
    · intro hk
      exact (hk (Finset.mem_univ _)).elim
  · rw [if_neg h]
    have hu : u χ ≠ u ψ := by
      cases χ <;> cases ψ <;> simp_all [u]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = u χ
    · have hk' : k ≠ u ψ := fun he => hu (hk.symm.trans he)
      simp [hk']
    · simp [hk]

end TiltedIsing.Impl.Reference
