-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
public import TiltedIsing.Impl.RG.FirstTreesCumulant
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellResidualGram
import Mathlib.Tactic

/-! # Signed spatial contractions of the dressed continuum shell -/

@[expose] public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- A momentum coefficient in the continuum Fourier probe at an
adapted position. The sign of the Fourier phase is reversed at the
white endpoint. -/
noncomputable def packet7C3WardShellProbe (c L : ℝ) (w : ℤˣ)
    (x : ℝ × ℝ) (i : Fin (irDim c L)) : ℂ :=
  let p := (irEquiv c L).symm i
  if p.2 = w then ((L : ℂ)^2)⁻¹ *
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L p.1.val) x : ℂ))
  else 0

/-- The two lifted Fourier probes contract with the actual native shell
covariance. The two inverse areas leave one inverse area in the
position propagator. -/
theorem packet7C3WardShellProbe_contract
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ)
    (z : ℂ) (v w : ℤˣ) (x y : ℝ × ℝ) :
    (∑ i, packet7C3WardShellProbe c L v x i * P.shellCovariance c L j z i *
      packet7C3WardShellProbe c L w (-y) i) =
      if v = w then P.positionPropagator c L j z v (x-y) else 0 := by
  classical
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  by_cases hvw : v = w
  · subst w
    rw [ite_eq_left rfl, ← (irEquiv c L).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [packet7C3WardShellProbe, GMT20Parameters.shellCovariance, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single v]
    · rw [positionPropagator, Finset.mul_sum, ← Finset.sum_coe_sort (irModes c L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he :
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.val) x : ℂ)) *
            Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.val) (-y) : ℂ)) =
            Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.val) (x-y) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
        push_cast
        ring
      rw [← he]
      simp only [GMT20Parameters.shellMultiplier, modeMomentum, Complex.ofReal_inv, Complex.ofReal_pow,
        ite_true]
      field_simp [hL']
    · intro u _ hu
      simp [hu]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  · rw [ite_eq_right hvw]
    apply Finset.sum_eq_zero
    intro i _
    have h (hi : ((irEquiv c L).symm i).2 = v) : ((irEquiv c L).symm i).2 ≠ w :=
      fun hw => hvw (hi.symm.trans hw)
    by_cases hi : ((irEquiv c L).symm i).2 = v
    · simp [packet7C3WardShellProbe, h hi]
    · simp [packet7C3WardShellProbe, hi]

/-- On the actual dressed shell the signed chiral occurrence covariance
pays the residual BBF determinant with the scale-uniform squared
Gram constant. -/
theorem packet7C3WardShellResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let U (a : Bool) : ℤˣ := if a then 1 else -1
    let C := Matrix.of (fun i k => if χ i = ψ k then
      -P.positionPropagator c L j z (U (χ i)) (x i - y k) else 0)
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤
        (192*c/(Real.pi^2*P.sqrtDisc)/2^j)^(m-S.toList.length) := by
  classical
  intro U C
  choose A B hK hA hB using fun a : Bool => P.positionPropagator_gram_scale c hc hL j hz (U a)
  have hΓ : 0 ≤ 192*c/(Real.pi^2*P.sqrtDisc)/2^j := by
    have h := P.sqrtDisc_pos
    positivity
  exact residualIntegral_le_of_signedChiralGram _ _ hΓ A B hK hA hB χ ψ x y S b w H

end TiltedIsing.Impl.Reference
