-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPreparedQuarterTurn
public import TiltedIsing.Impl.Reference.C3QuarticPhaseModes
import all TiltedIsing.Impl.Reference.C3QuarticPreparedQuarterTurn
public import TiltedIsing.Impl.Reference.C3QuarticConjugateUV
import Mathlib.Tactic

/-! # Quarter-turn covariance of the absorbed C.3 step -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters TiltedIsing.Impl.RG

/-- Permute the momentum indices by a quarter-turn and multiply each plus
field by the phase of its chiral dispersion. -/
@[expose] noncomputable def packet7C3QuarterTurnMap {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
  phaseModeMap
    (packet7C3ModeRelabel referenceDensityQuarterTurnEquiv
      (packet7C3QuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ))
    (fun i => Complex.I * ((((irEquiv c L).symm i).2 : ℤ) : ℂ))

theorem packet7C3QuarterTurnMap_phiMode {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    packet7C3QuarterTurnMap hc hL (phiMode c L p n w) =
      (if p then Complex.I * ((w : ℤ) : ℂ) else 1) •
        phiMode c L p (referenceDensityQuarterTurn n) w := by
  classical
  by_cases hn : n ∈ irModes c L
  · rw [phiMode, dite_eq_left hn, phiMode, dite_eq_left ((packet7C3QuarterTurn_mem_irModes hc hL n).2 hn)]
    unfold packet7C3QuarterTurnMap
    simp only [phaseModeMap_phi, packet7C3ModeRelabel_apply, Equiv.symm_apply_apply,
      Equiv.refl_apply, referenceDensityQuarterTurnEquiv, Equiv.coe_fn_mk]
  · have hr : referenceDensityQuarterTurn n ∉ irModes c L :=
      fun h => hn ((packet7C3QuarterTurn_mem_irModes hc hL n).1 h)
    simp only [phiMode, dite_eq_right hn, dite_eq_right hr, map_zero, smul_zero]

theorem packet7C3QuarterTurnMap_twoPointKernel {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (V : Alg (irDim c L)) (n : ℤ × ℤ) (w : ℤˣ) :
    twoPointKernel c L (packet7C3QuarterTurnMap hc hL V) (referenceDensityQuarterTurn n) w =
      (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w := by
  classical
  by_cases hn : n ∈ irModes c L
  · let e := packet7C3ModeRelabel referenceDensityQuarterTurnEquiv
        (packet7C3QuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
    let a := irEquiv c L (⟨n, hn⟩, w)
    have he : e a = irEquiv c L (⟨referenceDensityQuarterTurn n,
        (packet7C3QuarterTurn_mem_irModes hc hL n).2 hn⟩, w) :=
      packet7C3ModeRelabel_apply _ _ _ _ _
    rw [twoPointKernel, dite_eq_left ((packet7C3QuarterTurn_mem_irModes hc hL n).2 hn),
      twoPointKernel, dite_eq_left hn]
    rw [← he]
    unfold packet7C3QuarterTurnMap
    change (L : ℂ)^2 * pairCoeff (phaseModeMap e _ V) (e a) =
      (Complex.I * ((w : ℤ) : ℂ)) * ((L : ℂ)^2 * pairCoeff V a)
    rw [phaseModeMap_pairCoeff]
    simp only [a, Equiv.symm_apply_apply]
    ring
  · have hr : referenceDensityQuarterTurn n ∉ irModes c L :=
      fun h => hn ((packet7C3QuarterTurn_mem_irModes hc hL n).1 h)
    simp [twoPointKernel, hn, hr]

private theorem quarterTurn_phase_ne_zero (w : ℤˣ) :
    Complex.I * ((w : ℤ) : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or w with rfl | rfl <;> simp [Complex.I_ne_zero]

theorem packet7C3QuarterTurn_sum_modes {A : Type*} [AddCommMonoid A] {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (F : ℤ × ℤ → A) :
    (∑ n ∈ irModes c L, F (referenceDensityQuarterTurn n)) = ∑ n ∈ irModes c L, F n := by
  let R := referenceDensityQuarterTurnEquiv
  change (∑ n ∈ irModes c L, F (R n)) = _
  apply Finset.sum_bij' (fun n _ => R n) (fun n _ => R.symm n)
  · exact fun n hn => (packet7C3QuarterTurn_mem_irModes hc hL n).2 hn
  · intro n hn
    apply (packet7C3QuarterTurn_mem_irModes hc hL (R.symm n)).1
    change R (R.symm n) ∈ irModes c L
    rwa [Equiv.apply_symm_apply]
  · exact fun n _ => R.symm_apply_apply n
  · exact fun n _ => R.apply_symm_apply n
  · intros
    rfl

private theorem quarterTurn_kinetic (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (z : ℂ) :
    let K := localQuadratic c L (fun _ => 0)
      (fun w => (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    packet7C3QuarterTurnMap hc hL K = K := by
  intro K
  let T (n : ℤ × ℤ) (w : ℤˣ) := (-z * P.dispersion w (P.modeMomentum L n)) •
      (phiMode c L true n w * phiMode c L false n w)
  have hK : K = ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c L, ∑ w : ℤˣ, T n w := by
    unfold K localQuadratic
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
    unfold T
    congr 1
    rw [modeMomentum, dispersion_chart]
    ring
  have hT (n : ℤ × ℤ) (w : ℤˣ) :
      packet7C3QuarterTurnMap hc hL (T n w) = T (referenceDensityQuarterTurn n) w := by
    simp only [T, map_smul, map_mul, packet7C3QuarterTurnMap_phiMode, ite_true,
      Bool.false_eq_true, ite_false, one_smul, smul_mul_assoc, smul_smul,
      nativeDispersion_quarterTurn]
    congr 1
    ring
  rw [hK]
  simp only [map_smul, map_sum, hT]
  rw [packet7C3QuarterTurn_sum_modes hc hL (fun n => ∑ w : ℤˣ, T n w)]

/-- The full absorbed step commutes with the quarter-turn at each
supplied shell ratio, including the kinetic subtraction. -/
theorem packet7C3QuarterTurnMap_nativeShell (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ) (V : Alg (irDim c L)) :
    packet7C3QuarterTurnMap hc hL (logNormalized (partialWick (P.shellCovariance c L j z)
        (expTrunc (substitute (gmt20NativeShellInput P c L z V))))) =
      logNormalized (partialWick (P.shellCovariance c L j z)
        (expTrunc (substitute (gmt20NativeShellInput P c L z (packet7C3QuarterTurnMap hc hL V))))) := by
  let e := packet7C3ModeRelabel referenceDensityQuarterTurnEquiv
    (packet7C3QuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
  let ω (i : Fin (irDim c L)) := Complex.I * ((((irEquiv c L).symm i).2 : ℤ) : ℂ)
  let C := P.shellCovariance c L j z
  have hC : ∀ i, C i = ω i * C (e i) := by
    intro i
    obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv c L).surjective i
    rw [show e (irEquiv c L (n,w)) = irEquiv c L
      (⟨referenceDensityQuarterTurn n.val, (packet7C3QuarterTurn_mem_irModes hc hL n.val).2 n.property⟩,w)
      from packet7C3ModeRelabel_apply _ _ _ _ _]
    simp only [C, ω, Equiv.symm_apply_apply,
      packet7C3ShellCovariance_quarterTurn P hc hL j z n.property w, ← mul_assoc,
      mul_inv_cancel₀ (quarterTurn_phase_ne_zero w), one_mul]
  unfold packet7C3QuarterTurnMap
  change phaseModeMap e ω (logNormalized (partialWick C _)) = _
  rw [phaseModeMap_logNormalized, phaseModeMap_partialWick_of_covariance _ _ _ _ hC,
    phaseModeMap_expTrunc, phaseModeMap_substitute]
  unfold gmt20NativeShellInput
  rw [phaseModeMap_rescaleEven, map_sub]
  exact congrArg (fun Y => logNormalized (partialWick C (expTrunc (substitute
    (rescaleEven (1+z)⁻¹ (packet7C3QuarterTurnMap hc hL V - Y))))))
    (quarterTurn_kinetic P hc hL z)

end TiltedIsing.Impl.Reference
