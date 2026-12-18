-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryModePhase
public import TiltedIsing.Impl.Reference.SelectedOrdinarySlopeSymmetry
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import Mathlib.Tactic

/-! # Momentum and chirality relabelling of a native receiving shell -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock

/-- Relabel the exact retained carrier, preserving membership in the cutoff. -/
noncomputable def nativeMomentumPerm {c L : ℝ} (u : Equiv.Perm (ℤ × ℤ))
    (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L) (χ : Equiv.Perm ℤˣ) :
    Equiv.Perm (Fin (irDim c L)) :=
  (irEquiv c L).symm.trans
    ((Equiv.prodCongr (u.subtypeEquiv (fun n => (hu n).symm)) χ).trans (irEquiv c L))

private theorem nativeMomentumPerm_apply {c L : ℝ} (u : Equiv.Perm (ℤ × ℤ))
    (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L) (χ : Equiv.Perm ℤˣ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ) :
    nativeMomentumPerm u hu χ (irEquiv c L (⟨n, hn⟩, w)) =
      irEquiv c L (⟨u n, (hu n).2 hn⟩, χ w) := by
  simp [nativeMomentumPerm, Equiv.subtypeEquiv]

/-- Act on both field blocks by the same momentum and chirality relabelling.
Only the plus field carries the chirality phase. -/
@[expose] noncomputable def nativeMomentumAction {c L : ℝ} (u : Equiv.Perm (ℤ × ℤ))
    (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L) (χ : Equiv.Perm ℤˣ)
    (phase : ℤˣ → ℂ) : Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
  phasedModeMap (nativeMomentumPerm u hu χ) (fun a => phase ((irEquiv c L).symm a).2)

/-- The finite momentum action on a single slow field, with the same zero
extension outside the retained carrier. -/
theorem nativeMomentumAction_phiMode {c L : ℝ} (u : Equiv.Perm (ℤ × ℤ))
    (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L) (χ : Equiv.Perm ℤˣ)
    (phase : ℤˣ → ℂ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    nativeMomentumAction u hu χ phase (phiMode c L p n w) =
      (if p then phase w else 1) • phiMode c L p (u n) (χ w) := by
  classical
  by_cases hn : n ∈ irModes c L
  · rw [phiMode, dite_eq_left hn, phiMode, dite_eq_left ((hu n).2 hn)]
    simp only [nativeMomentumAction, phasedModeMap_phi, Equiv.symm_apply_apply,
      nativeMomentumPerm_apply]
  · simp [phiMode, hn, mt (hu n).1 hn]

/-- The signed covariance relation for the actual two-point kernel follows
from invariance of the finite Grassmann potential under the momentum action. -/
theorem twoPointKernel_eq_phase_of_momentumAction {c L : ℝ}
    (u : Equiv.Perm (ℤ × ℤ)) (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L)
    (χ : Equiv.Perm ℤˣ) (phase : ℤˣ → ℂ) (V : Alg (irDim c L))
    (hV : nativeMomentumAction u hu χ phase V = V) (n : ℤ × ℤ) (w : ℤˣ) :
    twoPointKernel c L V (u n) (χ w) = phase w * twoPointKernel c L V n w := by
  classical
  by_cases hn : n ∈ irModes c L
  · rw [twoPointKernel, dite_eq_left ((hu n).2 hn), twoPointKernel, dite_eq_left hn,
      ← nativeMomentumPerm_apply u hu χ n hn w]
    conv_lhs => rw [← hV]
    rw [nativeMomentumAction, phasedModeMap_pairCoeff, Equiv.symm_apply_apply]
    ring
  · simp [twoPointKernel, hn, mt (hu n).1 hn]

private theorem sum_irModes_perm {A : Type*} [AddCommMonoid A] {c L : ℝ}
    (u : Equiv.Perm (ℤ × ℤ)) (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L)
    (f : ℤ × ℤ → A) : (∑ n ∈ irModes c L, f (u n)) = ∑ n ∈ irModes c L, f n := by
  apply Finset.sum_bij' (fun n _ => u n) (fun n _ => u.symm n)
  · exact fun n hn => (hu n).2 hn
  · exact fun n hn => (hu (u.symm n)).1 (by simpa using hn)
  · intro n _
    exact u.symm_apply_apply n
  · intro n _
    exact u.apply_symm_apply n
  · intros
    rfl

private theorem nativeMomentumAction_kinetic (P : GMT20Parameters) {c L : ℝ}
    (u : Equiv.Perm (ℤ × ℤ)) (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L)
    (χ : Equiv.Perm ℤˣ) (phase : ℤˣ → ℂ)
    (hdisp : ∀ n w, P.dispersion (χ w) (P.modeMomentum L (u n)) =
      phase w * P.dispersion w (P.modeMomentum L n)) (z : ℂ) :
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    nativeMomentumAction u hu χ phase K = K := by
  intro K
  have hcoef (n : ℤ × ℤ) (w : ℤˣ) :
      (adaptedMode L n).1 * (z * Complex.I * P.sqrtDisc) +
        (adaptedMode L n).2 * (-z * ((w : ℤ) : ℂ) * P.sqrtDisc) =
      -z * P.dispersion w (P.modeMomentum L n) := by
    simp only [modeMomentum, dispersion_chart]
    ring
  simp only [K, localQuadratic, zero_add, map_smul, map_sum, map_mul,
    nativeMomentumAction_phiMode, Bool.false_eq_true, ite_false, ite_true, one_smul,
    smul_mul_assoc, smul_smul, hcoef]
  apply congrArg (((L : ℂ)^2)⁻¹ • ·)
  conv_rhs => rw [← sum_irModes_perm u hu]
  apply Finset.sum_congr rfl
  intro n _
  conv_rhs => rw [← Equiv.sum_comp χ]
  apply Finset.sum_congr rfl
  intro w _
  rw [hdisp]
  rw [mul_left_comm (-z) (phase w), mul_comm (-z * P.dispersion w (P.modeMomentum L n))]

/-- The actual native shell step preserves any retained momentum action that
compensates its kinetic symbol and its absorbed covariance. -/
theorem nativePotential_succ_invariant_of_momentumAction
    (P : GMT20Parameters) (profile : GMT20NativeUVProfile) {c L : ℝ}
    (u : Equiv.Perm (ℤ × ℤ)) (hu : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L)
    (χ : Equiv.Perm ℤˣ) (phase : ℤˣ → ℂ)
    (hdisp : ∀ n w, P.dispersion (χ w) (P.modeMomentum L (u n)) =
      phase w * P.dispersion w (P.modeMomentum L n))
    (hcov : ∀ j z a, phase ((irEquiv c L).symm a).2 *
      P.shellCovariance c L j z (nativeMomentumPerm u hu χ a) =
        P.shellCovariance c L j z a)
    (v : GMT20NativePotential) (g : ℂ) (j : ℕ)
    (hV : nativeMomentumAction u hu χ phase (gmt20NativePotential P profile c v g j L) =
      gmt20NativePotential P profile c v g j L) :
    nativeMomentumAction u hu χ phase (gmt20NativePotential P profile c v g (j+1) L) =
      gmt20NativePotential P profile c v g (j+1) L := by
  have hact : phasedModeMap (nativeMomentumPerm u hu χ)
      (fun a => phase ((irEquiv c L).symm a).2) = nativeMomentumAction u hu χ phase := rfl
  have hinput (z : ℂ) :
      nativeMomentumAction u hu χ phase
        (gmt20NativeShellInput P c L z (gmt20NativePotential P profile c v g j L)) =
      gmt20NativeShellInput P c L z (gmt20NativePotential P profile c v g j L) := by
    simp only [gmt20NativeShellInput, nativeMomentumAction, phasedModeMap_rescaleEven, map_sub]
    rw [hact, hV,
      nativeMomentumAction_kinetic P u hu χ phase hdisp z]
  simp only [gmt20NativePotential.eq_2, nativeMomentumAction, phasedModeMap_logNormalized,
    phasedModeMap_partialWick _ _ _ (hcov _ _), expTrunc, map_sum, map_smul, map_pow,
    phasedModeMap_substitute]
  rw [hact, hinput]

end TiltedIsing.Impl.Reference.Packet7R1
