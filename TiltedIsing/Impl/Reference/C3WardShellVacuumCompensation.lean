-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardEven
import all TiltedIsing.Impl.Reference.C3WardDressedMoments
import all TiltedIsing.Impl.Reference.C3FixedStopGaussian
import Mathlib.Tactic

/-! # The absorbed shell vacuum as an ordinary Gaussian vacuum

The kinetic quadratic can be moved back into the single-shell covariance
for scalar reads. The resulting denominator has the outgoing cumulative
cutoff. This gives the signed determinant on the actual absorbed history.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- For the scalar shell Gaussian without the kinetic counterterm, the
same annular cutoff is divided by the outgoing kinetic denominator. -/
noncomputable def packet7C3WardShellVacuumCovariance
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (z : ℂ) (i : Fin (irDim c L)) : ℂ :=
  let a := (irEquiv c L).symm i
  let q := adaptedMode L a.1.val
  let μ := P.dispersion a.2 (P.modeMomentum L a.1.val) / (L : ℂ)^2
  (P.irShell c j q : ℂ) / (1 + z * (P.irCutoff c (j+1) q : ℂ)) / μ

/-- Removing the kinetic quadratic and undoing the even field rescaling
in any scalar moment give the same determinant with the outgoing-cutoff
covariance. The label polynomial `X` is kept in its original field units. -/
theorem packet7C3WardShellVacuum_moment_eq
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ)
    (z a : ℂ) (hz : ‖z‖ < 1) (ha : a^2 = (1+z)⁻¹)
    (V X : Alg (irDim c L)) (hV : scalarPart V = 0) :
    let χ k i := (P.irCutoff c k (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let R := torus (fun _ => a)
    scalarPart (partialWick (packet7C3WardShellVacuumCovariance P c L j z)
        (expTrunc (substitute V) * substitute X)) =
      (∏ i, (1 + z * χ j i) / (1 + z * χ (j+1) i)) *
        scalarPart (partialWick (P.shellCovariance c L j z)
          (expTrunc (substitute (R (V-K))) * substitute (R X))) := by
  intro χ K R
  let q (i : Fin (irDim c L)) := adaptedMode L ((irEquiv c L).symm i).1.val
  let d (i : Fin (irDim c L)) :=
    P.dispersion ((irEquiv c L).symm i).2 (P.modeMomentum L ((irEquiv c L).symm i).1.val)
  let μ (i : Fin (irDim c L)) := d i / (L : ℂ)^2
  let χeff i := (P.irShell c j (q i) : ℂ) / (1 + z * χ (j+1) i)
  have hL₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have hd i : d i ≠ 0 := P.dispersion_modeMomentum_ne_zero hL _ _
  have hμ i : μ i ≠ 0 := div_ne_zero (hd i) hL₂
  have hχ k i : 1 + z * χ k i ≠ 0 := packet7C3_ratioGuard P c k z hz (q i)
  have hu : 1 + z ≠ 0 := by
    intro he
    have h : z = -1 := eq_neg_of_add_eq_zero_right he
    simp [h] at hz
  have hEff i : 1 + z * χeff i = (1 + z * χ j i) / (1 + z * χ (j+1) i) := by
    dsimp only [χeff]
    have hs : (P.irShell c j (q i) : ℂ) = χ j i - χ (j+1) i := by
      simp only [irShell, Complex.ofReal_sub, χ, q]
    rw [hs]
    field_simp [hχ (j+1) i]
    ring
  have hC : Matrix.diagonal (fun i => χeff i / ((1 + z * χeff i) * μ i)) =
      a^2 • Matrix.diagonal (P.shellCovariance c L j z) := by
    ext i k
    by_cases hik : i = k
    · subst k
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, ha, hEff]
      change χeff i / (((1 + z * χ j i) / (1 + z * χ (j+1) i)) * μ i) =
        (1 + z)⁻¹ * ((L : ℂ)^2 *
          ((P.irShell c j (q i) : ℂ) * (1+z) / (1 + z * χ j i)) / d i)
      dsimp only [χeff, μ]
      field_simp [hL₂, hd i, hχ j i, hχ (j+1) i, hu]
    · simp [hik]
  have h := wardDressedMoment_of_covariance χeff μ (packet7C3WardShellVacuumCovariance P c L j z)
    (P.shellCovariance c L j z) z a V K X hμ (fun i => by rw [hEff]; exact div_ne_zero (hχ j i) (hχ (j+1) i))
    rfl hC hV (scalarPart_localQuadratic c L _ _) (packet7C3WardKinetic_colourForm P c L z)
  simpa only [hEff] using h

private theorem wardShellInput_vacuum_ne_zero_iff
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ)
    (z : ℂ) (V : Alg (irDim c L)) (hz : ‖z‖ < 1) (hV : scalarPart V = 0) :
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    (∀ S : Finset (Fin (4 * irDim c L)), ¬ Even S.card →
      (basis _).repr (V - K) S = 0) →
    (scalarPart (partialWick (P.shellCovariance c L j z)
        (expTrunc (substitute (gmt20NativeShellInput P c L z V)))) ≠ 0 ↔
      scalarPart (partialWick (packet7C3WardShellVacuumCovariance P c L j z)
        (expTrunc (substitute V))) ≠ 0) := by
  intro K he
  let χ k i := (P.irCutoff c k (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1+z)⁻¹) (n := 2) (by decide)
  have hRescale : torus (fun _ => a) (V-K) = gmt20NativeShellInput P c L z V := by
    rw [← packet7C3Ward_rescaleEven_eq_substitution a _ he, ha]
    rfl
  have h := packet7C3WardShellVacuum_moment_eq P c L hL j z a hz ha V 1 hV
  change scalarPart (partialWick (packet7C3WardShellVacuumCovariance P c L j z)
      (expTrunc (substitute V) * substitute 1)) =
    (∏ i, (1 + z * χ j i) / (1 + z * χ (j+1) i)) *
      scalarPart (partialWick (P.shellCovariance c L j z)
        (expTrunc (substitute (torus (fun _ => a) (V-K))) * substitute ((torus (fun _ => a)) 1))) at h
  simp only [map_one, mul_one, hRescale] at h
  rw [h]
  have hχ k i : 1 + z * χ k i ≠ 0 :=
    packet7C3_ratioGuard P c k z hz (adaptedMode L ((irEquiv c L).symm i).1.val)
  have hDet : (∏ i, (1 + z * χ j i) / (1 + z * χ (j+1) i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hχ j i) (hχ (j+1) i)
  exact ⟨fun hv => mul_ne_zero hDet hv, fun hv => (mul_ne_zero_iff.mp hv).2⟩

/-- On the selected Ward history the ordinary shell vacuum is nonzero
exactly when its scalar integral with the outgoing-cutoff covariance
and the unsubtracted interaction is nonzero. -/
theorem packet7C3WardAbsorbedWeight_vacuum_ne_zero_iff
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    ‖z‖ < 1 → scalarPart (V j L) = 0 →
      (scalarPart (packet7C3WardAbsorbedWeight G g L j A).ordinary ≠ 0 ↔
        scalarPart (partialWick (packet7C3WardShellVacuumCovariance P c L j z)
          (expTrunc (substitute (V j L)))) ≠ 0) := by
  intro P c V z hz hV
  change scalarPart (partialWick (P.shellCovariance c L j z)
      (expTrunc (substitute (gmt20NativeShellInput P c L z (V j L))))) ≠ 0 ↔ _
  exact wardShellInput_vacuum_ne_zero_iff P c L hL j z (V j L) hz hV fun S hS =>
    (packet7C3WardEvenIncomings G g L 1 1 0 0 j S hS).1

/-- Absolute summability of the connected scalar coefficients of the
outgoing-cutoff covariance gives the ordinary vacuum guard on the
actual absorbed history. -/
theorem packet7C3WardAbsorbedWeight_vacuum_ne_zero_of_connected_sum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let C := packet7C3WardShellVacuumCovariance P c L j z
    ‖z‖ < 1 → scalarPart (V j L) = 0 →
      (Summable fun n => ‖firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute (V j L))) n‖) →
      scalarPart (packet7C3WardAbsorbedWeight G g L j A).ordinary ≠ 0 := by
  intro P c V z C hz hV hsum
  apply (packet7C3WardAbsorbedWeight_vacuum_ne_zero_iff G g L hL j A hz hV).mpr
  exact scalarPart_partialWick_expTrunc_ne_zero_of_summable C
    ((scalarPart_substitute (V j L)).trans hV) hsum

end TiltedIsing.Impl.Reference
