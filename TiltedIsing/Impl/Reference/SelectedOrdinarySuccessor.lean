-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroVacuum
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # Signed ordinary successor coefficients on the selected native run -/

public section

open Filter PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

attribute [local instance] resumFinite resumNormed resumAlgebra resumComplete

private theorem coeff_markedStepLogSeries_self (m : ℕ) (C : Fin m → ℂ) (X : Alg m)
    (hEven : parityMap _ (splitAlg X) = splitAlg X) (n : ℕ) :
    stepLogCoefficient C X (n+1) = ((n+1 : ℕ) : ℂ)⁻¹ •
      coeff n (markedStepLogSeries (partialWick C) X X) := by
  rw [stepLogCoefficient_eq_cumulant, coeff_markedStepLogSeries_partialWick_eq_cumulant
    C X X hEven hEven, ← map_smul, smul_smul]
  rw [show Fin.lastCases (splitAlg X) (fun _ : Fin n => splitAlg X) =
    (fun _ : Fin (n+1) => splitAlg X) from by
      funext i
      induction i using Fin.lastCases <;> simp]
  congr 2
  push_cast [Nat.factorial_succ]
  rw [mul_inv_rev, mul_comm]

/-- Summability of the scalar ordinary logarithm at a fixed period gives
absolute summability in every field degree. Marking a copy of the same
exponent multiplies the coefficient of order `n+1` by `n+1`, so the
ordinary coefficients follow from the signed one-mark resummation. -/
private theorem summable_norm_stepLogCoefficient_of_vacuumLog {m : ℕ} (C : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0) (hEven : parityMap _ (splitAlg X) = splitAlg X)
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖)) :
    Summable (fun n => ‖stepLogCoefficient C X n‖) := by
  have hs := summable_norm_markedStepLogSeries_of_vacuumLog (partialWick C) (partialWick_one C) hX X
    (by simpa only [vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
      scalarPart_phiEmbed, map_smul, smul_eq_mul] using hVac)
  apply (summable_nat_add_iff 1).mp
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [coeff_markedStepLogSeries_self m C X hEven]
  refine ((resumAlgebra m).norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private theorem stepLog_coord_hasSum_of_vacuumLog {m : ℕ} (C : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0) (hEven : parityMap _ (splitAlg X) = splitAlg X)
    (hVac : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖)) :
    let W := partialWick C (expTrunc X)
    scalarPart W ≠ 0 ∧ ∀ u : Finset (Fin (4*m)), u.Nonempty →
      HasSum (fun n => (basis m).coord u (stepLogCoefficient C X (n+1)))
        ((basis m).coord u (logNormalized W)) := by
  intro W
  have hs := summable_norm_stepLogCoefficient_of_vacuumLog C hX hEven hVac
  let targetAddGroup : IsTopologicalAddGroup (Alg m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let targetBoundedSMul : IsBoundedSMul ℂ (Alg m) :=
    IsBoundedSMul.of_norm_smul_le (resumAlgebra m).norm_smul_le
  let targetContinuousSMul : ContinuousSMul ℂ (Alg m) := IsBoundedSMul.continuousSMul
  have hcoord (u : Finset (Fin (4*m))) :
      Summable (fun n => ‖(basis m).coord u (stepLogCoefficient C X n)‖) := by
    let r := (basis m).coord u
    have h := hs.of_norm.hasSum.map r r.continuous_of_finiteDimensional
    exact h.summable.norm
  obtain ⟨hW,hV⟩ := partialWick_expTrunc_of_summable C hX hcoord
  refine ⟨hW.trans_ne (Complex.exp_ne_zero _), ?_⟩
  intro u hu
  have hVcoord : (basis m).coord u (logNormalized W) =
      ∑' n, (basis m).coord u (stepLogCoefficient C X n) := by
    classical
    rw [show logNormalized W = _ from hV, map_sub, coord_algebraMap_of_nonempty hu, sub_zero]
    simp only [stepLogSum, map_sum, map_smul, coord_basis, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum := (hasSum_nat_add_iff' 1).mpr (hVcoord.symm ▸ (hcoord u).of_norm.hasSum)
  simpa [stepLogCoefficient, firstSourceOrdinaryLogCoefficient] using hsum

/-- The positive-field coefficients of the next actual shell input are the
signed connected ordinary series, with one next-shell kinetic subtraction
and one next-shell field divisor. The vacuum hypothesis concerns the
current shell and suffices for the exact finite-period identities in all
degrees (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.7.1 [`sec:sharp-source-flow`]). -/
theorem nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let A := stepLogCoefficient (nativeReceivingCovariance D g L j) X
    let z := nativeStepRatio D g (j+1)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    Summable (fun n => ‖scalarPart (A n)‖) →
    nativeReceivingVacuum D g L j ≠ 0 ∧
      ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
        let a n := (1+z)⁻¹ ^ (u.card/2) *
          ((basis _).coord u (A (n+1)) - if n = 0 then (basis _).coord u K else 0)
        Summable (fun n => ‖a n‖) ∧
        HasSum a ((basis _).coord u (gmt20NativeShellInput P c L z (V (j+1) L))) := by
  intro c P V X A z K hVac
  let C := nativeReceivingCovariance D g L j
  have hX : scalarPart X = 0 := scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  have hEven : parityMap _ (splitAlg X) = splitAlg X := parityMap_split_nativeReceivingExponent D g L j
  obtain ⟨hW,hV⟩ := stepLog_coord_hasSum_of_vacuumLog C hX hEven hVac
  refine ⟨hW, ?_⟩
  intro u hu a
  have hsum : HasSum (fun n => (basis _).coord u (A (n+1))) ((basis _).coord u (V (j+1) L)) :=
    hV u hu
  have hK : HasSum (fun n : ℕ => if n = 0 then (basis _).coord u K else 0) ((basis _).coord u K) :=
    hasSum_ite_eq 0 _
  have h := (hsum.sub hK).mul_left ((1+z)⁻¹ ^ (u.card/2))
  have h' : HasSum a ((basis _).coord u (gmt20NativeShellInput P c L z (V (j+1) L))) := by
    rw [gmt20NativeShellInput, coord_rescaleEven, map_sub]
    exact h
  exact ⟨h'.summable.norm, h'⟩

end TiltedIsing.Impl.Reference.Packet7R1
