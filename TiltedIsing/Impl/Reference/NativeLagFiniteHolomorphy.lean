-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInitialSymmetry
public import TiltedIsing.Impl.Reference.NativeTransferHolomorphy
import Mathlib.Tactic

/-! # Finite signed lags at a coupling with the native guards -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The actual finite-period signed lag is analytic at any coupling with
analytic ordinary and UV source reads and the indicated nonzero divisors. -/
theorem nativeFiniteLag_analyticAt_of_readGuards
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (L : ℝ) {g : ℂ} (j l : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V (k : ℕ) (t : ℂ) := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian t k
    let z (k : ℕ) (t : ℂ) := P.scalarRatio (limitLocalValues c (V k t))
    (∀ k ≤ j, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => read (V k t L)) g) →
    (∀ k ≤ j+1, AnalyticAt ℂ (z k) g ∧ nativeDivisor D g k ≠ 0) →
    (∀ k ≤ j, ∀ q : ℝ × ℝ, 1 + z k g * (P.irCutoff c k q : ℂ) ≠ 0) →
    (∀ k ≤ j, nativeReceivingVacuum D g L k ≠ 0) →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t =>
      read (gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian t w w 0 L)) g) →
    AnalyticAt ℂ (fun t => packet7C3ComplexOutgoingDensity D t 0 w) g →
    packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 →
    AnalyticAt ℂ (fun t => nativeBirthColumn D t w L j (j-l) +
      if l = j then nativeInitialColumn D t w L j else 0) g := by
  intro c P V z hOrd hDiv hCov hVac hUV hCal hCal₀
  let E (x : ℂ → Alg (irDim c L)) :=
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => read (x t)) g
  have hD (k : ℕ) (hk : k ≤ j+1) : AnalyticAt ℂ (fun t => nativeDivisor D t k) g := by
    exact analyticAt_const.add (hDiv k hk).1
  have hProbe (k : ℕ) (hk : k ≤ j+1) (x : ℂ → Alg (irDim c L)) (hx : E x) :
      AnalyticAt ℂ (fun t => nativeOutgoingProbe D t w L k (x t)) g := by
    simp only [nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul]
    exact ((hD k hk).inv (hDiv k hk).2).fun_mul (hx _)
  have hUnit (k : ℕ) (hk : k ≤ j+1) : E (fun t => nativeSourceUnit D t w L k) := by
    intro read
    simp only [nativeSourceUnit, map_smul, smul_eq_mul]
    exact (hD k hk).fun_mul analyticAt_const
  have hTransfer (k : ℕ) (hk : k ≤ j) (x : ℂ → Alg (irDim c L)) (hx : E x) :
      E (fun t => nativeReceivingTransfer D t L k (x t)) := by
    have hd := hDiv k (hk.trans (Nat.le_succ j))
    exact nativeSourceTransfer_read_analyticAt_of_guards P packet7C3UVProfile c packet7Gaussian
      k L x (hOrd k hk) hx hd.1 hd.2 (hCov k hk) (hVac k hk)
  have hRemainder (k : ℕ) (hk : k ≤ j) (x : ℂ → Alg (irDim c L)) (hx : E x) :
      E (fun t => nativeReceivingRemainder D t w L k (x t)) := by
    intro read
    simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, map_sub, map_smul, smul_eq_mul]
    exact (hTransfer k hk x hx read).sub
      ((hProbe (k+1) (Nat.succ_le_succ hk) _ (hTransfer k hk x hx)).fun_mul
        (hUnit (k+1) (Nat.succ_le_succ hk) read))
  have hEvolve (start k : ℕ) (hk : k ≤ j) (x : ℂ → Alg (irDim c L)) (hx : E x) :
      E (fun t => sourceRemainderEvolution (nativeReceivingRemainder D t w L) start k (x t)) := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      by_cases hs : start ≤ k
      · simpa only [sourceRemainderEvolution, ite_eq_left hs, LinearMap.comp_apply] using
          hRemainder k (Nat.le_of_succ_le hk) _ (ih (Nat.le_of_succ_le hk))
      · simpa only [sourceRemainderEvolution, ite_eq_right hs, LinearMap.id_apply] using hx
  have hInit : E (fun t => nativeInitialInput D t w L) := by
    have hInsert : E (fun t => nativeCalibratedInsertion D t w L 0) := by
      intro read
      simp only [nativeCalibratedInsertion, map_smul, smul_eq_mul]
      exact (hCal.inv hCal₀).fun_mul (hUV read)
    intro read
    simp only [nativeInitialInput, nativeFiniteDensity, map_sub, map_smul, smul_eq_mul]
    exact (hInsert read).sub
      ((hProbe 0 (Nat.zero_le _) _ hInsert).fun_mul (hUnit 0 (Nat.zero_le _) read))
  have hInitial : AnalyticAt ℂ (fun t => nativeInitialColumn D t w L j) g := by
    simp only [nativeInitialColumn_eq_read_iterate, nativeInitialIterate]
    apply hProbe (j+1) le_rfl
    exact hTransfer j le_rfl _ (hEvolve 0 j le_rfl _ hInit)
  have hBirth : AnalyticAt ℂ (fun t => nativeBirthColumn D t w L j (j-l)) g := by
    by_cases he : j-l = j
    · simp only [nativeBirthColumn, ite_eq_left he]
      exact (hProbe (j+1) le_rfl _ (hTransfer j le_rfl _ (hUnit j (Nat.le_succ _)))).sub
        ((hD (j+1) le_rfl).inv (hDiv (j+1) le_rfl).2)
    · simp only [nativeBirthColumn_eq_read_iterate D _ w L he, nativeBirthIterate]
      apply hProbe (j+1) le_rfl
      exact hTransfer j le_rfl _ (hEvolve (j-l+1) j le_rfl _
        (hRemainder (j-l) (Nat.sub_le ..) _ (hUnit _ (Nat.sub_le .. |>.trans (Nat.le_succ _)))))
  by_cases he : l = j
  · simpa only [ite_eq_left he] using hBirth.fun_add hInitial
  · simpa only [ite_eq_right he, add_zero] using hBirth

end TiltedIsing.Impl.Reference.Packet7R1
