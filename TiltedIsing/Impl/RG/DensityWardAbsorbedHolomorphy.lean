-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardAbsorbed
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import Mathlib.Analysis.Analytic.Constructions
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy
import all TiltedIsing.Impl.Reference.NativeTransferHolomorphy
import TiltedIsing.Impl.Reference.NativeKineticDiscStep
import TiltedIsing.Impl.Reference.JointStepGuards

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

private theorem wardNormalizedMarks_analyticAt_of_weight
    {m : ℕ} {g : ℂ} {U X Y Z : ℂ → Alg m}
    (hU : AnalyticAt ℂ U g) (hX : AnalyticAt ℂ X g)
    (hY : AnalyticAt ℂ Y g) (hZ : AnalyticAt ℂ Z g) (hVac : scalarPart (U g) ≠ 0) :
    let W t := (Packet7C3MarkedWeight.mk (U t) (X t) (Y t) (Z t)).normalizedMarks
    AnalyticAt ℂ (fun t => (W t).1) g ∧ AnalyticAt ℂ (fun t => (W t).2.1) g ∧
      AnalyticAt ℂ (fun t => (W t).2.2) g := by
  intro W
  have hInv : AnalyticAt ℂ (fun t => (scalarPart (U t))⁻¹) g :=
    (finiteHolomorphy_read hU scalarPart).inv hVac
  let I (t : ℂ) := (scalarPart (U t))⁻¹ • ∑ k ∈ Finset.range (4 * m + 1),
    (1 - (scalarPart (U t))⁻¹ • U t)^k
  have hI : AnalyticAt ℂ I g := by
    have hNorm := (analyticAt_const (v := (1 : Alg m))).sub (finiteHolomorphy_smul hInv hU)
    exact finiteHolomorphy_smul hInv (Finset.analyticAt_fun_sum _ fun k _ => hNorm.fun_pow k)
  let M (t : ℂ) := I t * Z t - (I t * X t) * (I t * Y t)
  have hM : AnalyticAt ℂ M g :=
    (hI.fun_mul hZ).sub ((hI.fun_mul hX).fun_mul (hI.fun_mul hY))
  let E := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
  exact ⟨analyticAt_logInsertion_of_inputs hU hX hVac,
    analyticAt_logInsertion_of_inputs hU hY hVac,
    hM.sub ((E.analyticAt _).comp (finiteHolomorphy_read hM scalarPart))⟩

/-- The native Wick step preserves analyticity of all three marked
components under the same divisor and ordinary vacuum guards. -/
private theorem wardAbsorbedWeight_normalizedMarks_analyticAt_of_reads
    (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ) {g : ℂ}
    {x y z : ℂ → Alg (irDim (packet7InitialRadius D) L)}
    (hx : AnalyticAt ℂ x g) (hy : AnalyticAt ℂ y g) (hz : AnalyticAt ℂ z g) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V t := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian t j L
    let W t := (packet7C3WardAbsorbedWeight D t L j (x t, y t, z t)).normalizedMarks
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => read (V t)) g) →
    AnalyticAt ℂ (fun t => nativeStepRatio D t j) g →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    nativeReceivingVacuum D g L j ≠ 0 →
    AnalyticAt ℂ (fun t => (W t).1) g ∧ AnalyticAt ℂ (fun t => (W t).2.1) g ∧
      AnalyticAt ℂ (fun t => (W t).2.2) g := by
  intro c P V W hV hRatio hSmall hVac
  let r (t : ℂ) := nativeStepRatio D t j
  let C (t : ℂ) := P.shellCovariance c L j (r t)
  let O (t : ℂ) := expTrunc (substitute (gmt20NativeShellInput P c L (r t) (V t)))
  let sub (t : ℂ) (X : Alg (irDim c L)) := substitute (rescaleEven (1+r t)⁻¹ X)
  have hd : 1 + r g ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left]
    exact hSmall.trans_lt (by norm_num)
  have hCov (p : ℝ × ℝ) : 1 + r g * (P.irCutoff c j p : ℂ) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (P.irCutoff_mem c j p).1]
    exact (mul_le_mul hSmall (P.irCutoff_mem c j p).2 (P.irCutoff_mem c j p).1
      (by norm_num)).trans_lt (by norm_num)
  have hSub {f : ℂ → Alg (irDim c L)} (hf : AnalyticAt ℂ f g) :
      AnalyticAt ℂ (fun t => sub t (f t)) g :=
    analyticAt_rescaleSubstitute_of_divisor hRatio hd hf
  have hO : AnalyticAt ℂ O g := by
    as_aux_lemma =>
      let E := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
      have hIn := finiteHolomorphy_prepare P c L
        (finiteHolomorphy_of_basis fun u => hV ((basis _).coord u)) hRatio hd
      have hExp := (E.analyticAt _).comp hIn
      unfold O expTrunc
      exact Finset.analyticAt_fun_sum _ fun n _ =>
        finiteHolomorphy_smul (analyticAt_const (v := (n.factorial : ℂ)⁻¹)) (hExp.fun_pow n)
  have hEntry (i : Fin (irDim c L)) : AnalyticAt ℂ (fun t => C t i) g := by
    as_aux_lemma =>
      unfold C GMT20Parameters.shellCovariance absorbedShell
      exact (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add hRatio)).div
        (analyticAt_const.add (hRatio.mul analyticAt_const)) (hCov _))).div_const
  have hWick {f : ℂ → Alg (irDim c L)} (hf : AnalyticAt ℂ f g) :
      AnalyticAt ℂ (fun t => partialWick (C t) (f t)) g := by
    as_aux_lemma =>
      apply finiteHolomorphy_varyingLinear (F := fun t => partialWick (C t)) hf
      intro b
      simp only [partialWick, Module.Basis.constr_basis]
      split_ifs
      · exact finiteHolomorphy_smul (Finset.analyticAt_fun_prod _ fun i _ => hEntry i) analyticAt_const
      · exact analyticAt_const
  let U (t : ℂ) := partialWick (C t) (O t)
  let X (t : ℂ) := partialWick (C t) (O t * sub t (x t))
  let Y (t : ℂ) := partialWick (C t) (O t * sub t (y t))
  let Z (t : ℂ) := partialWick (C t) (O t * (sub t (z t) + sub t (x t) * sub t (y t)))
  have hU : AnalyticAt ℂ U g := hWick hO
  have hX : AnalyticAt ℂ X g := hWick (hO.fun_mul (hSub hx))
  have hY : AnalyticAt ℂ Y g := hWick (hO.fun_mul (hSub hy))
  have hZ : AnalyticAt ℂ Z g := hWick (hO.fun_mul ((hSub hz).add ((hSub hx).fun_mul (hSub hy))))
  change AnalyticAt ℂ (fun t => (Packet7C3MarkedWeight.mk (U t) (X t) (Y t) (Z t)).normalizedMarks.1) g ∧
    AnalyticAt ℂ (fun t => (Packet7C3MarkedWeight.mk (U t) (X t) (Y t) (Z t)).normalizedMarks.2.1) g ∧
    AnalyticAt ℂ (fun t => (Packet7C3MarkedWeight.mk (U t) (X t) (Y t) (Z t)).normalizedMarks.2.2) g
  exact wardNormalizedMarks_analyticAt_of_weight hU hX hY hZ hVac

/-- At a fixed stop only the three normalized UV coordinates, the ordinary
restart and the guarded shell ratios are needed for incoming holomorphy. -/
theorem wardAbsorbedMarks_reads_analyticAt_of_UV_and_ratios
    (D : AdaptedInfraredCutoffData) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ) {g : ℂ} :
    let c := packet7InitialRadius D
    let V t j := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian t j L
    let A t := packet7C3WardAbsorbedMarks D t L ω₁ ω₂ a₁ a₂
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticAt ℂ (fun t => read (V t 0)) g ∧ AnalyticAt ℂ (fun t => read (A t 0).1) g ∧
        AnalyticAt ℂ (fun t => read (A t 0).2.1) g ∧ AnalyticAt ℂ (fun t => read (A t 0).2.2) g) →
    (∀ j < H, AnalyticAt ℂ (fun t => nativeStepRatio D t j) g ∧
      ‖nativeStepRatio D g j‖ ≤ 1/2 ∧ nativeReceivingVacuum D g L j ≠ 0) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticAt ℂ (fun t => read (V t H)) g ∧ AnalyticAt ℂ (fun t => read (A t H).1) g ∧
        AnalyticAt ℂ (fun t => read (A t H).2.1) g ∧ AnalyticAt ℂ (fun t => read (A t H).2.2) g := by
  intro c V A hUV hGuard
  induction H with
  | zero => exact hUV
  | succ j ih =>
    have hj := ih (fun k hk => hGuard k (hk.trans (Nat.lt_succ_self j)))
    obtain ⟨hRatio, hSmall, hVac⟩ := hGuard j (Nat.lt_succ_self j)
    have hOrd := nativePotential_succ_analyticAt_of_receivingVacuum D L j
      (fun l => (hj l).1) hRatio hSmall hVac
    have hSource := wardAbsorbedWeight_normalizedMarks_analyticAt_of_reads D L j
      (finiteHolomorphy_of_basis fun u => (hj ((basis _).coord u)).2.1)
      (finiteHolomorphy_of_basis fun u => (hj ((basis _).coord u)).2.2.1)
      (finiteHolomorphy_of_basis fun u => (hj ((basis _).coord u)).2.2.2)
      (fun l => (hj l).1) hRatio hSmall hVac
    intro l
    exact ⟨hOrd l, finiteHolomorphy_read hSource.1 l, finiteHolomorphy_read hSource.2.1 l,
      finiteHolomorphy_read hSource.2.2 l⟩

end TiltedIsing.Impl.Reference.Packet7R1
