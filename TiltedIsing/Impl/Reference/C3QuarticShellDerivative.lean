-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import all Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # First coupling derivative of the finite C.3 shell -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters

/-- The derivative of a finite exterior polynomial, tested against each
linear readout. This uses the native exterior algebra operations throughout. -/
private def ShellDerivative {m : ℕ} (X : ℂ → Alg m) (A : Alg m) : Prop :=
  ∀ l : Alg m →ₗ[ℂ] ℂ, HasDerivAt (fun g => l (X g)) (l A) 0

private theorem ShellDerivative.sub {m : ℕ} {X Y : ℂ → Alg m} {A B : Alg m}
    (hX : ShellDerivative X A) (hY : ShellDerivative Y B) :
    ShellDerivative (fun g => X g - Y g) (A - B) := by
  intro l
  rw [map_sub]
  exact ((hX l).sub (hY l)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun g => l.map_sub (X g) (Y g))

private theorem ShellDerivative.smul {m : ℕ} {X : ℂ → Alg m} {A : Alg m}
    {z : ℂ → ℂ} {a : ℂ} (hz : HasDerivAt z a 0) (hX : ShellDerivative X A) :
    ShellDerivative (fun g => z g • X g) (a • X 0 + z 0 • A) := by
  intro l
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact (hz.mul (hX l)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun g => by simp only [map_smul, smul_eq_mul]; rfl)

private theorem ShellDerivative.const {m : ℕ} (A : Alg m) :
    ShellDerivative (fun _ => A) 0 := by
  intro l
  simpa only [map_zero] using hasDerivAt_const (0 : ℂ) (l A)

private theorem ShellDerivative.varyingLinear {m : ℕ} {X : ℂ → Alg m} {A : Alg m}
    (hX : ShellDerivative X A) (hX₀ : X 0 = 0)
    (T : ℂ → Alg m →ₗ[ℂ] Alg m)
    (hT : ∀ (S : Finset (Fin (4*m))) (l : Alg m →ₗ[ℂ] ℂ), DifferentiableAt ℂ (fun g => l (T g (basis m S))) 0) :
    ShellDerivative (fun g => T g (X g)) (T 0 A) := by
  intro l
  have hterm (S : Finset (Fin (4*m))) :
      HasDerivAt (fun g => (basis m).coord S (X g) * l (T g (basis m S)))
        ((basis m).coord S A * l (T 0 (basis m S))) 0 := by
    have h := (hX ((basis m).coord S)).mul (hT S l).hasDerivAt
    rw [hX₀, map_zero, zero_mul, add_zero] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hrepr (g : ℂ) (U : Alg m) :
      (∑ S, (basis m).coord S U * l (T g (basis m S))) = l (T g U) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, Module.Basis.coord_apply,
      Module.Basis.sum_repr]
  simpa only [hrepr] using HasDerivAt.fun_sum (u := Finset.univ) (fun S _ => hterm S)

private theorem ShellDerivative.mul {m : ℕ} {X Y : ℂ → Alg m} {A B : Alg m}
    (hX : ShellDerivative X A) (hY : ShellDerivative Y B) :
    ShellDerivative (fun g => X g * Y g) (A * Y 0 + X 0 * B) := by
  intro l
  let b := basis m
  have hexpand (U V : Alg m) :
      l (U * V) = ∑ S, ∑ T, (b.coord S U * b.coord T V) * l (b S * b T) := by
    calc
      _ = ∑ S, b.coord S U * l (b S * V) := by
        conv_lhs => rw [← b.sum_repr U]
        simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
          Module.Basis.coord_apply]
      _ = _ := by
        refine Finset.sum_congr rfl fun S _ => ?_
        conv_lhs => rw [← b.sum_repr V]
        simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul,
          Module.Basis.coord_apply, mul_assoc]
  have hterm (S T : Finset (Fin (4*m))) :=
    (((hX (b.coord S)).mul (hY (b.coord T))).mul_const (l (b S * b T)))
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun S _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun T _ => hterm S T
  have hd : l (A * Y 0 + X 0 * B) =
      ∑ S, ∑ T, ((b.coord S A * b.coord T (Y 0) + b.coord S (X 0) * b.coord T B) *
        l (b S * b T)) := by
    rw [map_add, hexpand A (Y 0), hexpand (X 0) B]
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hd]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g => hexpand (X g) (Y g))

private theorem ShellDerivative.pow_at_zero {m : ℕ} {X : ℂ → Alg m} {A : Alg m}
    (hX : ShellDerivative X A) (hX₀ : X 0 = 0) (k : ℕ) :
    ShellDerivative (fun g => X g ^ k) (if k = 1 then A else 0) := by
  cases k with
  | zero => simpa only [pow_zero, Nat.zero_ne_one, ite_false] using ShellDerivative.const (1 : Alg m)
  | succ k =>
    cases k with
    | zero => simpa only [zero_add, pow_one, ite_true] using hX
    | succ k =>
      have h := (ShellDerivative.pow_at_zero hX hX₀ (k+1)).mul hX
      simpa [pow_succ (X _) (k+1), hX₀, zero_pow (Nat.succ_ne_zero k)] using h

private theorem ShellDerivative.exp {m : ℕ} {X : ℂ → Alg m} {A : Alg m}
    (hX : ShellDerivative X A) (hX₀ : X 0 = 0) :
    ShellDerivative (fun g => expTrunc (X g)) A := by
  intro l
  let N := 4*m+2
  have h := HasDerivAt.fun_sum (u := Finset.range N) fun k _ =>
    (((ShellDerivative.pow_at_zero hX hX₀ k) l).const_mul ((k.factorial : ℂ)⁻¹))
  have hcoef : (∑ k ∈ Finset.range N,
      ((k.factorial : ℂ)⁻¹) * l (if k = 1 then A else 0)) = l A := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by dsimp [N]; omega))]
    · simp
    · intro k _ hk
      simp [hk]
  simpa only [expTrunc, map_sum, map_smul, smul_eq_mul, hcoef] using h

private theorem ShellDerivative.log {m : ℕ} {Y : ℂ → Alg m} {A : Alg m}
    (hY : ShellDerivative Y A) (hY₀ : Y 0 = 1) :
    ShellDerivative (fun g => logNormalized (Y g)) (A - scalarPart A • (1 : Alg m)) := by
  let X g := (scalarPart (Y g))⁻¹ • Y g - 1
  have hX₀ : X 0 = 0 := by simp [X, hY₀, scalarPart_one]
  have hscalar : scalarPart (Y 0) ≠ 0 := by simp [hY₀, scalarPart_one]
  let B := A - scalarPart A • (1 : Alg m)
  have hX : ShellDerivative X B := by
    have h := (ShellDerivative.smul ((hY scalarPart).inv hscalar) hY).sub (ShellDerivative.const 1)
    simpa [X, B, hY₀, scalarPart_one, sub_eq_add_neg, add_comm] using h
  intro l
  let N := 4*m+2
  have h := HasDerivAt.fun_sum (u := Finset.range N) fun k _ =>
    (((ShellDerivative.pow_at_zero hX hX₀ (k+1)) l).const_mul ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)))
  have hcoef : (∑ k ∈ Finset.range N, ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)) *
      l (if k+1 = 1 then B else 0)) = l B := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by dsimp [N]; omega))]
    · simp
    · intro k _ hk
      simp [hk]
  simpa only [logNormalized, X, map_sum, map_smul, smul_eq_mul, hcoef] using h

private theorem ShellDerivative.wick {m : ℕ}
    {X : ℂ → Alg m} {A : Alg m} {C : ℂ → Fin m → ℂ}
    (hX : ShellDerivative X A) (hX₀ : X 0 = 1)
    (hC : ∀ i, DifferentiableAt ℂ (fun g => C g i) 0) :
    ShellDerivative (fun g => partialWick (C g) (X g)) (partialWick (C 0) A) := by
  have h := ShellDerivative.varyingLinear (hX.sub (ShellDerivative.const 1))
    (show X 0 - 1 = 0 by rw [hX₀, sub_self]) (fun g => partialWick (C g)) (fun S l => by
      simp only [partialWick, Module.Basis.constr_basis]
      split_ifs
      · simp only [map_smul, smul_eq_mul]
        exact (DifferentiableAt.fun_finsetProd fun i _ => hC i).mul_const _
      · exact differentiableAt_const _)
  intro l
  have hl := (h l).add_const (l 1)
  simp only [sub_zero, map_sub, partialWick_one, sub_add_cancel] at hl
  exact hl

private theorem ShellDerivative.prepared (P : GMT20Parameters) (c L : ℝ)
    {V : ℂ → Alg (irDim c L)} {A : Alg (irDim c L)} {z : ℂ → ℂ} {η : ℂ}
    (hV : ShellDerivative V A) (hV₀ : V 0 = 0) (hz : HasDerivAt z η 0) (hz₀ : z 0 = 0) :
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (Complex.I * P.sqrtDisc, -((w : ℤ) : ℂ) * P.sqrtDisc))
    ShellDerivative (fun g => gmt20NativeShellInput P c L (z g) (V g)) (A - η • K) := by
  intro K
  have hkinetic (a : ℂ) : localQuadratic c L (fun _ => 0) (fun w =>
      (a * Complex.I * P.sqrtDisc, -a * ((w : ℤ) : ℂ) * P.sqrtDisc)) = a • K := by
    simp only [K, localQuadratic, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    ring
  let U g := V g - z g • K
  have hU : ShellDerivative U (A - η • K) := by
    have h := (show ShellDerivative V A from hV).sub (ShellDerivative.smul hz (ShellDerivative.const K))
    simpa only [U, smul_zero, add_zero] using h
  have hU₀ : U 0 = 0 := by simp [U, hV₀, hz₀]
  have hdiv : 1 + z 0 ≠ 0 := by simp [hz₀]
  have hrescale : rescaleEven (m := irDim c L) (1 + z 0)⁻¹ = LinearMap.id := by
    apply (basis _).ext
    intro S
    simp only [rescaleEven, Module.Basis.constr_basis, hz₀, add_zero, inv_one, one_pow,
      one_smul, LinearMap.id_apply]
  have hIn := ShellDerivative.varyingLinear hU hU₀ (fun g => rescaleEven (1 + z g)⁻¹) (fun S f => by
    simp only [rescaleEven, Module.Basis.constr_basis, map_smul, smul_eq_mul]
    exact (((hz.const_add 1).inv hdiv).pow _).differentiableAt.mul_const _)
  rw [hrescale, LinearMap.id_apply] at hIn
  intro l
  simpa only [gmt20NativeShellInput, hkinetic, U] using hIn l

private theorem shellCovariance_differentiableAt_zero (P : GMT20Parameters) (c L : ℝ)
    (j : ℕ) {z : ℂ → ℂ} {η : ℂ} (hz : HasDerivAt z η 0) (hz₀ : z 0 = 0)
    (i : Fin (irDim c L)) : DifferentiableAt ℂ (fun g => P.shellCovariance c L j (z g) i) 0 := by
  unfold GMT20Parameters.shellCovariance absorbedShell
  have hden (q : ℝ × ℝ) : 1 + z 0 * (P.irCutoff c j q : ℂ) ≠ 0 := by simp [hz₀]
  exact (((((hz.const_add 1).const_mul _).div ((hz.mul_const _).const_add 1)
    (hden _)).const_mul _).div_const _).differentiableAt

private theorem ShellDerivative.gaussianLog {m : ℕ}
    {X : ℂ → Alg m} {A : Alg m} {C : ℂ → Fin m → ℂ}
    (hX : ShellDerivative X A) (hX₀ : X 0 = 0)
    (hC : ∀ i, DifferentiableAt ℂ (fun g => C g i) 0) :
    let B := partialWick (C 0) A
    ShellDerivative (fun g => logNormalized (partialWick (C g) (expTrunc (X g))))
      (B - scalarPart B • (1 : Alg m)) := by
  have hExp₀ : expTrunc (X 0) = 1 := by rw [hX₀, expTrunc_zero]
  have hW := (hX.exp hX₀).wick hExp₀ hC
  exact hW.log (by rw [hExp₀, partialWick_one])

/-- First coupling derivative of the finite centered step. The free covariance
acts on the incoming derivative and the differentiated kinetic subtraction. -/
theorem packet7C3Shell_log_hasDerivAt_of_input
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    {V : ℂ → Alg (irDim c L)} {A : Alg (irDim c L)} {z : ℂ → ℂ} {η : ℂ}
    (hV : ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g => l (V g)) (l A) 0)
    (hV₀ : V 0 = 0) (hz : HasDerivAt z η 0) (hz₀ : z 0 = 0)
    (l : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (Complex.I * P.sqrtDisc, -((w : ℤ) : ℂ) * P.sqrtDisc))
    let B := partialWick (P.shellCovariance c L j 0) (substitute (A - η • K))
    HasDerivAt (fun g => l (logNormalized (partialWick (P.shellCovariance c L j (z g))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z g) (V g)))))))
      (l (B - scalarPart B • (1 : Alg (irDim c L)))) 0 := by
  intro K B
  let F := (substitute (m := irDim c L)).toLinearMap
  let X g := F (gmt20NativeShellInput P c L (z g) (V g))
  have hIn := ShellDerivative.prepared P c L hV hV₀ hz hz₀
  have hX : ShellDerivative X (F (A - η • K)) := fun f => hIn (f.comp F)
  have hK₀ : localQuadratic c L (fun _ => 0) (fun _ => (0, 0)) = 0 := by
    unfold localQuadratic
    simp
  have hX₀ : X 0 = 0 := by
    simp only [X, gmt20NativeShellInput, hz₀, hV₀, zero_mul, neg_zero, hK₀, sub_zero, map_zero]
  have h := ShellDerivative.gaussianLog hX hX₀ (shellCovariance_differentiableAt_zero P c L j hz hz₀)
  simpa only [hz₀, B, X, F, AlgHom.toLinearMap_apply] using h l

end TiltedIsing.Impl.Reference
