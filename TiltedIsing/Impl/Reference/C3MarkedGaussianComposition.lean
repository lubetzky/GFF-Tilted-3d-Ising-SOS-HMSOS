-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Composition of finite normalized two-source Gaussian steps -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TwoBlock

private theorem marked_geom_inverse {m : ℕ} (W : Alg m) (hW : scalarPart W ≠ 0) :
    let s := scalarPart W
    let I := s⁻¹ • ∑ k ∈ Finset.range (4*m+1), (1 - s⁻¹ • W)^k
    W * I = 1 := by
  intro s I
  let u : Alg m := 1 - s⁻¹ • W
  have hu : scalarPart u = 0 := by simp [u, s, scalarPart_one, hW]
  have hp : u^(4*m+1) = 0 := pow_eq_zero_of_scalarPart_eq_zero_of_le hu le_rfl
  change W * (s⁻¹ • ∑ k ∈ Finset.range (4*m+1), u^k) = 1
  rw [Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc,
    show s⁻¹ • W = 1 - u by dsimp [u]; abel, mul_neg_geom_sum, hp, sub_zero]

private theorem scalar_ratio_add {a b s : ℂ} (hs : s ≠ 0) :
    (a + b*s) / s = a/s + b := by
  rw [add_div, mul_div_cancel_right₀ _ hs]

private theorem scalar_mixed_ratio {a b c s l r t : ℂ} (hs : s ≠ 0) :
    (c + r*a + l*b + (t+l*r)*s) / s -
        ((a+l*s)/s) * ((b+r*s)/s) =
      t + (c/s - (a/s)*(b/s)) := by
  rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hs,
    scalar_ratio_add hs, scalar_ratio_add hs, mul_div_assoc, mul_div_assoc]
  ring

private theorem add_source_scalars {A : Type*} [Ring A] [Algebra ℂ A]
    (a b c : A) (l r t : ℂ) :
    (c + t • 1) + (a + l • 1) * (b + r • 1) =
      (c + a*b) + r • a + l • b + (t+l*r) • (1 : A) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    mul_one, one_mul, smul_add, smul_smul, add_smul, mul_comm r l]
  abel

/-- Normalizing a retained Gaussian weight and then integrating its
normalized action adds the removed UV mixed scalar to the terminal
mixed scalar. The first and second source scalar factors are kept
through the multiplication and cancel from the connected subtraction. -/
theorem packet7C3MixedLog_eq_weightScalar_add_integrateNormalized {m : ℕ}
    (cov : Fin m → ℂ) (W : Packet7C3MarkedWeight m) (hW : scalarPart W.ordinary ≠ 0)
    (hT : scalarPart (packet7C3IntegrateMarks cov (logNormalized W.ordinary)
      W.normalizedMarks).ordinary ≠ 0) :
    let E := (partialWick cov).comp (substitute (m := m)).toLinearMap
    let U : Packet7C3MarkedWeight m := ⟨E W.ordinary, E W.left, E W.right, E W.mixed⟩
    scalarPart U.mixedLog = scalarPart W.mixedLog +
      scalarPart (packet7C3IntegrateMarks cov (logNormalized W.ordinary) W.normalizedMarks).mixedLog := by
  intro E U
  let s := scalarPart W.ordinary
  let I := s⁻¹ • ∑ k ∈ Finset.range (4*m+1), (1-s⁻¹ • W.ordinary)^k
  let L := I * W.left
  let R := I * W.right
  let C := W.mixedLog
  let l := scalarPart L
  let r := scalarPart R
  let t := scalarPart C
  let A := W.normalizedMarks
  let X := expTrunc (logNormalized W.ordinary)
  let T := packet7C3IntegrateMarks cov (logNormalized W.ordinary) A
  have hI : W.ordinary * I = 1 := marked_geom_inverse W.ordinary hW
  have hX : s • X = W.ordinary := by
    rw [show X = s⁻¹ • W.ordinary from expTrunc_logNormalized hW, smul_smul, mul_inv_cancel₀ hW, one_smul]
  have hL : L = A.1 + l • (1 : Alg m) := by
    simp only [A, Packet7C3MarkedWeight.normalizedMarks, gmt20NativeLogInsertion, L, I, s, l,
      Algebra.algebraMap_eq_smul_one]
    abel
  have hR : R = A.2.1 + r • (1 : Alg m) := by
    simp only [A, Packet7C3MarkedWeight.normalizedMarks, gmt20NativeLogInsertion, R, I, s, r,
      Algebra.algebraMap_eq_smul_one]
    abel
  have hC : C = A.2.2 + t • (1 : Alg m) := by
    simp only [A, Packet7C3MarkedWeight.normalizedMarks, C, t, Algebra.algebraMap_eq_smul_one]
    abel
  have hleft : W.left = W.ordinary * L := by
    change W.left = W.ordinary * (I * W.left)
    rw [← mul_assoc, hI, one_mul]
  have hright : W.right = W.ordinary * R := by
    change W.right = W.ordinary * (I * W.right)
    rw [← mul_assoc, hI, one_mul]
  have hmixed : W.mixed = W.ordinary * (C + L*R) := by
    change W.mixed = W.ordinary * (I * W.mixed - L*R + L*R)
    rw [sub_add_cancel, ← mul_assoc, hI, one_mul]
  have hsub : substitute X = expTrunc (substitute (logNormalized W.ordinary)) := by
    simp only [X, expTrunc, map_sum, map_smul, map_pow]
  have hread :
      T = ⟨E X, E (X*A.1), E (X*A.2.1), E (X*(A.2.2 + A.1*A.2.1))⟩ := by
    simp only [T, E, packet7C3IntegrateMarks, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_mul, map_add, hsub]
  have hprod : C + L*R =
      (A.2.2 + A.1*A.2.1) + r • A.1 + l • A.2.1 + (t+l*r) • (1 : Alg m) := by
    rw [hC, hL, hR]
    exact add_source_scalars _ _ _ _ _ _
  have h₀ : U.ordinary = s • T.ordinary := by
    change E W.ordinary = _
    rw [← hX, map_smul, hread]
  have h₁ : U.left = s • (T.left + l • T.ordinary) := by
    change E W.left = _
    rw [hleft, ← hX, hL, hread]
    rw [Algebra.smul_mul_assoc, map_smul]
    simp only [mul_add, Algebra.mul_smul_comm, mul_one, map_smul, map_add]
  have h₂ : U.right = s • (T.right + r • T.ordinary) := by
    change E W.right = _
    rw [hright, ← hX, hR, hread]
    rw [Algebra.smul_mul_assoc, map_smul]
    simp only [mul_add, Algebra.mul_smul_comm, mul_one, map_smul, map_add]
  have h₁₂ : U.mixed = s • (T.mixed + r • T.left + l • T.right + (t+l*r) • T.ordinary) := by
    change E W.mixed = _
    rw [hmixed, ← hX, hprod, hread]
    rw [Algebra.smul_mul_assoc, map_smul]
    simp only [mul_add, Algebra.mul_smul_comm, mul_one, map_smul, map_add]
  have hs₀ : scalarPart U.ordinary ≠ 0 := by
    rw [h₀, map_smul, smul_eq_mul]
    exact mul_ne_zero hW hT
  rw [U.scalarPart_mixedLog hs₀, T.scalarPart_mixedLog hT, h₀, h₁, h₂, h₁₂]
  have hs : s ≠ 0 := hW
  simp only [map_smul, map_add, smul_eq_mul, mul_div_mul_left _ _ hs]
  exact scalar_mixed_ratio hT

/-- The actual UV marked weight gives the scale-zero split on the
retained carrier. The second term is the finite precursor of the
annular terminal readout. -/
theorem packet7C3FiniteZeroStop_split_of_guards
    (G : TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ)
    (w : ℤˣ) (x : ℝ × ℝ) :
    let W := packet7C3UVMarkedWeight G g L N w x
    let cov := packet7C3RetainedCovariance G L 0
    let E := (partialWick cov).comp substitute.toLinearMap
    let U : Packet7C3MarkedWeight _ := ⟨E W.ordinary, E W.left, E W.right, E W.mixed⟩
    let T := packet7C3IntegrateMarks cov (logNormalized W.ordinary) W.normalizedMarks
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
      scalarPart U.mixedLog = packet7C3UVScalar G g L N w x + scalarPart T.mixedLog := by
  intro W cov E U T hW hT
  exact packet7C3MixedLog_eq_weightScalar_add_integrateNormalized cov W hW hT

end TiltedIsing.Impl.Reference
