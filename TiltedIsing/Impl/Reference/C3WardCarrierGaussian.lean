-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardNativeAddition
public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
import all TiltedIsing.Impl.Reference.C3WardCovariance
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # Native Gaussian readout on the canonical Ward carrier

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The cutoff masks determine the exact
active Ward carrier. In the original length units both generator
colours acquire the inverse fourth root of the oriented determinant.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The Ward address of a native mode with its own chirality.
A mode whose upper multiplier vanishes has no Ward address. -/
@[expose] noncomputable def packet7C3WardCarrierAddress
    (G : AdaptedInfraredCutoffData) (L : ℝ)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    Option (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode
      (referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N)))) := by
  classical
  let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
  let u := (irEquiv (gmt20NativeUVRadius N) L).symm i
  exact if h : u.1.val ∈ D.modes then
    some (referenceLatticeCarrierFieldModeEquiv D (decide (u.2 = 1), ⟨u.1.val,h⟩))
  else none

/-- Field transport in original length units, restricted to the active
canonical modes. The sign from reversing a density pair is handled in
the observable, with the same colour factor on both fields. -/
@[expose] noncomputable def packet7C3WardCarrierFieldMap
    (G : AdaptedInfraredCutoffData) (L : ℝ)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :=
  let factor : ℂ := (Real.sqrt (packet7C3Parameters G).sqrtDisc : ℂ)⁻¹
  let M i j := if packet7C3WardCarrierAddress G L hB N i = some j then factor else 0
  firstStepGaussianLinearGeneratorMap M M

private theorem wardChirality_injective : Function.Injective (fun ω : ℤˣ => decide (ω = 1)) := by
  intro a b h
  rcases Int.units_eq_one_or a with ha | ha <;>
    rcases Int.units_eq_one_or b with hb | hb <;> simp_all

private theorem wardNativeFullCovariance_eq_cutoff
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    let P := packet7C3Parameters G
    let u := (irEquiv (gmt20NativeUVRadius N) L).symm i
    gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i +
      packet7C3WardRetainedModeCovariance G L u.1.val u.2 =
    (L : ℂ)^2 * (packet7C3UVProfile.cutoff P L N u.1.val : ℂ) /
      P.dispersion u.2 (P.modeMomentum L u.1.val) := by
  intro P u
  rw [retainedModeCovariance_eq_cutoff G L hL]
  simp only [gmt20NativeUVCovariance, u, P, Complex.ofReal_sub, mul_sub, sub_div, sub_add_cancel]

private theorem wardAddress_pullback {m n : ℕ}
    (A : Fin m → Option (Fin n)) (a κ : ℂ) (hκ : κ ≠ 0) (ha : a*a = κ⁻¹)
    (v : Fin n → ℂ) (w : Fin m → ℂ)
    (hinj : ∀ i j p, A i = some p → A j = some p → i = j)
    (hactive : ∀ i p, A i = some p → v p = κ * w i)
    (hinactive : ∀ i, A i = none → w i = 0) :
    let M i p := if A i = some p then a else 0
    (Matrix.of fun i j => ∑ p, ∑ q, M i p * Matrix.diagonal v p q * M j q) =
      Matrix.diagonal w := by
  intro M
  ext i j
  cases hi : A i with
  | none =>
    simp only [M, hi, reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero,
      Matrix.of_apply, Matrix.diagonal_apply, hinactive i hi, ite_self]
  | some p =>
    cases hj : A j with
    | none =>
      have hij : i ≠ j := by
        rintro rfl
        rw [hi] at hj
        contradiction
      simp only [M, hj, reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero,
        Matrix.of_apply, Matrix.diagonal_apply_ne _ hij]
    | some q =>
      simp only [Matrix.of_apply, M, hi, hj, Option.some.injEq, ite_mul, mul_ite,
        zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases hij : i = j
      · subst j
        have hpq := Option.some.inj (hi.symm.trans hj)
        subst q
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hactive i p hi]
        calc
          a * (κ * w i) * a = (a*a) * κ * w i := by ring
          _ = w i := by rw [ha, inv_mul_cancel₀ hκ, one_mul]
      · have hpq : p ≠ q := by
          rintro rfl
          exact hij (hinj i j p hi hj)
        rw [Matrix.diagonal_apply_ne _ hpq, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_mul]

private noncomputable def wardNativeCompleteModeCovariance
    (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℕ)
    (i : Fin (irDim (gmt20NativeUVRadius N) L)) : ℂ :=
  let P := packet7C3Parameters G
  let u := (irEquiv (gmt20NativeUVRadius N) L).symm i
  gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i +
    packet7C3WardRetainedModeCovariance G L u.1.val u.2

private theorem wardCompleteModeCovariance_eq_zero
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : Fin (irDim (gmt20NativeUVRadius N) L))
    (hi : ((irEquiv (gmt20NativeUVRadius N) L).symm i).1.val ∉
      referenceLatticeRetainedModeSet G.shell.referenceLatticeProfile (L • 1) N) :
    wardNativeCompleteModeCovariance G L N i = 0 := by
  let P := packet7C3Parameters G
  let u := (irEquiv (gmt20NativeUVRadius N) L).symm i
  have htop : packet7C3UVProfile.cutoff P L N u.1.val = 0 := by
    by_contra hn
    exact hi ((packet7C3WardActiveMode_mem_irModes G hχ L hL N u.1.val).mpr
      ⟨u.1.property, hn⟩)
  unfold wardNativeCompleteModeCovariance
  rw [wardNativeFullCovariance_eq_cutoff G L hL, htop, Complex.ofReal_zero, mul_zero, zero_div]

private theorem wardCompleteModeCovariance_active
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let u := (irEquiv (gmt20NativeUVRadius N) L).symm i
    ∀ hi : u.1.val ∈ D.modes,
      let n : ReferenceLatticeCarrierMode D := ⟨u.1.val, hi⟩
      D.volume * D.multiplier (decide (u.2 = 1)) n =
        ((packet7C3Parameters G).sqrtDisc : ℂ) * wardNativeCompleteModeCovariance G L N i := by
  intro D u hi n
  let n' : ReferenceLatticeRetainedMode G.shell.referenceLatticeProfile (L • 1) hB N := n
  have hN := ((packet7C3WardActiveMode_mem_irModes G hχ L hL N n'.val).mp n'.property).1
  have hI : irEquiv (gmt20NativeUVRadius N) L (⟨n'.val,hN⟩,u.2) = i :=
    Equiv.apply_symm_apply _ i
  have h := packet7C3WardUV_add_retained_eq_canonicalMode G hχ L hL hB N n' u.2
  dsimp only at h
  rw [hI] at h
  exact h.symm

private theorem wardCarrier_pullback_eq_native
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let a : ℂ := (Real.sqrt P.sqrtDisc : ℂ)⁻¹
    let M i p := if packet7C3WardCarrierAddress G L hB N i = some p then a else 0
    let C := referenceLatticeCarrierFullCovariance D
    (Matrix.of fun i j => ∑ p, ∑ q, M i p * C p q * M j q) =
      Matrix.diagonal (wardNativeCompleteModeCovariance G L N) := by
  classical
  intro P D a M C
  let m := irDim (gmt20NativeUVRadius N) L
  let E := referenceLatticeCarrierFieldModeEquiv D
  let u := (irEquiv (gmt20NativeUVRadius N) L).symm
  let W := wardNativeCompleteModeCovariance G L N
  have ha : a*a = (P.sqrtDisc : ℂ)⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt P.sqrtDisc_pos.le]
  let A := packet7C3WardCarrierAddress G L hB N
  have hA (i : Fin m) :
      A i = if h : (u i).1.val ∈ D.modes then
        some (E (decide ((u i).2 = 1), ⟨(u i).1.val,h⟩)) else none := rfl
  let v p := D.volume * D.multiplier (referenceLatticeCarrierDecode D p).1
    (referenceLatticeCarrierDecode D p).2
  have hAactive (i : Fin m) (p : Fin _) (hi : A i = some p) :
      ∃ hm : (u i).1.val ∈ D.modes, E (decide ((u i).2 = 1), ⟨(u i).1.val,hm⟩) = p := by
    rw [hA i] at hi
    split at hi
    · rename_i hm
      exact ⟨hm, Option.some.inj hi⟩
    · contradiction
  have hinj (i j : Fin m) (p : Fin _) (hi : A i = some p) (hj : A j = some p) : i = j := by
    obtain ⟨hi, hip⟩ := hAactive i p hi
    obtain ⟨hj, hjp⟩ := hAactive j p hj
    apply (irEquiv (gmt20NativeUVRadius N) L).symm.injective
    have he := E.injective (hip.trans hjp.symm)
    exact Prod.ext
      (Subtype.ext (congrArg (fun x : ReferenceLatticeCarrierFieldMode D => x.2.val) he))
      (wardChirality_injective (congrArg (fun x : ReferenceLatticeCarrierFieldMode D => x.1) he))
  have hactive (i : Fin m) (p : Fin _) (hi : A i = some p) : v p = (P.sqrtDisc : ℂ) * W i := by
    obtain ⟨hm, rfl⟩ := hAactive i p hi
    have h := wardCompleteModeCovariance_active G hχ L hL hB N i hm
    simpa only [v, E, referenceLatticeCarrierDecode, Equiv.symm_apply_apply] using h
  have hinactive (i : Fin m) (hi : A i = none) : W i = 0 := by
    apply wardCompleteModeCovariance_eq_zero G hχ L hL N i
    intro hm
    have hmem : (u i).1.val ∈ D.modes := hm
    rw [hA i, dite_eq_left hmem] at hi
    contradiction
  exact wardAddress_pullback A a (P.sqrtDisc : ℂ) (Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne')
    ha v W hinj hactive hinactive

/-- The complete native finite Wick functional is the canonical Ward
Gaussian after the signed polynomial has been transported to the
active mode carrier. This holds for every finite exterior polynomial,
including the four tested scalar moments. -/
theorem packet7C3WardCarrierGaussian_eq_native
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (X : Algebra (irDim (gmt20NativeUVRadius N) L)) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)
    gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D) (F X) =
      gaussianCovarianceFunctional (Matrix.diagonal fun i =>
        let u := (irEquiv (gmt20NativeUVRadius N) L).symm i
        gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i +
          packet7C3WardRetainedModeCovariance G L u.1.val u.2) X := by
  intro P D F
  let a : ℂ := (Real.sqrt P.sqrtDisc : ℂ)⁻¹
  let M i p := if packet7C3WardCarrierAddress G L hB N i = some p then a else 0
  let C := referenceLatticeCarrierFullCovariance D
  have h := LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C M M) X
  rw [wardCarrier_pullback_eq_native G hχ L hL hB N] at h
  exact h

end TiltedIsing.Impl.Reference
