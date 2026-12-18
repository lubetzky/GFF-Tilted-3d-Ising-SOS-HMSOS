-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCovarianceReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredReadout
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Centered readout from the ordinary covariance pencil

The centered scalar insertion is a derivative of the ordinary outgoing
normalized logarithm. This permits a bound and a signed plane limit by
estimating the ordinary shell with one varied covariance (the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

noncomputable local instance responseFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance responseRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance responseAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance responseAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance responseContinuousSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  (IsBoundedSMul.of_norm_smul_le (responseAlgebra m).norm_smul_le).continuousSMul

private theorem hasDerivAt_commuting_pow_succ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f : ℂ → A} {a : A} {t : ℂ} (hf : HasDerivAt f a t)
    (hc : Commute (f t) a) (k : ℕ) :
    HasDerivAt (fun z => f z ^ (k + 1)) (((k + 1 : ℕ) : ℂ) • (f t ^ k * a)) t := by
  have hp := hf.fun_pow' (k + 1)
  have he (i : ℕ) (hi : i ∈ range (k + 1)) :
      f t ^ ((k + 1).pred - i) * a * f t ^ i = f t ^ k * a := by
    rw [mul_assoc, (hc.symm.pow_right i).eq, ← mul_assoc, ← pow_add]
    congr 2
    simp only [Nat.pred_succ]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))
  have hsum : (∑ i ∈ range (k + 1), f t ^ ((k + 1).pred - i) * a * f t ^ i) =
      (((k + 1 : ℕ) : ℂ) • (f t ^ k * a)) := by
    calc
      _ = ∑ _ ∈ range (k + 1), f t ^ k * a := Finset.sum_congr rfl he
      _ = _ := by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  exact hp.congr_deriv hsum

private theorem hasDerivAt_normalizedWickLog {m : ℕ}
    {W : ℂ → Alg m} {dW : Alg m} {t : ℂ} (hW : HasDerivAt W dW t)
    (hv : scalarPart (W t) ≠ 0) (hc : Commute (W t) dW) :
    HasDerivAt (fun u => logNormalized (W u)) (gmt20NativeLogInsertion (W t) dW) t := by
  let s (u : ℂ) := scalarPart (W u)
  let a := scalarPart dW
  let U (u : ℂ) := (s u)⁻¹ • W u - 1
  let dU := (s t)⁻¹ • dW - (a / (s t) ^ 2) • W t
  let S := (scalarPart (m := m)).toContinuousLinearMap
  have hs : HasDerivAt s a t := S.hasFDerivAt.comp_hasDerivAt t hW
  have hU : HasDerivAt U dU t := by
    let aMap := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
    have hp := aMap.hasFDerivAt.comp_hasDerivAt t (hs.inv hv)
    have h := (hp.mul hW).sub_const (1 : Alg m)
    have he : (s t)⁻¹ • dW - (a / (s t) ^ 2) • W t =
        algebraMap ℂ (Alg m) (s t)⁻¹ * dW + algebraMap ℂ (Alg m) (-a / (s t)^2) * W t := by
      rw [← Algebra.smul_def, ← Algebra.smul_def, neg_div, neg_smul, sub_eq_add_neg]
    change HasDerivAt (fun u => algebraMap ℂ (Alg m) (s u)⁻¹ * W u - 1) dU t
    change HasDerivAt _ ((s t)⁻¹ • dW - (a / (s t)^2) • W t) t
    rw [he]
    exact h.congr_deriv (add_comm _ _)
  have hcomm : Commute (U t) dU :=
    (((hc.smul_left (s t)⁻¹).smul_right (s t)⁻¹).sub_right
      ((Commute.refl (W t)).smul_left (s t)⁻¹ |>.smul_right (a / (s t)^2))).sub_left
        (Commute.one_left _)
  have hterms (k : ℕ) :
      HasDerivAt (fun u => ((-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)) • U u ^ (k+1))
        ((-U t)^k * dU) t := by
    let a := (-1 : ℂ)^k / ((k+1 : ℕ) : ℂ)
    have h := (hasDerivAt_commuting_pow_succ hU hcomm k).const_mul (algebraMap ℂ (Alg m) a)
    change HasDerivAt (fun u => algebraMap ℂ (Alg m) a * U u ^ (k+1)) _ t
    have he : algebraMap ℂ (Alg m) a * (((k+1 : ℕ) : ℂ) • (U t ^ k * dU)) =
        (-U t)^k * dU := by
      rw [← Algebra.smul_def, smul_smul]
      dsimp [a]
      have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [div_mul_cancel₀ _ hk, show -U t = (-1 : ℂ) • U t by simp,
        smul_pow, smul_mul_assoc]
    exact h.congr_deriv he
  have hlog := HasDerivAt.fun_sum (u := range (4 * m + 2)) (fun k _ => hterms k)
  have hscalar : scalarPart (U t) = 0 := by simp [U, s, hv, scalarPart_one]
  let T := ∑ k ∈ range (4 * m + 1), (-U t)^k
  let I := inverseWeight (W t)
  have hI : I = (s t)⁻¹ • T := by
    simp only [I, inverseWeight, T, U, s, neg_sub]
  have hIW : I * W t = 1 := inverseWeight_mul hv
  have hTdU : T * dU = I * dW - (a / s t) • (1 : Alg m) := by
    have hTW : T * W t = s t • (1 : Alg m) := by
      calc
        T * W t = (s t) • (I * W t) := by
          rw [hI, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hv, one_smul]
        _ = _ := by rw [hIW]
    dsimp only [dU]
    rw [mul_sub, mul_smul_comm, mul_smul_comm, hTW, hI, smul_mul_assoc, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hv]
  have hIs : scalarPart I = (s t)⁻¹ := by
    have h := congrArg scalarPart hIW
    rw [scalarPart_mul, scalarPart_one] at h
    exact (eq_div_iff hv).2 h |>.trans (one_div _)
  have hexact : gmt20NativeLogInsertion (W t) dW = T * dU := by
    rw [hTdU]
    change I * dW - algebraMap ℂ (Alg m) (scalarPart (I * dW)) = _
    rw [scalarPart_mul, hIs, Algebra.algebraMap_eq_smul_one, div_eq_mul_inv, mul_comm a]
  have hT : (∑ k ∈ range (4 * m + 2), (-U t)^k * dU) = T * dU := by
    rw [← Finset.sum_mul, Finset.sum_range_succ]
    have hnil : (-U t)^(4*m+1) = 0 := pow_eq_zero_of_scalarPart_eq_zero (by simp [hscalar])
    rw [hnil, add_zero]
  rw [hexact]
  exact hlog.congr_deriv hT

private theorem hasDerivAt_wickPencil {m : ℕ} (cov direction : Fin m → ℂ)
    (U : Alg m) :
    HasDerivAt (fun t : ℂ => partialWick (fun a => cov a * (1 + t * direction a)) U)
      (∑ a, direction a •
        (partialWick cov U - partialWick (Function.update cov a 0) U)) 0 := by
  let W (t : ℂ) := partialWick (fun a => cov a * (1 + t * direction a)) U
  let dW := ∑ a, direction a •
        (partialWick cov U - partialWick (Function.update cov a 0) U)
  change HasDerivAt W dW 0
  have h (S : Finset (Fin (4*m))) :
      HasDerivAt (fun t => (basis m).coord S (W t)) ((basis m).coord S dW) 0 := by
    simpa only [W, dW, map_sum, map_smul, smul_eq_mul] using
      hasDerivAt_partialWick_covarianceScale cov direction U ((basis m).coord S)
  have hcoord (S : Finset (Fin (4*m))) :
      HasDerivAt (fun t => (basis m).coord S (W t) • basis m S)
        ((basis m).coord S dW • basis m S) 0 := by
    let E := ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (basis m S)).toContinuousLinearMap
    exact E.hasFDerivAt.comp_hasDerivAt 0 (h S)
  have hf : (fun t => ∑ S, (basis m).coord S (W t) • basis m S) = W :=
    funext fun t => (basis m).sum_repr (W t)
  have hd : (∑ S, (basis m).coord S dW • basis m S) = dW := (basis m).sum_repr dW
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Finset (Fin (4*m)))))
    (fun S _ => hcoord S)
  exact (hsum.congr_deriv hd).congr_of_eventuallyEq (Eventually.of_forall (congrFun hf.symm))

/-- Relative diagonal variation of the native shell in the centered
density direction. The cutoff and the finite probe phase belong to the
same momenta used in the signed mode insertion. -/
@[expose] noncomputable def nativeCenteredCovarianceDirection
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (a : Fin (irDim (packet7InitialRadius D) L)) : ℂ :=
  let c := packet7InitialRadius D
  let phase (n : ℤ × ℤ) := sourceBilinearPhase (adaptedMode L n) (adaptedMode L n) x
  ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * ((2 : ℝ)^j)⁻¹),
    if hn : n ∈ irModes c L then
      if a = irEquiv c L (⟨n, hn⟩, w) then
        (phase n - phase (0, 0)) *
          (packet7C3Parameters D).shellMultiplier c j (nativeStepRatio D g j) w (adaptedMode L n)
      else 0
    else 0

/-- The ordinary Wick weight under the centered variation of one shell.
The ordinary input is held fixed throughout the variation. -/
@[expose] noncomputable def nativeCenteredOrdinaryWeight
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℂ) : Alg (irDim (packet7InitialRadius D) L) :=
  let C := nativeReceivingCovariance D g L j
  let η := nativeCenteredCovarianceDirection D g w L j x
  partialWick (fun a => C a * (1 + t * η a)) (nativeReceivingWeight D g L j)

/-- The outgoing ordinary coefficient with the centered covariance
perturbation at this shell only. The incoming action and the two kinetic
divisors are those of the unperturbed native run. -/
@[expose] noncomputable def nativeCenteredOrdinaryReadout
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℂ) : ℂ :=
  nativeOutgoingProbe D g w L (j + 1)
    (logNormalized (nativeCenteredOrdinaryWeight D g w L j x t))

/-- The centered covariance pencil has the same native volume factor.
The change to the Fourier multiplier is supported in the inserted
chirality and is the signed square of the dressed shell multiplier. -/
theorem nativeCenteredCovariancePencil_eq_multiplier
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w v : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius D) L) :
    let c := packet7InitialRadius D
    let a := irEquiv c L (⟨n, hn⟩, v)
    let p := adaptedMode L n
    let p₀ := adaptedMode L (0, 0)
    let G := (packet7C3Parameters D).shellMultiplier c j (nativeStepRatio D g j) v p
    let φ := sourceBilinearPhase p p x - sourceBilinearPhase p₀ p₀ x
    nativeReceivingCovariance D g L j a * (1 + τ * nativeCenteredCovarianceDirection D g w L j x a) =
      (L : ℂ)^2 * (G + τ * (if v = w then G^2 * φ else 0)) := by
  classical
  intro c a p p₀ G φ
  have hc : 0 < c := packet7Radius_pos D
  have hC : nativeReceivingCovariance D g L j a = (L : ℂ)^2 * G := by
    simp only [a, G, p, nativeReceivingCovariance, GMT20Parameters.shellCovariance,
      Equiv.symm_apply_apply, GMT20Parameters.shellMultiplier, modeMomentum, mul_div_assoc, c]
  rw [hC]
  by_cases hp : planeNorm p < c * ((2 : ℝ)^j)⁻¹
  · have hns : n ∈ (irModes c L).filter (fun m => planeNorm (adaptedMode L m) < c * ((2 : ℝ)^j)⁻¹) :=
      mem_filter.mpr ⟨hn, hp⟩
    have hη : nativeCenteredCovarianceDirection D g w L j x a = if v = w then φ * G else 0 := by
      unfold nativeCenteredCovarianceDirection
      rw [Finset.sum_eq_single n]
      · simp only [dite_eq_left hn]
        by_cases hv : v = w
        · subst v
          simp [a, G, p, p₀, φ, c]
        · have ha : a ≠ irEquiv c L (⟨n, hn⟩, w) := fun e =>
            hv (congrArg Prod.snd ((irEquiv c L).injective e))
          simp only [c] at ha
          rw [ite_eq_right ha, ite_eq_right hv]
      · intro k hk hkn
        have hki := (mem_filter.mp hk).1
        rw [dite_eq_left hki]
        apply ite_eq_right
        intro e
        have he := congrArg (fun b => b.1.val) ((irEquiv c L).injective e)
        exact hkn he.symm
      · exact fun h => (h hns).elim
    rw [hη]
    by_cases hv : v = w <;> simp only [hv, ite_true, ite_false] <;> ring
  · have hp' : c ≤ planeNorm ((2 : ℝ)^j • p) := by
      rw [planeNorm_smul, abs_of_pos (by positivity : (0 : ℝ) < 2^j), mul_comm,
        ← div_le_iff₀ (by positivity : (0 : ℝ) < 2^j)]
      exact (div_eq_mul_inv _ _).trans_le (le_of_not_gt hp)
    have hG : G = 0 := by
      dsimp [G]
      rw [GMT20Parameters.shellMultiplier_scale,
        GMT20Parameters.shellMultiplier_eq_zero_of_le _ c hc _ _ _ hp', mul_zero]
    simp [hG]

private theorem nativeCenteredOrdinaryWeight_zero (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    nativeCenteredOrdinaryWeight D g w L j x 0 =
      partialWick (nativeReceivingCovariance D g L j) (nativeReceivingWeight D g L j) := by
  simp [nativeCenteredOrdinaryWeight]

private theorem nativeReceivingWeight_parity (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    parityMap _ (nativeReceivingWeight D g L j) = nativeReceivingWeight D g L j := by
  apply parityMap_expTrunc
  exact parityMap_nativeShellExponent _ _ _ _ (parityMap_gmt20NativePotential _ _ _ _ _ _ _)

private theorem hasDerivAt_read_logNormalized_of_fixedResponse {m : ℕ}
    {W : ℂ → Alg m} {dW : Alg m} {t a : ℂ} (R : Alg m →ₗ[ℂ] ℂ)
    (hW : HasDerivAt W dW t) (hV : scalarPart (W t) ≠ 0) (hcomm : Commute (W t) dW)
    (hfixed : HasDerivAt (fun u => R (logInsertionLinear (W t) (W u))) a t) :
    HasDerivAt (fun u => R (logNormalized (W u))) a t := by
  let fixed := (R.comp (logInsertionLinear (W t))).toContinuousLinearMap
  have hf : HasDerivAt (fun u => R (logInsertionLinear (W t) (W u)))
      (R (logInsertionLinear (W t) dW)) t := fixed.hasFDerivAt.comp_hasDerivAt t hW
  have hlog := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_normalizedWickLog hW hV hcomm)
  exact (hf.unique hfixed) ▸ hlog

private theorem differentiable_wickPencil {m : ℕ} (cov direction : Fin m → ℂ)
    (U : Alg m) :
    Differentiable ℂ (fun t : ℂ => partialWick (fun a => cov a * (1 + t * direction a)) U) := by
  classical
  let C (t : ℂ) (a : Fin m) := cov a * (1 + t * direction a)
  let E (t : ℂ) := partialWick (C t)
  have hb (S : Finset (Fin (4*m))) : Differentiable ℂ (fun t => E t (basis m S)) := by
    simp only [E, partialWick, Module.Basis.constr_basis]
    by_cases hS : XiPairClosed S
    · simp only [ite_eq_left hS, Algebra.smul_def]
      let B := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
      have hd : Differentiable ℂ (fun t => ∏ a ∈ xiPairs S, C t a) := by
        apply Differentiable.fun_finsetProd
        intro a _
        exact ((differentiable_id.mul_const _).const_add 1).const_mul _
      exact (B.differentiable.comp hd).mul_const _
    · simp only [ite_eq_right hS]
      exact differentiable_const _
  change Differentiable ℂ (fun t => E t U)
  rw [← (basis m).sum_repr U]
  simp only [map_sum, map_smul]
  simp only [Algebra.smul_def]
  exact Differentiable.fun_sum fun S _ => (hb S).const_mul _

/-- The centered ordinary coefficient is holomorphic wherever the
vacuum of that perturbed ordinary shell is nonzero. -/
theorem differentiableOn_nativeCenteredOrdinaryReadout_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) {B : Set ℂ}
    (hv : ∀ t ∈ B, scalarPart (nativeCenteredOrdinaryWeight D g w L j x t) ≠ 0) :
    DifferentiableOn ℂ (nativeCenteredOrdinaryReadout D g w L j x) B := by
  let W := nativeCenteredOrdinaryWeight D g w L j x
  let R := (nativeOutgoingProbe D g w L (j+1)).toContinuousLinearMap
  let S := (scalarPart (m := irDim (packet7InitialRadius D) L)).toContinuousLinearMap
  let A := (Algebra.linearMap ℂ (Alg (irDim (packet7InitialRadius D) L))).toContinuousLinearMap
  have hW : Differentiable ℂ W := differentiable_wickPencil _ _ _
  have hs : DifferentiableOn ℂ (fun t => (S (W t))⁻¹) B :=
    (S.differentiable.comp hW).differentiableOn.inv hv
  have hU : DifferentiableOn ℂ (fun t => (S (W t))⁻¹ • W t - 1) B := by
    simp only [Algebra.smul_def]
    exact ((A.differentiable.comp_differentiableOn hs).fun_mul hW.differentiableOn).fun_sub
      (differentiableOn_const _)
  change DifferentiableOn ℂ (fun t => R (logNormalized (W t))) B
  refine R.differentiable.comp_differentiableOn ?_
  unfold logNormalized
  apply DifferentiableOn.fun_sum
  intro n _
  simp only [Algebra.smul_def]
  exact (hU.fun_pow _).const_mul _

private theorem wickLog_commute_of_parity {m : ℕ} (X Y : Alg m)
    (hX : parityMap _ X = X) : Commute X Y := by
  let i : Fin (4*m) ≃ Fin (2*(2*m)) := finCongr (by omega)
  let e : Gen m ≃ₗ[ℂ] GeneratorSpace (2*m) := LinearEquiv.piCongrLeft ℂ (fun _ => ℂ) i
  let f := ExteriorAlgebra.map e.toLinearMap
  let g := ExteriorAlgebra.map e.symm.toLinearMap
  have hgf (T : Alg m) : g (f T) = T := by
    change (g.comp f) T = T
    have hid : g.comp f = AlgHom.id ℂ _ := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      simp [f, g]
    rw [hid]
    rfl
  have hpar : parityMap _ (f X) = f X :=
    (parityMap_exteriorMap e.toLinearMap X).trans (congrArg f hX)
  have hc := (((@grassmannEven_iff_parityMap (2*m) (f X)).mpr hpar).commute (f Y)).map g
  rwa [hgf X, hgf Y] at hc

private theorem nativeCenteredOrdinaryWeight_zero_commute (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ))
    (Y : Alg (irDim (packet7InitialRadius D) L)) :
    Commute (nativeCenteredOrdinaryWeight D g w L j x 0) Y := by
  apply wickLog_commute_of_parity
  rw [nativeCenteredOrdinaryWeight_zero, parityMap_partialWick, nativeReceivingWeight_parity]

private theorem hasDerivAt_nativeCenteredOrdinaryWeight
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    ∃ Y, HasDerivAt (nativeCenteredOrdinaryWeight D g w L j x) Y 0 :=
  ⟨_, hasDerivAt_wickPencil (nativeReceivingCovariance D g L j)
    (nativeCenteredCovarianceDirection D g w L j x) (nativeReceivingWeight D g L j)⟩

private theorem hasDerivAt_nativeCenteredFixedLogTest
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let W := nativeCenteredOrdinaryWeight D g w L j x
    let R := nativeOutgoingProbe D g w L (j+1)
    HasDerivAt (fun t => R (logInsertionLinear (W 0) (W t)))
      (R (nativeInteractionInsertion D g L j V)) 0 := by
  intro X V W R
  have hW₀ : W 0 = partialWick (nativeReceivingCovariance D g L j) (nativeReceivingWeight D g L j) :=
    nativeCenteredOrdinaryWeight_zero D g w L j x
  rw [hW₀]
  exact hasDerivAt_nativeReceiving_centeredReadout D g w hL j hn₀ hdiv x

/-- The derivative of the ordinary normalized shell coefficient is
the signed centered interaction in the native units. Vacuum
normalization is differentiated along the pencil. -/
theorem hasDerivAt_nativeCenteredOrdinaryReadout
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (hV : nativeReceivingVacuum D g L j ≠ 0)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    HasDerivAt (nativeCenteredOrdinaryReadout D g w L j x)
      (nativeOutgoingProbe D g w L (j+1) (nativeInteractionInsertion D g L j V)) 0 := by
  intro X V
  let W := nativeCenteredOrdinaryWeight D g w L j x
  have hW₀ : scalarPart (W 0) ≠ 0 := by
    rw [show W 0 = _ from nativeCenteredOrdinaryWeight_zero D g w L j x]
    exact hV
  obtain ⟨Y, hW⟩ := hasDerivAt_nativeCenteredOrdinaryWeight D g w L j x
  exact hasDerivAt_read_logNormalized_of_fixedResponse (nativeOutgoingProbe D g w L (j+1))
    hW hW₀ (nativeCenteredOrdinaryWeight_zero_commute D g w L j x Y)
    (hasDerivAt_nativeCenteredFixedLogTest D g w hL j hn₀ hdiv x)

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

/-- An ordinary outgoing shell bound on the covariance disc gives the
selected centered readout by Cauchy's estimate. The one-shell ordinary
bound and complex-parameter limit are on the exact incoming action.
Cauchy's radius contributes the displacement and the spatial source
weight. The receiving radius comes from the ordinary quadratic bound
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredReadout_of_ordinaryCovariancePencil
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) {d A κ : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hκ : 0 < κ)
    (hdiv : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (g : ℂ),
      ‖g‖ < d → nativeDivisor (packet7C3SelectedChart P i) g j ≠ 0)
    (hpencil : ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (j : ℕ)
      (g : ℂ), ‖g‖ < d → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)), x ≠ 0 →
      let D := packet7C3SelectedChart P i
      let r := ((2 : ℝ)^j)⁻¹
      let R := ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal)⁻¹
      let F L := nativeCenteredOrdinaryReadout D g w L j x
      (∀ᶠ L : ℝ in atTop,
        (∀ t ∈ Metric.closedBall 0 R, scalarPart (nativeCenteredOrdinaryWeight D g w L j x t) ≠ 0) ∧
        ∀ z ∈ Metric.sphere 0 R, ‖F L z - F L 0‖ ≤ A * ‖g‖ * r) ∧
      ∃ f, TendstoLocallyUniformlyOn F f atTop (Metric.ball 0 R)) :
    SelectedCenteredReadoutTarget P := by
  refine ⟨d, A, κ, hd, hA, hκ, ?_⟩
  intro i w j g hg x D r X V
  have hdiv' : nativeDivisor D g j ≠ 0 := hdiv i j g hg
  by_cases hx : x = 0
  · subst x
    refine ⟨0, tendsto_const_nhds.congr' ?_, by simp⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn₀
    rw [show nativeInteractionInsertion D g L j (V L) = 0 from
      nativeInteractionInsertion_centeredDiagonal_eq_zero D g w hL j hn₀ hdiv' 0, map_zero]
  let K := continuumSourceJetWeight κ r x
  let F L := nativeCenteredOrdinaryReadout D g w L j x
  let M := (‖x.1‖ + ‖x.2‖) * K.toReal
  let R := M⁻¹
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK₁ : 1 ≤ K := one_le_continuumSourceJetWeight hκ.le r x
  have hpos : 0 < M := by
    have hx' : 0 < ‖x.1‖ + ‖x.2‖ :=
      lt_of_le_of_ne (by positivity) (fun h => hx (Prod.ext
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2]))
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2]))))
    have hKpos := ENNReal.toReal_pos (zero_lt_one.trans_le hK₁).ne' hK
    dsimp [M, r]
    positivity
  have hR : 0 < R := inv_pos.mpr hpos
  obtain ⟨hfinite, f, hlimit⟩ := hpencil i w j g hg x hx
  have hDiff : ∀ᶠ L : ℝ in atTop, DiffContOnCl ℂ (F L) (Metric.ball 0 R) :=
    hfinite.mono fun L hL => by
      have hVac : ∀ t ∈ Metric.closedBall (0 : ℂ) R,
          scalarPart (nativeCenteredOrdinaryWeight D g w L j x t) ≠ 0 := hL.1
      exact DifferentiableOn.diffContOnCl_ball
        (differentiableOn_nativeCenteredOrdinaryReadout_of_vacuum D g w L j x hVac) (fun _ ht => ht)
  have hF : ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (F L) (Metric.ball 0 R) :=
    hDiff.mono fun _ h => h.differentiableOn
  have hlim : Tendsto (fun L => deriv (F L) 0) atTop (𝓝 (deriv f 0)) :=
    (hlimit.deriv hF Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self hR)
  have hactual : ∀ᶠ L : ℝ in atTop,
      deriv (F L) 0 = nativeOutgoingProbe D g w L (j+1) (nativeInteractionInsertion D g L j (V L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hfinite]
      with L hL hn₀ hv
    have hVac := hv.1 0 (Metric.mem_closedBall_self hR.le)
    rw [nativeCenteredOrdinaryWeight_zero] at hVac
    exact (hasDerivAt_nativeCenteredOrdinaryReadout D g w hL j hn₀ hdiv' hVac x).deriv
  have hbound : ∀ᶠ L : ℝ in atTop, ‖deriv (F L) 0‖ ≤ A * ‖g‖ * r * M := by
    filter_upwards [hfinite, hDiff] with L hL hDiffL
    let Q (z : ℂ) := F L z - F L 0
    have hQ : DiffContOnCl ℂ Q (Metric.ball 0 R) := hDiffL.sub diffContOnCl_const
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hQ hL.2
    have hderiv : deriv Q 0 = deriv (F L) 0 :=
      ((hDiffL.differentiableAt Metric.isOpen_ball
        (Metric.mem_ball_self hR)).hasDerivAt.sub_const _).deriv
    simpa only [hderiv, R, div_inv_eq_mul] using h
  refine ⟨deriv f 0, hlim.congr' hactual, ?_⟩
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (le_of_tendsto hlim.norm hbound)).trans_eq ?_
  rw [show A * ‖g‖ * r * M = (A * ‖g‖ * r * (‖x.1‖ + ‖x.2‖)) * K.toReal by
    dsimp [M]; ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]

end TiltedIsing.Impl.Reference.Packet7R1
