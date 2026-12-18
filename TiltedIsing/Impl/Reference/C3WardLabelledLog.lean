-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.RG.TruncatedExpectationExternal
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! # Ordinary mixed derivatives of finite marked logarithms

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. A guarded mixed source readout is the
derivative of the centered logarithm with independent source variables.
The proof uses finite exponentials and works for any finite Gaussian
moment map.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem readout_expTrunc_smul_hasDerivAt {m : ℕ}
    (E : Alg m →ₗ[ℂ] ℂ) (X : Alg m) (hX : scalarPart X = 0) :
    HasDerivAt (fun t : ℂ => E (expTrunc (t • X))) (E X) 0 := by
  let N := 4*m+2
  let c (k : ℕ) := ((k.factorial : ℂ)⁻¹) * E (X^k)
  have hpoly (t : ℂ) : E (expTrunc (t • X)) = ∑ k ∈ Finset.range N, c k * t^k := by
    have h : scalarPart (t • X) = 0 := by rw [map_smul,hX,smul_zero]
    rw [expTrunc_eq_sum_range h (show 4*m + 1 ≤ N by omega), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_pow, map_smul]
    simp only [c, smul_eq_mul]
    ring
  have h := HasDerivAt.fun_sum (u := Finset.range N) (x := (0 : ℂ)) fun k _ =>
    (hasDerivAt_pow k (0 : ℂ)).const_mul (c k)
  have hcoef : (∑ k ∈ Finset.range N, c k * ((k : ℂ) * (0 : ℂ)^(k-1))) = E X := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (show 1 < N by omega))]
    · simp [c]
    · intro k _ hk
      rcases k with _ | _ | k
      · simp
      · exact (hk rfl).elim
      · simp
  rw [hcoef] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall hpoly)

/-- The four scalar moments of a finite, guarded two-label weight are
the exact mixed derivative of its centered log partition. The insertion
directions commute and have vanishing scalar part, as for the two
even density insertions. The source variables can be distinguished even
when their chirality and test agree. -/
theorem Packet7C3MarkedWeight.scalarPart_mixedLog_eq_basedLog_deriv
    {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n) (U X Y : Alg m)
    (hX : scalarPart X = 0) (hY : scalarPart Y = 0) (hXY : Commute X Y)
    (hZ : scalarPart (F U) ≠ 0) :
    let W : Packet7C3MarkedWeight n := ⟨F U, F (U*X), F (U*Y), F (U*X*Y)⟩
    let Z (s t : ℂ) := scalarPart (F (U * expTrunc (s • X + t • Y)))
    scalarPart W.mixedLog =
      deriv (fun t => deriv (fun s => Complex.log (Z s t / Z 0 0)) 0) 0 := by
  intro W Z
  let E := (scalarPart (m := n)).comp F
  let A (t : ℂ) := E (U * expTrunc (t • Y))
  let C (t : ℂ) := E (U * X * expTrunc (t • Y))
  have hA (t : ℂ) : Z 0 t = A t := by
    change E (U * expTrunc ((0 : ℂ) • X + t • Y)) = _
    rw [zero_smul, zero_add]
  have hA0 : A 0 = E U := by simp [A, expTrunc_zero]
  have hC0 : C 0 = E (U*X) := by simp [C, expTrunc_zero]
  have hZ0 : Z 0 0 = E U := (hA 0).trans hA0
  have hAn : A 0 ≠ 0 := hA0.trans_ne hZ
  have hA' : HasDerivAt A (E (U*Y)) 0 :=
    readout_expTrunc_smul_hasDerivAt (E.comp (LinearMap.mulLeft ℂ U)) Y hY
  have hC' : HasDerivAt C (E (U*X*Y)) 0 :=
    readout_expTrunc_smul_hasDerivAt (E.comp (LinearMap.mulLeft ℂ (U*X))) Y hY
  have hZ' (t : ℂ) : HasDerivAt (fun s => Z s t) (C t) 0 := by
    have h := readout_expTrunc_smul_hasDerivAt
      ((E.comp (LinearMap.mulLeft ℂ U)).comp (LinearMap.mulRight ℂ (expTrunc (t • Y)))) X hX
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h
    have hCterm : E (U * (X * expTrunc (t • Y))) = C t := by
      unfold C
      rw [mul_assoc]
    rw [hCterm] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change E (U * expTrunc (s • X + t • Y)) = E (U * (expTrunc (s • X) * expTrunc (t • Y)))
    rw [expTrunc_add_of_commute ((hXY.smul_left s).smul_right t)
      (by rw [map_smul,hX,smul_zero]) (by rw [map_smul,hY,smul_zero])]
  have hbase : A 0 / Z 0 0 = 1 := by rw [← hA 0, div_self (hZ0.trans_ne hZ)]
  have hslit : ∀ᶠ t in 𝓝 0, A t / Z 0 0 ∈ Complex.slitPlane :=
    (hA'.div_const _).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (show A 0 / Z 0 0 ∈ Complex.slitPlane by
        rw [hbase]
        exact Complex.one_mem_slitPlane))
  have hgerm :
      (fun t => deriv (fun s => Complex.log (Z s t / Z 0 0)) 0) =ᶠ[𝓝 0] fun t => C t / A t := by
    filter_upwards [hslit, hA'.continuousAt.eventually_ne hAn] with t ht ht'
    have h := ((hZ' t).div_const (Z 0 0)).clog (by rw [hA]; exact ht)
    rw [h.deriv]
    change C t / Z 0 0 / (Z 0 t / Z 0 0) = C t / A t
    rw [hA t]
    field_simp [hZ0.trans_ne hZ, ht']
  have hquot : HasDerivAt (fun t => C t / A t)
      ((E (U*X*Y) * A 0 - C 0 * E (U*Y)) / A 0 ^ 2) 0 := hC'.div hA' hAn
  rw [hgerm.deriv_eq, hquot.deriv, W.scalarPart_mixedLog hZ, hA0, hC0]
  change E (U*X*Y) / E U - E (U*X) / E U * (E (U*Y) / E U) = _
  field_simp [show E U ≠ 0 from hZ]
  <;> ring

private theorem nativePair_commute {m : ℕ} (a d : Fin m) (B : Alg m) :
    Commute (phi true a * phi false d) B := by
  let v : Fin 2 → Gen m := ![Pi.single (phiIdx a true) 1, Pi.single (phiIdx d false) 1]
  have H := completeEvenVertex_commute v (by decide : Even 2) B
  have hfirst : v 0 = Pi.single (phiIdx a true) 1 := rfl
  have hsecond : Matrix.vecTail v 0 = Pi.single (phiIdx d false) 1 := rfl
  simpa only [phi, gen, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    hfirst, hsecond, mul_one] using H

private theorem testedDensity_commute
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) (B : Alg (irDim (gmt20NativeUVRadius N) L)) :
    Commute (packet7C3WardTestedDensity G g L N ω a) B := by
  classical
  unfold packet7C3WardTestedDensity packet7C3WardDensityMode
  apply Commute.smul_left
  refine Commute.sum_left _ _ _ fun k _ => Commute.smul_left (Commute.smul_left ?_ _) _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  split_ifs
  · unfold phiMode
    split_ifs <;> first | exact nativePair_commute _ _ B | simp [Commute.zero_left]
  · exact Commute.zero_left B

private theorem testedDensity_scalar
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) :
    scalarPart (packet7C3WardTestedDensity G g L N ω a) = 0 := by
  classical
  have hterm (p : Prop) [Decidable p] (i j : ℤ × ℤ) :
      scalarPart (if p then phiMode (gmt20NativeUVRadius N) L true i ω *
        phiMode (gmt20NativeUVRadius N) L false j ω else 0) = 0 := by
    split_ifs <;> simp [scalarPart_mul, scalarPart_phiMode]
  unfold packet7C3WardTestedDensity packet7C3WardDensityMode
  simp only [map_smul, map_sum, hterm, Finset.sum_const_zero, smul_zero]

/-- For the actual two Fourier profiles the UV mixed scalar is the
ordinary mixed derivative of the finite normalized UV partition.
Both chirality arguments determine their own tested insertion. -/
theorem packet7C3WardUVWeight_mixedLog_eq_basedLog_deriv
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let b := gmt20NativeUVRadius N
    let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
      (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
    let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
    let X := substitute (packet7C3WardTestedDensity G g L N ω₁ a₁)
    let Y := substitute (packet7C3WardTestedDensity G g L N ω₂ a₂)
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let Z (s t : ℂ) := scalarPart (F (U * expTrunc (s • X + t • Y)))
    scalarPart W.ordinary ≠ 0 →
      scalarPart W.mixedLog =
        deriv (fun t => deriv (fun s => Complex.log (Z s t / Z 0 0)) 0) 0 := by
  intro P c b F U X Y W Z hZ
  have hX := testedDensity_scalar G g L N ω₁ a₁
  have hY := testedDensity_scalar G g L N ω₂ a₂
  have hXY : Commute X Y := (testedDensity_commute G g L N ω₁ a₁ _).map substitute
  exact Packet7C3MarkedWeight.scalarPart_mixedLog_eq_basedLog_deriv F U X Y
    ((scalarPart_substitute _).trans hX) ((scalarPart_substitute _).trans hY) hXY hZ

/-- At finite cutoff the ordinary mixed derivative after the UV and
retained integrations splits into the UV scalar and the normalized
terminal scalar at depth zero. The phases and calibrations are those
of the two independently labelled native sources. -/
theorem packet7C3WardFiniteZeroStop_basedLog_deriv_split_of_guards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let b := gmt20NativeUVRadius N
    let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
      (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
    let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
    let X := substitute (packet7C3WardTestedDensity G g L N ω₁ a₁)
    let Y := substitute (packet7C3WardTestedDensity G g L N ω₂ a₂)
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let cov := packet7C3RetainedCovariance G L 0
    let E := (partialWick cov).comp substitute.toLinearMap
    let T := packet7C3IntegrateMarks cov (logNormalized W.ordinary) W.normalizedMarks
    let Z (s t : ℂ) := scalarPart ((E.comp F) (U * expTrunc (s • X + t • Y)))
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
      deriv (fun t => deriv (fun s => Complex.log (Z s t / Z 0 0)) 0) 0 =
        scalarPart W.mixedLog + scalarPart T.mixedLog := by
  intro P c b F U X Y W cov E T Z hW hT
  have h₀ : scalarPart ((E.comp F) U) ≠ 0 := by
    have hT₀ : T.ordinary = (scalarPart W.ordinary)⁻¹ • E W.ordinary := by
      change partialWick cov (expTrunc (substitute (logNormalized W.ordinary))) = _
      have hsub : expTrunc (substitute (logNormalized W.ordinary)) =
          substitute (expTrunc (logNormalized W.ordinary)) := by
        simp only [expTrunc, map_sum, map_smul, map_pow]
      rw [hsub, expTrunc_logNormalized hW, map_smul, map_smul]
      rfl
    intro hz
    change scalarPart (E W.ordinary) = 0 at hz
    apply hT
    rw [hT₀, map_smul, hz, smul_zero]
  have hX := testedDensity_scalar G g L N ω₁ a₁
  have hY := testedDensity_scalar G g L N ω₂ a₂
  have hXY : Commute X Y := (testedDensity_commute G g L N ω₁ a₁ _).map substitute
  rw [← Packet7C3MarkedWeight.scalarPart_mixedLog_eq_basedLog_deriv (E.comp F) U X Y
    ((scalarPart_substitute _).trans hX) ((scalarPart_substitute _).trans hY) hXY h₀]
  exact packet7C3WardFiniteZeroStop_split_of_guards G g L N ω₁ ω₂ a₁ a₂ hW hT

end TiltedIsing.Impl.Reference
