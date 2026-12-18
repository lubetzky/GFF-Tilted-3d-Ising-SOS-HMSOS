-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInsertion
public import Mathlib.Analysis.Analytic.Constructions
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy

/-! # Analyticity of finite marked transfer reads under the native guards -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

private theorem analyticAt_rescaleSubstitute_of_divisor {m : ℕ} {g : ℂ}
    {z : ℂ → ℂ} {x : ℂ → Alg m} (hz : AnalyticAt ℂ z g) (hd : 1 + z g ≠ 0)
    (hx : AnalyticAt ℂ x g) :
    AnalyticAt ℂ (fun t => substitute (rescaleEven (1 + z t)⁻¹ (x t))) g := by
  let S := (substitute (m := m)).toLinearMap.toContinuousLinearMap
  have hInv : AnalyticAt ℂ (fun t => (1 + z t)⁻¹) g := (analyticAt_const.add hz).inv hd
  have hScaled : AnalyticAt ℂ (fun t => rescaleEven (1 + z t)⁻¹ (x t)) g := by
    apply finiteHolomorphy_varyingLinear (F := fun t => rescaleEven (1 + z t)⁻¹) hx
    intro b
    simp only [rescaleEven, Module.Basis.constr_basis]
    exact finiteHolomorphy_smul (hInv.fun_pow _) analyticAt_const
  exact (S.analyticAt _).comp hScaled

private theorem analyticAt_logInsertion_of_inputs {m : ℕ} {g : ℂ} {Y dY : ℂ → Alg m}
    (hY : AnalyticAt ℂ Y g) (hdY : AnalyticAt ℂ dY g) (hVac : scalarPart (Y g) ≠ 0) :
    AnalyticAt ℂ (fun t => logInsertionLinear (Y t) (dY t)) g := by
  have hInv : AnalyticAt ℂ (fun t => (scalarPart (Y t))⁻¹) g :=
    (finiteHolomorphy_read hY scalarPart).inv hVac
  let I (t : ℂ) := ((scalarPart (Y t))⁻¹ •
    ∑ k ∈ Finset.range (4 * m + 1), (1 - (scalarPart (Y t))⁻¹ • Y t)^k) * dY t
  have hI : AnalyticAt ℂ I g := by
    have hNorm := (analyticAt_const (v := (1 : Alg m))).sub (finiteHolomorphy_smul hInv hY)
    have hSum := Finset.analyticAt_fun_sum (Finset.range (4 * m + 1)) fun k _ =>
      hNorm.fun_pow k
    exact (finiteHolomorphy_smul hInv hSum).fun_mul hdY
  simp only [logInsertionLinear_apply]
  change AnalyticAt ℂ (fun t => I t - algebraMap ℂ (Alg m) (scalarPart (I t))) g
  let M := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
  exact hI.sub ((M.analyticAt _).comp (finiteHolomorphy_read hI scalarPart))

/-- Analytic ordinary and marked inputs give analytic reads of one native
transfer wherever the incoming field, covariance and vacuum divisors are nonzero. -/
theorem nativeSourceTransfer_read_analyticAt_of_guards
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (j : ℕ) (L : ℝ) {g : ℂ} (x : ℂ → Alg (irDim c L)) :
    let V (t : ℂ) := gmt20NativePotential P χ c v t j
    let z (t : ℂ) := P.scalarRatio (limitLocalValues c (V t))
    (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => l (V t L)) g) →
    (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => l (x t)) g) →
    AnalyticAt ℂ z g → 1 + z g ≠ 0 →
    (∀ q : ℝ × ℝ, 1 + z g * (P.irCutoff c j q : ℂ) ≠ 0) →
    scalarPart (partialWick (P.shellCovariance c L j (z g))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z g) (V g L))))) ≠ 0 →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticAt ℂ (fun t => read (nativeSourceTransfer P χ c v t j L (x t))) g := by
  intro V z hOrd hSrc hz hField hCov hVac read
  let W (t : ℂ) := expTrunc (substitute (gmt20NativeShellInput P c L (z t) (V t L)))
  let C (t : ℂ) := P.shellCovariance c L j (z t)
  let Z (t : ℂ) := substitute (rescaleEven (1 + z t)⁻¹ (x t))
  let Y (t : ℂ) := partialWick (C t) (W t)
  let dY (t : ℂ) := partialWick (C t) (W t * Z t)
  let S := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
  have hV : AnalyticAt ℂ (fun t => V t L) g :=
    finiteHolomorphy_of_basis fun b => hOrd ((basis _).coord b)
  have hX : AnalyticAt ℂ x g := finiteHolomorphy_of_basis fun b => hSrc ((basis _).coord b)
  have hW : AnalyticAt ℂ W g := by
    as_aux_lemma =>
      have hIn := finiteHolomorphy_prepare P c L hV hz hField
      have hSub := (S.analyticAt _).comp hIn
      unfold W expTrunc
      exact Finset.analyticAt_fun_sum _ fun k _ =>
        finiteHolomorphy_smul (analyticAt_const (v := (k.factorial : ℂ)⁻¹)) (hSub.fun_pow k)
  have hZ : AnalyticAt ℂ Z g := analyticAt_rescaleSubstitute_of_divisor hz hField hX
  have hEntry (i : Fin (irDim c L)) : AnalyticAt ℂ (fun t => C t i) g := by
    as_aux_lemma =>
      unfold C GMT20Parameters.shellCovariance absorbedShell
      exact (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add hz)).div
        (analyticAt_const.add (hz.mul analyticAt_const)) (hCov _))).div_const
  have hWick (f : ℂ → Alg (irDim c L)) (hf : AnalyticAt ℂ f g) :
      AnalyticAt ℂ (fun t => partialWick (C t) (f t)) g := by
    as_aux_lemma =>
      apply finiteHolomorphy_varyingLinear (F := fun t => partialWick (C t)) hf
      intro b
      simp only [partialWick, Module.Basis.constr_basis]
      split_ifs
      · exact finiteHolomorphy_smul (Finset.analyticAt_fun_prod _ fun i _ => hEntry i) analyticAt_const
      · exact analyticAt_const
  have hY : AnalyticAt ℂ Y g := hWick W hW
  have hdY : AnalyticAt ℂ dY g := hWick (fun t => W t * Z t) (hW.fun_mul hZ)
  simp only [nativeSourceTransfer, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  change AnalyticAt ℂ (fun t => read (logInsertionLinear (Y t) (dY t))) g
  exact finiteHolomorphy_read (analyticAt_logInsertion_of_inputs hY hdY hVac) read

end TiltedIsing.Impl.Reference.Packet7R1
