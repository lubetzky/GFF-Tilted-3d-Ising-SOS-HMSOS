-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
public import Mathlib.Analysis.Analytic.Basic
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Holomorphy of the guarded native finite-period step -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock GMT20Parameters

private noncomputable local instance finiteHolomorphyFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

private noncomputable local instance finiteHolomorphyRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

private noncomputable local instance finiteHolomorphyAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

private local instance finiteHolomorphyAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

private local instance finiteHolomorphySMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  (IsBoundedSMul.of_norm_smul_le (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Alg m))).continuousSMul

private theorem finiteHolomorphy_smul {m : ℕ} {g : ℂ} {a : ℂ → ℂ} {V : ℂ → Alg m}
    (ha : AnalyticAt ℂ a g) (hV : AnalyticAt ℂ V g) :
    AnalyticAt ℂ (fun t => a t • V t) g := by
  let M := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
  have hM : AnalyticAt ℂ (fun t => algebraMap ℂ (Alg m) (a t)) g :=
    (M.analyticAt (a g)).comp ha
  have he : (fun t => a t • V t) = fun t => algebraMap ℂ (Alg m) (a t) * V t :=
    funext fun t => Algebra.smul_def (a t) (V t)
  rw [he]
  exact hM.fun_mul hV

private theorem finiteHolomorphy_read {m : ℕ} {g : ℂ} {V : ℂ → Alg m}
    (hV : AnalyticAt ℂ V g) (l : Alg m →ₗ[ℂ] ℂ) :
    AnalyticAt ℂ (fun t => l (V t)) g :=
  (l.toContinuousLinearMap.analyticAt (V g)).comp hV

private theorem finiteHolomorphy_of_basis {m : ℕ} {g : ℂ} {V : ℂ → Alg m}
    (hV : ∀ S, AnalyticAt ℂ (fun t => (basis m).coord S (V t)) g) :
    AnalyticAt ℂ V g := by
  have he : V = fun t => ∑ S, (basis m).coord S (V t) • basis m S :=
    funext fun t => ((basis m).sum_repr (V t)).symm
  rw [he]
  exact Finset.univ.analyticAt_fun_sum fun S _ => finiteHolomorphy_smul (hV S) (analyticAt_const (v := basis m S))

private theorem finiteHolomorphy_varyingLinear {m : ℕ} {g : ℂ} {V : ℂ → Alg m}
    (hV : AnalyticAt ℂ V g) {F : ℂ → Alg m →ₗ[ℂ] Alg m}
    (hF : ∀ S, AnalyticAt ℂ (fun t => F t (basis m S)) g) :
    AnalyticAt ℂ (fun t => F t (V t)) g := by
  have he (t : ℂ) : F t (V t) = ∑ S, (basis m).coord S (V t) • F t (basis m S) := by
    conv_lhs => rw [← (basis m).sum_repr (V t)]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  simp only [he]
  exact Finset.univ.analyticAt_fun_sum fun S _ =>
    finiteHolomorphy_smul (finiteHolomorphy_read hV ((basis m).coord S)) (hF S)

private theorem finiteHolomorphy_prepare (P : GMT20Parameters) (c L : ℝ) {g : ℂ}
    {V : ℂ → Alg (irDim c L)} {z : ℂ → ℂ} (hV : AnalyticAt ℂ V g)
    (hz : AnalyticAt ℂ z g) (hField : 1 + z g ≠ 0) :
    AnalyticAt ℂ (fun t => gmt20NativeShellInput P c L (z t) (V t)) g := by
  let K (t : ℂ) := localQuadratic c L (fun _ => 0) (fun w =>
    (z t * Complex.I * P.sqrtDisc, -z t * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hK : AnalyticAt ℂ K g := by
    unfold K localQuadratic
    refine finiteHolomorphy_smul (analyticAt_const (v := ((L : ℂ) ^ 2)⁻¹)) ?_
    apply Finset.analyticAt_fun_sum
    intro n _
    apply Finset.analyticAt_fun_sum
    intro w _
    apply finiteHolomorphy_smul _ (analyticAt_const (v := phiMode c L true n w * phiMode c L false n w))
    exact (analyticAt_const.add (analyticAt_const.mul ((hz.mul analyticAt_const).mul
      analyticAt_const))).add (analyticAt_const.mul ((hz.neg.mul analyticAt_const).mul
      analyticAt_const))
  have hInv : AnalyticAt ℂ (fun t => (1 + z t)⁻¹) g :=
    (analyticAt_const.add hz).inv hField
  change AnalyticAt ℂ (fun t => rescaleEven (1 + z t)⁻¹ (V t - K t)) g
  apply finiteHolomorphy_varyingLinear (F := fun t => rescaleEven (1 + z t)⁻¹) (hV.sub hK)
  intro S
  simp only [rescaleEven, Module.Basis.constr_basis]
  exact finiteHolomorphy_smul (hInv.fun_pow _) (analyticAt_const (v := basis _ S))

private theorem finiteHolomorphy_shellWeight (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    {g : ℂ} {V : ℂ → Alg (irDim c L)} {z : ℂ → ℂ} (hV : AnalyticAt ℂ V g)
    (hz : AnalyticAt ℂ z g) (hField : 1 + z g ≠ 0)
    (hCov : ∀ q : ℝ × ℝ, 1 + z g * (P.irCutoff c j q : ℂ) ≠ 0) :
    AnalyticAt ℂ (fun t => partialWick (P.shellCovariance c L j (z t))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z t) (V t))))) g := by
  have hIn := finiteHolomorphy_prepare P c L hV hz hField
  let T := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
  have hSub := (T.analyticAt _).comp hIn
  have hExp : AnalyticAt ℂ (fun t => expTrunc
      (substitute (gmt20NativeShellInput P c L (z t) (V t)))) g := by
    unfold expTrunc
    exact Finset.analyticAt_fun_sum _ fun k _ => finiteHolomorphy_smul (analyticAt_const (v := (k.factorial : ℂ)⁻¹)) (hSub.fun_pow k)
  have hC (i : Fin (irDim c L)) :
      AnalyticAt ℂ (fun t => P.shellCovariance c L j (z t) i) g := by
    unfold shellCovariance absorbedShell
    exact (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add hz)).div
      (analyticAt_const.add (hz.mul analyticAt_const)) (hCov _))).div_const
  apply finiteHolomorphy_varyingLinear (F := fun t => partialWick (P.shellCovariance c L j (z t))) hExp
  intro S
  simp only [partialWick, Module.Basis.constr_basis]
  split_ifs
  · exact finiteHolomorphy_smul (Finset.analyticAt_fun_prod _ fun i _ => hC i) analyticAt_const
  · exact analyticAt_const

/-- Each linear readout of the finite absorbed ordinary step is holomorphic
at a coupling where the kinetic divisors and the scalar of the actual
Gaussian weight are nonzero. -/
theorem packet7C3Shell_readout_analyticAt_of_guards
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    {g : ℂ} {V : ℂ → Alg (irDim c L)} {z : ℂ → ℂ}
    (hV : ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun t => l (V t)) g)
    (hz : AnalyticAt ℂ z g) (hField : 1 + z g ≠ 0)
    (hCov : ∀ q : ℝ × ℝ, 1 + z g * (P.irCutoff c j q : ℂ) ≠ 0)
    (hVac : scalarPart (partialWick (P.shellCovariance c L j (z g))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z g) (V g))))) ≠ 0)
    (l : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    AnalyticAt ℂ (fun t => l (logNormalized (partialWick (P.shellCovariance c L j (z t))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z t) (V t))))))) g := by
  let Y t := partialWick (P.shellCovariance c L j (z t))
    (expTrunc (substitute (gmt20NativeShellInput P c L (z t) (V t))))
  have hY : AnalyticAt ℂ Y g :=
    finiteHolomorphy_shellWeight P c L j (finiteHolomorphy_of_basis fun S =>
      hV ((basis _).coord S)) hz hField hCov
  have hU : AnalyticAt ℂ (fun t => (scalarPart (Y t))⁻¹ • Y t - 1) g :=
    (finiteHolomorphy_smul ((finiteHolomorphy_read hY scalarPart).inv hVac) hY).sub analyticAt_const
  apply finiteHolomorphy_read (V := fun t => logNormalized (Y t)) _ l
  unfold logNormalized
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    finiteHolomorphy_smul (analyticAt_const (v := (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)))
      (hU.fun_pow (k + 1))

end TiltedIsing.Impl.Reference
