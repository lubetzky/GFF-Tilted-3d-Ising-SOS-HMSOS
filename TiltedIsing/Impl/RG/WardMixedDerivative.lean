-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SignedReferenceShells
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The two source coordinates of the Ward mixed derivative -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The mixed derivative used for signed scalar shells equals the
two scalar derivatives of the Ward logarithm in the same source coordinates. -/
theorem packet8WardMixedDerivative_eq_of_contDiffAt {F : (Fin 2 → ℂ) → ℂ}
    (hF : ContDiffAt ℂ 2 F 0) :
    gmt20MixedDerivative F = deriv (fun t => deriv (fun s => F ![s, t]) 0) 0 := by
  let e₁ : Fin 2 → ℂ := Pi.single 0 1
  let e₂ : Fin 2 → ℂ := Pi.single 1 1
  have hvec (s t : ℂ) : s • e₁ + t • e₂ = ![s, t] := by
    ext i
    fin_cases i <;> simp [e₁, e₂]
  have hline (t : ℂ) : HasDerivAt (fun z : ℂ => z • e₂) e₂ t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const e₂
  have hev : ∀ᶠ t : ℂ in 𝓝 0, DifferentiableAt ℂ F (t • e₂) := by
    have hcontinuous : Tendsto (fun t : ℂ => t • e₂) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (hline 0).continuousAt.tendsto
    exact hcontinuous.eventually ((hF.eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp))
  have hinner : (fun t => deriv (fun s => F ![s, t]) 0) =ᶠ[𝓝 0]
      fun t => fderiv ℂ F (t • e₂) e₁ := by
    filter_upwards [hev] with t ht
    have ht' : HasDerivAt (fun z : ℂ => z • e₁ + t • e₂) e₁ 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const e₁).add_const (t • e₂)
    have hd := ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht' (by simp)
    change deriv (F ∘ fun s => ![s, t]) 0 = _
    simpa only [hvec] using hd.deriv
  have hF' : DifferentiableAt ℂ (fderiv ℂ F) 0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have houter := hF'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
  have heval := (ContinuousLinearMap.apply ℂ ℂ e₁).hasFDerivAt.comp_hasDerivAt 0 houter
  have hderiv : deriv (fun t : ℂ => fderiv ℂ F (t • e₂) e₁) 0 =
      fderiv ℂ (fderiv ℂ F) 0 e₂ e₁ := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using heval.deriv
  rw [hinner.deriv_eq, hderiv, gmt20MixedDerivative, iteratedFDeriv_two_apply]
  exact (hF.isSymmSndFDerivAt (by simp) e₁ e₂)

end TiltedIsing.Impl.RG.Weak51
