-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureGradient
public import TiltedIsing.Impl.Sector.FreeCentralSectorPrecision

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Free pressure Hessian in logarithmic coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Filter
open scoped Topology Matrix

noncomputable section

private theorem hasDerivAt_exp_line (s v : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (s + u * v)) (Real.exp s * v) 0 := by
  have h : HasDerivAt (fun u : ℝ => s + u * v) v 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add s
  have he := (Real.hasDerivAt_exp (s + (0 : ℝ) * v)).comp 0 h
  rw [zero_mul, add_zero] at he
  exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private theorem hasDerivAt_nodeCos_line (s v : ℝ × ℝ) :
    HasDerivAt (fun u : ℝ =>
      freeSectorNodeCos (Real.exp (s.1 + u * v.1)) (Real.exp (s.2 + u * v.2)))
      ((Real.exp s.2 ^ 2 * v.2 -
        ((Real.exp s.1 ^ 2 + Real.exp s.2 ^ 2 - 1) / 2) * v.1) / Real.exp s.1) 0 := by
  have hb := hasDerivAt_exp_line s.1 v.1
  have hc := hasDerivAt_exp_line s.2 v.2
  have hu := (((hc.pow 2).sub_const 1).sub (hb.pow 2))
  have hd := hb.const_mul 2
  have h := hu.div hd (by simp)
  have hfun : (fun u : ℝ =>
      freeSectorNodeCos (Real.exp (s.1 + u * v.1)) (Real.exp (s.2 + u * v.2))) =
      (fun u : ℝ => (Real.exp (s.2 + u * v.2) ^ 2 - 1 -
        Real.exp (s.1 + u * v.1) ^ 2) / (2 * Real.exp (s.1 + u * v.1))) := rfl
  rw [hfun]
  convert h using 1
  simp only [Pi.sub_apply, Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [Real.exp_ne_zero]
  ring

private theorem sqrt_one_sub_nodeCos_sq {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Real.sqrt (1 - freeSectorNodeCos b c ^ 2) =
      Real.sqrt (b ^ 2 * c ^ 2 - ((b ^ 2 + c ^ 2 - 1) / 2) ^ 2) / b := by
  rw [show 1 - freeSectorNodeCos b c ^ 2 =
    (b ^ 2 * c ^ 2 - ((b ^ 2 + c ^ 2 - 1) / 2) ^ 2) / b ^ 2 by
      unfold freeSectorNodeCos
      field_simp [hb.ne']
      ring,
    Real.sqrt_div' (b ^ 2 * c ^ 2 - ((b ^ 2 + c ^ 2 - 1) / 2) ^ 2) (sq_nonneg b),
    Real.sqrt_sq hb.le]

private theorem hasDerivAt_nodeDensity_line (s v : ℝ × ℝ)
    (hs : freeSectorNodeCos (Real.exp s.1) (Real.exp s.2) ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (Real.pi - Real.arccos
        (freeSectorNodeCos (Real.exp (s.1 + u * v.1)) (Real.exp (s.2 + u * v.2)))) /
          Real.pi)
      ((Real.exp s.2 ^ 2 * v.2 -
        ((Real.exp s.1 ^ 2 + Real.exp s.2 ^ 2 - 1) / 2) * v.1) /
          (Real.pi * Real.sqrt (Real.exp s.1 ^ 2 * Real.exp s.2 ^ 2 -
            ((Real.exp s.1 ^ 2 + Real.exp s.2 ^ 2 - 1) / 2) ^ 2))) 0 := by
  let b := Real.exp s.1
  let c := Real.exp s.2
  have ha := Real.hasDerivAt_arccos hs.1.ne' hs.2.ne
  have hd := (hasDerivAt_nodeCos_line s v)
  have h := (ha.comp_of_eq 0 hd (by simp)).const_sub Real.pi |>.div_const Real.pi
  convert h using 1
  · funext u; rfl
  rw [sqrt_one_sub_nodeCos_sq (Real.exp_pos s.1)]
  have hpos : 0 < Real.sqrt (1 - freeSectorNodeCos b c ^ 2) := by
    apply Real.sqrt_pos_of_pos
    nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  rw [sqrt_one_sub_nodeCos_sq (Real.exp_pos s.1)] at hpos
  have hp := (div_pos_iff_of_pos_right (Real.exp_pos s.1)).mp hpos
  have hne : Real.sqrt (Real.exp s.1 ^ 2 * Real.exp s.2 ^ 2 -
      ((Real.exp s.1 ^ 2 + Real.exp s.2 ^ 2 - 1) / 2) ^ 2) ≠ 0 := hp.ne'
  field_simp [Real.exp_ne_zero, Real.pi_ne_zero, hne]

/-- The exact directional change of the matched density. The reflected
coordinate in the node Hessian changes the sign of the off-diagonal entry
when this formula is read in the unreflected logarithmic weights. -/
theorem freeSectorLogWeightGradient_hasDerivAt (ρ : OpenDensitySimplex) (s v : ℝ × ℝ)
    (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    let H := freeSectorNodeHessian ρ
    HasDerivAt (fun u : ℝ => freeSectorLogWeightGradient (s + u • v))
      ((H 0 0 * v.1 - H 0 1 * v.2) / (Real.pi * Real.sqrt H.det),
        (H 1 1 * v.2 - H 1 0 * v.1) / (Real.pi * Real.sqrt H.det)) 0 := by
  have hs : s ∈ freeSectorLogWeightLiquidDomain := by
    change (Real.exp s.1, Real.exp s.2) ∈ freeSectorLiquidPairDomain
    rw [h₁, h₂]
    obtain ⟨ha, hb, hc⟩ := freeSectorWeights_triangle ρ
    exact ⟨Transfer.freeWeights_positive ρ 1, Transfer.freeWeights_positive ρ 2, ha, hb, hc⟩
  obtain ⟨hb, hc⟩ := freeSectorLogWeight_nodeCos_mem s hs
  have ht₁ := hasDerivAt_nodeDensity_line (s.2, s.1) (v.2, v.1) hb
  have ht₂ := hasDerivAt_nodeDensity_line s v hc
  have h := ht₁.prodMk ht₂
  convert h using 1
  · funext u
    rfl
  · rw [h₁, h₂]
    apply Prod.ext <;> simp [freeSectorNodeHessian, Matrix.det_fin_two] <;> ring_nf

/-- The second derivative of pressure in a log-weight direction, with
the unreflected input coordinates used by the two nonconstant coefficients. -/
theorem freeSectorLogWeightPressure_secondLine (ρ : OpenDensitySimplex) (s v : ℝ × ℝ)
    (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    let H := freeSectorNodeHessian ρ
    iteratedDeriv 2 (fun u : ℝ => freeSectorLogWeightPressure (s + u • v)) 0 =
      (H 0 0 * v.1 ^ 2 - 2 * H 0 1 * v.1 * v.2 + H 1 1 * v.2 ^ 2) /
        (Real.pi * Real.sqrt H.det) := by
  have hs : s ∈ freeSectorLogWeightLiquidDomain := by
    change (Real.exp s.1, Real.exp s.2) ∈ freeSectorLiquidPairDomain
    rw [h₁, h₂]
    obtain ⟨ha, hb, hc⟩ := freeSectorWeights_triangle ρ
    exact ⟨Transfer.freeWeights_positive ρ 1, Transfer.freeWeights_positive ρ 2, ha, hb, hc⟩
  let f (u : ℝ) := freeSectorLogWeightPressure (s + u • v)
  let D := freeSectorLogWeightGradient
  have hl : ∀ᶠ u : ℝ in 𝓝 0, s + u • v ∈ freeSectorLogWeightLiquidDomain := by
    have hc : ContinuousAt (fun u : ℝ => s + u • v) 0 := by fun_prop
    exact hc (isOpen_freeSectorLogWeightLiquidDomain.mem_nhds (by simpa using hs))
  have hderiv : deriv f =ᶠ[𝓝 0] fun u =>
      (D (s + u • v)).1 * v.1 + (D (s + u • v)).2 * v.2 := by
    filter_upwards [hl] with u hu
    have h : HasDerivAt (fun u : ℝ => s + u • v) v u := by
      simpa using ((hasDerivAt_id' u).smul_const v).const_add s
    exact (HasFDerivAt.comp_hasDerivAt u (freeSectorLogWeightPressure_hasFDerivAt _ hu) h).deriv
  have hg := freeSectorLogWeightGradient_hasDerivAt ρ s v h₁ h₂
  let H := freeSectorNodeHessian ρ
  have hg₁ : HasDerivAt (fun u : ℝ => (D (s + u • v)).1)
      ((H 0 0 * v.1 - H 0 1 * v.2) / (Real.pi * Real.sqrt H.det)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hg
  have hg₂ : HasDerivAt (fun u : ℝ => (D (s + u • v)).2)
      ((H 1 1 * v.2 - H 1 0 * v.1) / (Real.pi * Real.sqrt H.det)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt hg
  have hf := ((hg₁.mul_const v.1).add (hg₂.mul_const v.2)).congr_of_eventuallyEq hderiv
  change iteratedDeriv 2 f 0 = _

  rw [show iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) from iteratedDeriv_succ, iteratedDeriv_one,
    hf.deriv]
  rw [show H 1 0 = H 0 1 from rfl]
  ring

end

end TiltedIsing.Impl.RG

end
