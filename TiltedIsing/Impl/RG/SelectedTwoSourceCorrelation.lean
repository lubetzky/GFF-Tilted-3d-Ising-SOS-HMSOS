-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

/-! # The ordered Schwartz correlation of two shell tests -/

@[expose] public section

open MeasureTheory
open scoped FourierTransform SchwartzMap Convolution

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The ordered correlation with displacement from source slot one to
source slot zero. Its value at zero tests coincident source insertions. -/
noncomputable def packet8OrderedCorrelation
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  let reflect := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ReferenceSamplingPlane)).toContinuousLinearEquiv
  reflect (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂ (reflect J₁))

/-- The ordered correlation uses the displacement in the first profile. -/
theorem packet8OrderedCorrelation_apply
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (u : ReferenceSamplingPlane) :
    packet8OrderedCorrelation J₁ J₂ u = ∫ z, J₁ (z + u) * J₂ z := by
  unfold packet8OrderedCorrelation
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [SchwartzMap.convolution_apply, convolution_def]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.mul_apply']
  change J₂ z * J₁ (-(-u - z)) = _
  rw [neg_sub, sub_neg_eq_add, mul_comm]

/-- Fourier transformation of the ordered correlation keeps the opposite
momenta of the two source slots, in the convention of the profiles. -/
theorem packet8OrderedCorrelation_fourier_neg
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (k : ℝ × ℝ) :
    packet8ProfileFourier (packet8OrderedCorrelation J₁ J₂) (-k) =
      packet8ProfileFourier J₁ (-k) * packet8ProfileFourier J₂ k := by
  let e := LinearIsometryEquiv.neg ℝ (E := ReferenceSamplingPlane)
  let reflect : 𝓢(ReferenceSamplingPlane, ℂ) →L[ℂ] 𝓢(ReferenceSamplingPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv
  let F := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂ (reflect J₁)
  let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • WithLp.toLp 2 ![k.1, k.2]
  have hneg : ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ![(-k).1, (-k).2] :
      ReferenceSamplingPlane) = -p := by
    apply WithLp.ofLp_injective
    ext i
    fin_cases i <;> simp [p]
  unfold packet8ProfileFourier
  rw [hneg]
  change 𝓕 ((reflect F : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) (-p) = _
  rw [show ((reflect F : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) =
    (F : ReferenceSamplingPlane → ℂ) ∘ e from rfl, Real.fourier_comp_linearIsometry]
  change 𝓕 (F : ReferenceSamplingPlane → ℂ) (-(-p)) = _
  rw [neg_neg, ← SchwartzMap.fourier_coe, show 𝓕 F =
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 J₂) (𝓕 (reflect J₁)) from
      SchwartzMap.fourier_convolution _ _ _]
  rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  rw [show ((reflect J₁ : 𝓢(ReferenceSamplingPlane, ℂ)) : ReferenceSamplingPlane → ℂ) =
    (J₁ : ReferenceSamplingPlane → ℂ) ∘ e from rfl, Real.fourier_comp_linearIsometry]
  exact mul_comm _ _

end TiltedIsing.Impl.RG.Weak51
