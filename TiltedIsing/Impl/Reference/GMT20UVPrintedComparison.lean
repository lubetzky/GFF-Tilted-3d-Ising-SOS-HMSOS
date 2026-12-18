-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20MatchedPlaquetteDensity
public import TiltedIsing.Impl.Reference.GMT20UVKineticPlanarSeries
import Mathlib.Tactic

/-! # The printed and native finite UV blocks

The comparison specializes the finite Fourier formulas of GMT20 (4.3),
(4.7), (4.9)–(4.12) and (6.6) to the same profile and potential on both
sides. It keeps the bare field units and the cutoff index fixed.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Printed

open GMT20Parameters TwoBlock Filter MeasureTheory Set
open TiltedIsing.Impl.RG
open scoped Topology

/-- Use the same UV profile in the printed finite block. -/
def UVProfile.ofNative (χ : GMT20NativeUVProfile) : UVProfile where
  toFun := χ.toFun
  smooth := χ.smooth
  range := χ.range
  eq_one := χ.eq_one
  eq_zero := χ.eq_zero

/-- Use the same spatial potential, including its width and integral. -/
def Potential.ofNative (v : GMT20NativePotential) : Potential where
  toFun := v.toFun
  smooth := v.smooth
  radial := v.radial
  decay := v.decay
  integral_eq_one := v.integral_eq_one

private theorem nativeCutoff_eq (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    χ.cutoff P L N n = uvCutoff (UVProfile.ofNative χ) L N n := by
  unfold GMT20NativeUVProfile.cutoff uvCutoff
  rw [P.chartInv_modeMomentum]
  rfl

private theorem band_eq_native (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c L : ℝ) (N : ℤ) :
    uvBandCovariance P (UVProfile.ofNative χ) c L N = gmt20NativeUVCovariance P χ c L N := by
  funext i
  unfold uvBandCovariance gmt20NativeUVCovariance
  dsimp only [uvRadius, gmt20NativeUVRadius]
  rw [nativeCutoff_eq]
  rfl

private theorem interaction_eq_native (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g L : ℝ) (N : ℤ) :
    bareInteraction (UVProfile.ofNative χ) (Potential.ofNative v) g L N =
      gmt20NativeUVVertex P χ v g L N := by
  simp only [bareInteraction, gmt20NativeUVVertex, uvField, uvRadius,
    gmt20NativeUVRadius, nativeCutoff_eq]
  rfl

private theorem restrictExternal_eq_native (b c L : ℝ) :
    restrictExternal b c L = gmt20NativeRestrictModes b c L := rfl

/-- The ordinary printed finite weight and the native finite weight agree
as exterior polynomials, before the vacuum-normalized logarithm. -/
theorem uvWeight_fst_eq_native (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (c g L : ℝ) (N : ℤ) :
    (uvWeight P (UVProfile.ofNative χ) (Potential.ofNative v) c g L N).1 =
      gmt20NativeUVWeight P χ c v g L N := by
  change restrictExternal (uvRadius N) c L
    (partialWick (uvBandCovariance P (UVProfile.ofNative χ) c L N)
      (expTrunc (substitute (bareInteraction (UVProfile.ofNative χ) (Potential.ofNative v) g L N)))) =
    gmt20NativeUVWeight P χ c v g L N
  rw [restrictExternal_eq_native, band_eq_native, interaction_eq_native P χ v g L N]
  rfl

/-- The zero-transfer diagonal source uses that same finite Gaussian and
the same bare field units. -/
theorem uvWeight_snd_zero_eq_native (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (c g L : ℝ) (N : ℤ) (ω : ℤˣ) :
    (uvWeight P (UVProfile.ofNative χ) (Potential.ofNative v) c g L N).2 ω 0 =
      gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
        (partialWick (gmt20NativeUVCovariance P χ c L N)
          (expTrunc (substitute (gmt20NativeUVVertex P χ v g L N)) *
            substitute (gmt20NativeUVInsertion P χ L N ω ω))) := by
  have hDensity : bareDensity P (UVProfile.ofNative χ) L N ω 0 =
      gmt20NativeUVInsertion P χ L N ω ω := by
    unfold bareDensity gmt20NativeUVInsertion
    simp only [uvRadius, gmt20NativeUVRadius, sub_zero, uvField, nativeCutoff_eq]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    let missing := uvCutoff (UVProfile.ofNative χ) L N n = 0
    let plus := phiMode (uvRadius N) L true n ω
    let minus := phiMode (uvRadius N) L false n ω
    change ((if missing then 0 else plus) * (if missing then 0 else minus)) =
      if missing then 0 else plus * minus
    rw [ite_mul_ite, zero_mul]
  change restrictExternal (uvRadius N) c L
    (partialWick (uvBandCovariance P (UVProfile.ofNative χ) c L N)
      (expTrunc (substitute (bareInteraction (UVProfile.ofNative χ) (Potential.ofNative v) g L N)) *
        substitute (bareDensity P (UVProfile.ofNative χ) L N ω 0))) = _
  rw [restrictExternal_eq_native, band_eq_native, interaction_eq_native P χ v g L N, hDensity]
  rfl

/-- On one coupling interval the ordinary finite block has a coefficientwise
UV limit for each covered period. Its iterated kinetic readout converges to
the second-axis derivative of the signed planar UV series constructed from
the same cutoff and the same Gaussian. -/
theorem widthGaussian_uvBlock_tendsto_kineticDerivative
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ),
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := Potential.ofNative (gmt20NativeUVWidthGaussian w hw)
      let χ := UVProfile.ofNative gmt20ProjectNativeUVProfile
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      let b₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
      let b₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
      ∃ A : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ r β, Tendsto (fun N : ℕ => (A r β -
          referencePlanar_widthCoefficient (r := r + 1) w Fin.elim0 β 0 N (.inl 0)).variation univ)
          atTop (𝓝 0)) ∧
        ∀ g : ℝ, |g| < R →
          let V (L : ℝ) (N : ℤ) := logNormalized (uvWeight P χ v 2 g L N).1
          let a (r : ℕ) := ((g : ℂ) / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)
          let F (q : ℝ × ℝ) (r : ℕ) := a r * (twoPointFourier ((A r b₁).map D) q -
            twoPointFourier ((A r b₂).map D) (-q))
          ∃ W : (L : ℝ) → Alg (irDim 2 L), ∃ J : ℂ,
            (∀ L : ℝ, max 1 w ≤ L → ∀ S,
              Tendsto (fun N : ℤ => (basis _).coord S (V L N)) atTop
                (𝓝 ((basis _).coord S (W L)))) ∧
            (∀ q, Summable (F q)) ∧
            HasDerivAt (fun t : ℝ => ∑' r, F (0, t) r) J 0 ∧
            Tendsto (fun L : ℝ => limUnder atTop (fun N : ℤ =>
              ((finiteLocalValues 2 L (V L N)).grad 1).2)) atTop (𝓝 J) := by
  obtain ⟨Ruv, hRuv, huv⟩ := gmt20NativeUVWidthGaussian_tendsto_coord α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  obtain ⟨Rmesh, hRmesh, hmesh⟩ := gmt20NativeUVWidthGaussian_tendsto_grad_two α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  obtain ⟨Rplane, hRplane, hplane⟩ :=
    gmt20NativeUVWidthGaussian_gradTwo_tendsto_planarDerivative α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨min Ruv (min Rmesh Rplane), lt_min hRuv (lt_min hRmesh hRplane), ?_⟩
  intro P v χ D b₁ b₂
  obtain ⟨A, hA, hAplane⟩ := hplane
  refine ⟨A, hA, ?_⟩
  intro g hg V a F
  have hg' : ‖(g : ℂ)‖ < min Ruv (min Rmesh Rplane) := by simpa using hg
  let W := gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2
    (gmt20NativeUVWidthGaussian w hw) (g : ℂ)
  let J := ∑' r, a r * (twoPointFourierFirstMomentTwo ((A r b₁).map D) +
    twoPointFourierFirstMomentTwo ((A r b₂).map D))
  obtain ⟨hF, hJ, hlim⟩ := hAplane (g : ℂ) (hg'.trans_le (by simp))
  have hV (L : ℝ) (N : ℤ) : V L N = logNormalized (gmt20NativeUVWeight P
      gmt20ProjectNativeUVProfile 2 (gmt20NativeUVWidthGaussian w hw) (g : ℂ) L N) := by
    exact congrArg logNormalized (uvWeight_fst_eq_native P _ _ 2 g L N)
  refine ⟨W, J, ?_, hF, hJ, ?_⟩
  · intro L hL S
    simpa only [hV] using huv L hL (g : ℂ) (hg'.trans_le (min_le_left _ _)) S
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 w)] with L hL
    have h := hmesh L hL (g : ℂ) (hg'.trans_le (by simp))
    simpa only [hV] using h.limUnder_eq.symm

end TiltedIsing.Impl.Reference.GMT20Printed

