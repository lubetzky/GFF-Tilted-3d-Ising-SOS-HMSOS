-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVGaussianLimit
public import TiltedIsing.Impl.Reference.GMT20UVKineticReadout
import Mathlib.Tactic

/-! # The fixed-period quadratic Fourier series after ultraviolet removal -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem twoPointFourier_tendsto_of_variation
    {Y : Type*} [MeasurableSpace Y] (D : Y → ℝ × ℝ) (hD : Measurable D)
    (W : ℕ → VectorMeasure Y ℂ) (μ : VectorMeasure Y ℂ)
    (hW : ∀ N, IsFiniteMeasure (W N).variation) [IsFiniteMeasure μ.variation]
    (hΔ : Tendsto (fun N => (μ-W N).variation univ) atTop (𝓝 0))
    (q : ℝ × ℝ) :
    Tendsto (fun N => twoPointFourier ((W N).map D) q) atTop (𝓝 (twoPointFourier (μ.map D) q)) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F := twoPointFourierPhase q ∘ D
  have hQ : Continuous (twoPointFourierPhase q) := by unfold twoPointFourierPhase dot; fun_prop
  have hF : Measurable F := hQ.measurable.comp hD
  have hnorm (x : Y) : ‖F x‖ = 1 := by
    simp [F, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hi (ν : VectorMeasure Y ℂ) [IsFiniteMeasure ν.variation] : ν.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun x => (hnorm x).le)
  have htest (ν : VectorMeasure Y ℂ) [IsFiniteMeasure ν.variation] :
      twoPointFourier (ν.map D) q = ∫ᵛ y, F y ∂[B; ν] :=
    VectorMeasure.integral_map hD hQ.aestronglyMeasurable (hi ν)
  have hnormB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  have hreal : Tendsto (fun N => (μ-W N).variation.real univ) atTop (𝓝 0) := by
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hΔ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hreal
  have finiteN := hW N
  have finiteD : IsFiniteMeasure (μ-W N).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  rw [norm_sub_rev, htest μ, htest (W N), ← VectorMeasure.integral_sub_vectorMeasure (hi μ) (hi (W N))]
  refine (VectorMeasure.norm_integral_le_integral_norm (B := B) (μ := μ-W N)).trans ?_
  simp only [hnorm, integral_const, smul_eq_mul, mul_one]
  exact mul_le_of_le_one_left (by positivity) hnormB

private theorem hasSum_tail_mul_of_zero (a : ℕ → ℂ) (ha : Summable a) (h₀ : a 0 = 0) (c : ℂ) :
    HasSum (fun r => c * a (r+1)) (c * ∑' r, a r) := by
  have ht := (summable_nat_add_iff 1).mpr ha
  have h := ht.hasSum.mul_left c
  have heq : ∑' r, a r = ∑' r, a (r+1) := by
    rw [tsum_eq_zero_add' ht, h₀, zero_add]
  rw [heq]
  exact h

/-- At a fixed period in the range of the Gaussian estimates, the
diagonal two-point readout of the actual normalized UV restart is the
series of the two signed pinned Fourier evaluations. The supplied
measures are identified by their variation limits from the same
finite torus tree coefficients. -/
theorem gmt20NativeUVWidthGaussian_twoPointKernel_hasSum_of_cutoffLimits
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ (s : ℝ) (hs : 0 < s), 1 ≤ s → 1 ≤ w*s →
      ∀ g : ℂ, ‖g‖ < R →
      let L := w*s
      let hL := mul_pos hw hs
      letI period : Fact (0 < L) := ⟨hL⟩
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      let V := referencePlanar_widthTorusPotential s w hs hw
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      let b₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
      let b₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
      ∀ μ : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ r β, IsFiniteMeasure (μ r β).variation) →
        (∀ r β, Tendsto (fun N : ℕ => (μ r β -
          referenceUV_torusCoefficient (r := r+1) L hL V Fin.elim0 β N 0 N (.inl 0)).variation univ)
            atTop (𝓝 0)) →
        ∀ n ∈ irModes 2 L,
          HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
            (twoPointFourier ((μ r b₁).map D) (adaptedMode L n) -
              twoPointFourier ((μ r b₂).map D) (-adaptedMode L n)))
            (twoPointKernel 2 L (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L) n 1) := by
  obtain ⟨R₁, hR₁, H₁⟩ := gmt20NativeUVWidthGaussian_projectedSeriesControl α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  obtain ⟨R₂, hR₂, H₂⟩ := gmt20NativeUVWidthGaussian_restart_coord_eq_tsum α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  intro s hs hs₁ hL₁ g hg L hL P v V D b₁ b₂ μ hμ hlim n hn
  let period : Fact (0 < L) := ⟨hL⟩
  let sPeriod : Fact (0 < s) := ⟨hs⟩
  have hwL : w ≤ L := by
    change w ≤ w*s
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs₁ hw.le
  have hsize : max 1 w ≤ L := max_le hL₁ hwL
  obtain ⟨_,_,_,_,_,_,hV⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hVC := hV s hs hs₁
  have hFourier := funext (gmt20NativeUVWidthGaussian_transfer_eq_torus P w s hw hs)
  let j := irEquiv 2 L (⟨n, hn⟩, (1 : ℤˣ))
  let S := ({phiIdx j false, phiIdx j true} : Finset (Fin (4 * irDim 2 L)))
  have hS : S.Nonempty := ⟨phiIdx j false, by simp [S]⟩
  let A (N : ℤ) (r : ℕ) :=
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N)
        (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)) r))
  let a (r : ℕ) := limUnder atTop (fun N => A N r)
  obtain ⟨hBound, hOrder⟩ := H₁ L hsize g (hg.trans_le (min_le_left _ _))
  have hLim (r : ℕ) : Tendsto (fun N => A N r) atTop (𝓝 (a r)) := by
    obtain ⟨z, hz⟩ := hOrder S hS r
    change Tendsto (fun N => A N r) atTop (𝓝 z) at hz
    simpa only [a, hz.limUnder_eq] using hz
  obtain ⟨b,hb,hbound⟩ := hBound S
  have ha : Summable a := (hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r =>
    le_of_tendsto_of_tendsto (hLim r).norm tendsto_const_nhds (hbound.mono fun N hN => hN r))).of_norm
  have ha₀ : a 0 = 0 := by
    unfold a
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr fun N => ?_
    simp [A, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  let t (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
    (twoPointFourier ((μ r b₁).map D) (adaptedMode L n) -
      twoPointFourier ((μ r b₂).map D) (-adaptedMode L n))
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hspec (r : ℕ) : -((L : ℂ)^2) * a (r+1) = t r := by
    let ord : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    let W (N : ℕ) (β : Fin 2 → Bool × Bool) :=
      referenceUV_torusCoefficient (r := r+1) L hL V Fin.elim0 β N 0 N (.inl 0)
    have hTest (β : Fin 2 → Bool × Bool) (q : ℝ × ℝ) :
        Tendsto (fun N => twoPointFourier ((W N β).map D) q) atTop
          (𝓝 (twoPointFourier ((μ r β).map D) q)) := by
      have finiteμ := hμ r β
      exact twoPointFourier_tendsto_of_variation D hD (fun N => W N β) (μ r β)
        (fun N => referenceUV_torusCoefficient_finiteVariation L hL V _ _ N 0 N (.inl 0))
        (hlim r β) q
    have hread (N : ℕ) :
        -((L : ℂ)^2) * A (N : ℤ) (r+1) =
          (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
            (twoPointFourier ((W N b₁).map D) (adaptedMode L n) -
              twoPointFourier ((W N b₂).map D) (-adaptedMode L n)) := by
      have h := gmt20NativeUVStepLog_twoPointKernel_eq_pinnedFourier α₁ α₂ β₁ β₂ Z hΔ hZ
        v g L hL V hVC.continuous hVC.even hFourier N r n hn
      dsimp only at h
      rw [twoPointKernel, dite_eq_left hn, pairCoeff, mul_neg, ← neg_mul, ← Module.Basis.coord_apply] at h
      exact h
    have hLeft := ((hLim (r+1)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop)).const_mul (-((L : ℂ)^2))
    have hRight := ((hTest b₁ (adaptedMode L n)).sub (hTest b₂ (-adaptedMode L n))).const_mul
      ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ))
    exact tendsto_nhds_unique hLeft (hRight.congr fun N => (hread N).symm)
  have hRestart := H₂ L hsize g (hg.trans_le (min_le_right _ _)) S hS
  change (basis _).coord S (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L) = ∑' r, a r at hRestart
  have hActual : twoPointKernel 2 L (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L) n 1
      = -((L : ℂ)^2) * ∑' r, a r := by
    rw [twoPointKernel, dite_eq_left hn, pairCoeff, mul_neg, ← neg_mul, ← Module.Basis.coord_apply]
    change -((L : ℂ)^2) * (basis _).coord S (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L) = _
    rw [hRestart]
  change HasSum t _
  rw [hActual]
  exact (hasSum_tail_mul_of_zero a ha ha₀ (-((L : ℂ)^2))).congr_fun fun r => (hspec r).symm

end TiltedIsing.Impl.Reference

