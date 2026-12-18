-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets
import Mathlib.Tactic

/-! # A spatial reserve before the C.3 ultraviolet degree budget -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem nativeUVC3Top_absoluteZero_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → Real.sqrt 1000 * ε ≤ 1/64 →
      ∃ ρ > 0, ∃ γ₀ > 0, ∃ N > 0,
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
        referenceUV_uvNormScale 0 *
          referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ 0)
            (nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M 0 κ
              (referenceUV_fermionFugacity ε 0)) ≤ ENNReal.ofReal N := by
  obtain ⟨κ,hκ,C,hC,B,hB,_B',_hB',K₄,hK₄,hEdge,hStart,hFree⟩ :=
    nativeUVC3Top_spatialBudgets_on_compact K hK hpos
  obtain ⟨C₀,V,_D,hC₀,hV,_hD,hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  obtain ⟨N,hN,hLam,hIstep⟩ := nativeUVC3Top_chooseScaleCap C hC.le
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨η,hη,hTop⟩ := hStart ε (N/4) hε (by positivity)
  let ρ := η/2
  have hρ : 0 < ρ := half_pos hη
  have hρη : ρ ≤ η := by unfold ρ; linarith
  obtain ⟨bare,hInd⟩ := nativeUVC3TopUniformMass_of_scaleBudgets
  obtain ⟨η',hη',hCoupling⟩ := nativeUVC3Top_chooseScaleCouplingRadius C C₀ V B K₄.toReal N ε ρ
    bare hC.le hC₀ hV hB.le ENNReal.toReal_nonneg hN hε hρ
  refine ⟨ρ,hρ,min η η',lt_min hη hη',N,hN,?_⟩
  intro γ hγ hγη width hw L _ hL hside top M
  have hγη₁ := hγη.trans (min_le_left _ _)
  have hγη₂ := hγη.trans (min_le_right _ _)
  let τ (h : ℕ) := referenceUV_uvNormScale (h : ℤ)
  let ζ (h : ℕ) := referenceUV_sourceFugacity ρ (h : ℤ)
  let F (h : ℕ) := referenceUV_fermionFugacity ε (h : ℤ)
  let W h := nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M h κ (F h)
  have hp := hPotential width hw L hL hside
  have htop (t : NativeUVC3TopDilation) (k : ℕ) :=
    hTop γ ρ hγ hγη₁ hρ.le hρη width hw L hL hside t k
  have hsmallLam : ENNReal.ofReal (C/1000)*ENNReal.ofReal N ≤ 1 :=
    hLam.trans (by norm_num)
  have hLine (cut k : ℕ) (_ : 1 ≤ k) (hk : k ≤ cut) (ω : Bool) :=
    hEdge L hL hside (cut+1) (k : ℤ) (by omega) (by omega) ω
  have hV' := (referenceUV_torusPotentialEdgeBudget_eq L κ _ hp.continuous hp.even).le.trans hp.variation
  obtain ⟨hY,hP⟩ := hCoupling γ hγ hγη₂
  rw [ENNReal.ofReal_toReal hK₄] at hY hP
  have htopI :=
    (mul_le_mul' (le_refl (τ M)) (uvIrrelevantJointMass_le_jointMass (ENNReal.ofReal γ) (ζ M)
      (W M))).trans (htop top M).1
  have hquarter : N/4 ≤ N := by linarith
  have htopJ := (htop top M).1.trans (ENNReal.ofReal_le_ofReal hquarter)
  have hFree' (k : ℕ) (hk : k ≤ M) :=
    (hFree width hw L hL hside top top k M M hk le_rfl hp.continuous).1
  exact (hInd L width hL (hpos hw) hside top M hp.continuous hp.even κ ε ρ C C₀ hκ.le hε hρ
    hC.le hC₀ hp.supNorm hsmall (hLine M) (ENNReal.ofReal γ) (ENNReal.ofReal (N/4)) (ENNReal.ofReal N)
    (ENNReal.ofReal B) K₄ (ENNReal.ofReal V) (ENNReal.ofReal V) (ENNReal.ofReal (N/4))
    hsmallLam hIstep htopJ htopI hY hP hFree'
    (fun k _ => (htop ⟨1, by norm_num⟩ k).1) ((htop top M).2 1) hp.variation hV' 0 (Nat.zero_le M)).2

/-- The compact-width C.3 ultraviolet endpoint admits a common native
spatial exponent for every prescribed positive fermion-degree weight.
The source weight and coupling radius can depend on that degree weight. -/
theorem nativeUVC3Top_nativeEndpoint_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ a : ℝ, 0 < a → ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
        let A := nativeUVC3TopEndpointMass L w hL (hpos hw) top M κ
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C ∧
        ∀ u : ℂ, ‖u‖ ≤ γ →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
            ENNReal.ofReal (C / γ * ‖u‖) := by
  obtain ⟨κ, hκ, hAbsolute⟩ := nativeUVC3Top_absoluteZero_withSpatialReserve_on_compact K hK hpos
  refine ⟨κ, hκ, ?_⟩
  intro a ha
  let ε : ℝ := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have hεa : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨b,hb,γ,hγ,C,hC,H⟩ := hAbsolute ε hε hsmall
  refine ⟨b,hb,γ,hγ,C,hC,?_⟩
  intro w hw L _ hL hside top M A
  have hB := H γ hγ.le le_rfl w hw L hL hside top M
  have h₀ : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  have hζ : referenceUV_sourceFugacity b 0 = ENNReal.ofReal b := by simp [referenceUV_sourceFugacity]
  have hF : referenceUV_fermionFugacity ε 0 = ε⁻¹ := by simp [referenceUV_fermionFugacity]
  rw [h₀, one_mul, hζ, hF, referenceUV_uvJointMass] at hB
  let c (f m r : ℕ) := ENNReal.ofReal (a^f*b^m) * (ENNReal.ofReal (γ^r) * A f m r)
  have hA : (∑' f, ∑' m, ∑' r, c f m r) ≤ ENNReal.ofReal C := by
    calc
      (∑' f, ∑' m, ∑' r, c f m r) = ∑' m, ∑' f, ∑' r, c f m r := ENNReal.tsum_comm
      _ = ∑' m, ∑' r, ∑' f, c f m r := tsum_congr fun m => ENNReal.tsum_comm
      _ = ∑' r, ∑' m, ∑' f, c f m r := ENNReal.tsum_comm
      _ ≤ _ := by
        refine (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun m =>
          ENNReal.tsum_le_tsum fun f => ?_).trans hB
        unfold c
        rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_pow hb.le,
          ENNReal.ofReal_pow hγ.le]
        calc
          _ = ENNReal.ofReal γ ^ r * ENNReal.ofReal b ^ m *
              (ENNReal.ofReal (a^f) * A f m r) := by ac_rfl
          _ ≤ _ := mul_le_mul' le_rfl
            (endpointMass_le L w hL (hpos hw) top M κ a ε⁻¹ hκ.le ha.le hεa f m r)
  have hEnd : (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
      ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C := by
    simpa only [c, ENNReal.tsum_mul_left] using hA
  exact ⟨hEnd, fun u hu => positive_orders_le hγ hEnd u hu⟩

end TiltedIsing.Impl.Reference
