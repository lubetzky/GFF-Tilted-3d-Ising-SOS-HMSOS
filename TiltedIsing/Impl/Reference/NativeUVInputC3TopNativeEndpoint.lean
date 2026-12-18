-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
public import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnarySum
import Mathlib.Tactic

/-! # Compact-width endpoint estimate in the native weight

The absolute scale bound at zero pays the endpoint estimate of Lemma 5.49 [`lem:gaussian-uv-input`] with the observed-site spanning-tree weight. The same
constants apply to all source orders, real upper dilations and periods.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The absolute native endpoint mass at a fixed triple of orders. -/
noncomputable def nativeUVC3TopEndpointMass (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (top : NativeUVC3TopDilation) (M : ℕ)
    (κ : ℝ) (f m r : ℕ) : ℝ≥0∞ :=
  if hf : 2 ≤ f then
    nativeUVFamilyMass (f := f) (m := m)
      (fun x => nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x))
      (fun χ α => nativeUVC3TopCoefficient L w hL hw top 0 M r χ α (.inl ⟨0, by omega⟩))
  else 0

private theorem endpointMass_le (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (top : NativeUVC3TopDilation) (M : ℕ) (κ a A : ℝ)
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hA : a ≤ A) (f m r : ℕ) :
    ENNReal.ofReal (a^f) * nativeUVC3TopEndpointMass L w hL hw top M κ f m r ≤
      nativeUVC3TopSteinerInputMass L w hL hw top M 0 κ A r m f := by
  classical
  by_cases hf : 2 ≤ f
  · rw [nativeUVC3TopEndpointMass, dite_eq_left hf]
    rcases Nat.even_or_odd f with he | ho
    · rw [nativeUVC3TopSteinerInputMass, dite_eq_left ⟨hf, he⟩]
      have hj : (finSumFinEquiv (m := f) (n := m)).symm ⟨0, by omega⟩ =
          Sum.inl (⟨0, by omega⟩ : Fin f) := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hj]
      let slots : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hA _)) ?_
      unfold nativeUVFamilyMass
      exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
        lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ)
    · simp only [nativeUVC3TopSteinerInputMass, dite_eq_right (fun (h : 2 ≤ f ∧ Even f) =>
        (Nat.not_even_iff_odd.mpr ho) h.2)]
      simp [nativeUVFamilyMass, nativeUVC3TopCoefficient_eq_zero_of_odd ho L w hL hw top 0 M r]
  · simp [nativeUVC3TopEndpointMass, nativeUVC3TopSteinerInputMass, hf]

private theorem positive_orders_le {A : ℕ → ℕ → ℕ → ℝ≥0∞}
    {a b γ C : ℝ} (hγ : 0 < γ)
    (h : (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C)
    (u : ℂ) (hu : ‖u‖ ≤ γ) :
    (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
      ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
      ENNReal.ofReal (C / γ * ‖u‖) := by
  let t := ENNReal.ofReal (‖u‖/γ)
  let c (f m r : ℕ) := ENNReal.ofReal (a^f*b^m) * (ENNReal.ofReal (γ^r) * A f m r)
  have hpos (r : ℕ) : ENNReal.ofReal (‖u‖^(r+1)) ≤ t * ENNReal.ofReal (γ^(r+1)) := by
    have he : (‖u‖/γ)*γ^(r+1) = ‖u‖*γ^r := by rw [pow_succ]; field_simp
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖ / γ), he, pow_succ, mul_comm ‖u‖]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu r) (norm_nonneg _))
  calc
    _ = ∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ,
        ENNReal.ofReal (a^f*b^m) * (ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ, t * c f m (r+1) := by
      refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun m =>
        ENNReal.tsum_le_tsum fun r => ?_
      exact (mul_le_mul' le_rfl (mul_le_mul' (hpos r) le_rfl)).trans_eq (by unfold c; ac_rfl)
    _ ≤ t * ENNReal.ofReal C := by
      simp_rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      refine le_trans (ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun m => ?_)
        (by simpa only [c, ENNReal.tsum_mul_left] using h)
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      rw [tsum_eq_zero_add' ENNReal.summable (f := fun r => ENNReal.ofReal (γ^r) * A f m r)]
      exact le_add_left le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖ / γ)]
      congr 1
      ring

/-- The compact-width C.3 endpoint and its positive-order part have
uniform bounds in the native spatial weight for any prescribed positive
fermion-degree weight. -/
theorem nativeUVC3Top_nativeEndpoint_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ κ > 0, ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ),
        let A := nativeUVC3TopEndpointMass L w hL (hpos hw) top M κ
        (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C ∧
        ∀ u : ℂ, ‖u‖ ≤ γ →
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
            ENNReal.ofReal (C / γ * ‖u‖) := by
  let ε : ℝ := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have hεa : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨κ,hκ,b,hb,γ,hγ,C,hC,H⟩ := nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  refine ⟨κ,hκ,b,hb,γ,hγ,C,hC,?_⟩
  intro w hw L _ hL hside top M A
  have hB := ((H γ hγ.le le_rfl w hw L hL hside).1 top M 0 (Nat.zero_le M)).2
  simp only [Nat.cast_zero] at hB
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
