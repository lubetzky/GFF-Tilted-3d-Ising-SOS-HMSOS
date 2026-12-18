-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawOrderSplit
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference

/-- The actual finite-cutoff planar coefficients supply the spatial
reserve premise of the wrapped-tail adapter, uniformly in the cutoff. -/
theorem wardFixedPlane_rawPlaneReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ c > 0, ∀ ρ : ℝ, 0 < ρ → ∃ R₀ > 0, ∃ C > 0,
      ∀ (a : K) (t : NativeUVC3TopDilation) κ η, κ + η = c →
      ∀ R : ℝ, 0 ≤ R → R ≤ R₀ →
        let B n f (_ : 2 ≤ f) (β : Fin f → Bool × Bool) r :=
          nativeUVC3TopPlaneCoefficient (r := r) t (a : ℝ) 0 n Fin.elim0 β
            (.inl ⟨0, by omega⟩)
        let P n f := if hf : 2 ≤ f then
          ∑' r : ℕ, ENNReal.ofReal (R^r) *
            ∑ β, (∫⁻ x, referencePlanar_steinerWeight (κ+η) x
              ∂(B n f hf β (r+1)).variation)
          else 0
        (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * P n f) ≤ ENNReal.ofReal C) := by
  classical
  obtain ⟨c, hc, H⟩ := nativeUVC3Top_nativeEndpoint_withSpatialReserve_on_compact K hK hpos
  refine ⟨c/2, half_pos hc, ?_⟩
  intro ρ hρ
  obtain ⟨b, _, γ, hγ, C, hC, H⟩ := H (ρ*2) (by positivity)
  refine ⟨γ, hγ, C/γ, div_pos hC hγ, ?_⟩
  intro a t κ η hκη R hR hRγ B P
  have ha : 0 < (a : ℝ) := hpos a.property
  refine Eventually.of_forall fun n => ?_
  let L (k : ℕ) := referencePlanar_side k
  have hL (k : ℕ) : 0 < L k := referencePlanar_side_pos k
  have hL₁ (k : ℕ) : 1 ≤ L k := by
    change 1 ≤ (k : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let Y (k f r : ℕ) :=
    let : Fact (0 < L k) := ⟨hL k⟩
    nativeUVC3TopEndpointMass (L k) a (hL k) ha t n c f 0 (r+1)
  let X (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
    ∑ β, ∫⁻ x, referencePlanar_steinerWeight (c/2) x ∂(B n f hf β (r+1)).variation
    else 0
  have hXY (f r : ℕ) : X f r ≤ liminf (fun k => Y k f r) atTop := by
    by_cases hf : 2 ≤ f
    · let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
      let : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
      let U (k : ℕ) (β : Fin f → Bool × Bool) :=
        let : Fact (0 < L k) := ⟨hL k⟩
        nativeUVC3TopCoefficient (L k) a (hL k) ha t 0 n (r+1) Fin.elim0 β j
      let M (k : ℕ) (β : Fin f → Bool × Bool) :=
        let : Fact (0 < L k) := ⟨hL k⟩
        ∫⁻ x, nativeUVWeight c (referenceUV_toSquareTorus (L k) ∘ x) ∂(U k β).variation
      have hY (k : ℕ) : Y k f r = ∑ β, M k β := by
        simp only [Y, nativeUVC3TopEndpointMass, dite_eq_left hf, nativeUVFamilyMass, M, U, j]
        rw [Fintype.sum_unique]
        congr
      simp only [X, dite_eq_left hf]
      rw [show (fun k => Y k f r) = fun k => ∑ β, M k β from funext hY]
      refine (Finset.sum_le_sum fun β _ => ?_).trans (referencePlanar_fintypeSum_liminf_le _)
      have hconv : Tendsto (fun k => VectorMeasure.etvDist (B n f hf β (r+1)) (U k β))
          atTop (𝓝 0) := by
        apply ENNReal.tendsto_nhds_zero.mpr
        intro d hd
        obtain ⟨L₀, H₀⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r+1)
          ha le_rfl t 0 n (Nat.zero_le n) Fin.elim0 β j d hd
        filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop L₀] with k hk
        let : Fact (0 < L k) := ⟨hL k⟩
        exact (H₀ (L k) (hL k) hk a ⟨le_rfl, le_rfl⟩).le
      simpa only [M, L, show 2*(c/2)=c by ring] using
        nativeUVC3_planeSteinerMass_le_liminf (c/2) (half_pos hc).le
          (fun k => U k β) (B n f hf β (r+1)) hconv
    · simp only [X, dite_eq_right hf, zero_le]
  let z (f r : ℕ) := ENNReal.ofReal ((ρ*2)^f) * ENNReal.ofReal (γ^r)
  have hzt (f r : ℕ) : z f r ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hY (k : ℕ) : (∑' f, ∑' r, z f r * Y k f r) ≤ ENNReal.ofReal (C/γ) := by
    let : Fact (0 < L k) := ⟨hL k⟩
    let d := ENNReal.ofReal γ
    have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
    have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have h := (H a a.property (L k) (hL k) (hL₁ k) t n).2 (γ : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hγ.le])
    simp only [Complex.norm_real, Real.norm_of_nonneg hγ.le] at h
    have hm : d * (∑' f, ∑' r, z f r * Y k f r) ≤ ENNReal.ofReal (C/γ*γ) := by
      refine (le_trans ?_ h)
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun f => ?_
      refine LE.le.trans ?_ (ENNReal.le_tsum 0)
      simp only [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [pow_zero, mul_one, pow_succ,
        ENNReal.ofReal_mul (pow_nonneg hγ.le _)]
      let p := ENNReal.ofReal ((ρ*2)^f)
      let q := ENNReal.ofReal (γ^r)
      change d * (p * q * Y k f r) ≤ p * (q * d * Y k f r)
      exact le_of_eq (by ac_rfl)
    have hh := mul_le_mul' (le_refl d⁻¹) hm
    rw [← mul_assoc, ENNReal.inv_mul_cancel hd hdt, one_mul] at hh
    have hmul : ENNReal.ofReal (C/γ*γ) = d * ENNReal.ofReal (C/γ) := by
      rw [mul_comm, ENNReal.ofReal_mul hγ.le]
    rwa [hmul, ← mul_assoc, ENNReal.inv_mul_cancel hd hdt, one_mul] at hh
  have hX : (∑' f, ∑' r, z f r * X f r) ≤ ENNReal.ofReal (C/γ) := by
    calc
      _ ≤ ∑' f, ∑' r, liminf (fun k => z f r * Y k f r) atTop := by
        refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top (hzt f r)]
        exact mul_le_mul' le_rfl (hXY f r)
      _ ≤ ∑' f, liminf (fun k => ∑' r, z f r * Y k f r) atTop :=
        ENNReal.tsum_le_tsum fun _ => referencePlanar_tsum_liminf_le _
      _ ≤ liminf (fun k => ∑' f, ∑' r, z f r * Y k f r) atTop :=
        referencePlanar_tsum_liminf_le _
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hY).frequently
  refine (ENNReal.tsum_le_tsum fun f => ?_).trans hX
  by_cases hf : 2 ≤ f
  · simp only [P, X, hκη, z, dite_eq_left hf, ← ENNReal.tsum_mul_left, mul_assoc]
    exact ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR hRγ _)) le_rfl)
  · simp [P, X, hf]

end TiltedIsing.Impl.RG.Weak51.WardMerger
