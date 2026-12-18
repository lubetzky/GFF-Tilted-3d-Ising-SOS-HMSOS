-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticAssembly
import Mathlib.Tactic

/-! # Summing the matching error in the native kinetic readout -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem norm_sub_tsum_le_of_geometric
    (f p : ℕ → ℂ) (y : ℂ) (hf : HasSum f y) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ r, ‖f r-p r‖ ≤ K*(1/2 : ℝ)^(r+1)) :
    Summable p ∧ ‖y-∑' r, p r‖ ≤ K := by
  let b (r : ℕ) := K*(1/2 : ℝ)^(r+1)
  have hb : Summable b :=
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)))).mul_left K
  have hn : Summable fun r => ‖f r-p r‖ := hb.of_nonneg_of_le (fun _ => norm_nonneg _) h
  have hp : Summable p := (hf.summable.sub hn.of_norm).congr fun r => by simp
  have hs : (∑' r, b r) = K := by
    simp only [b, pow_succ, ← mul_assoc, tsum_mul_left, tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)]
    ring
  have he : y-(∑' r, p r) = ∑' r, (f r-p r) := (hf.sub hp.hasSum).tsum_eq.symm
  refine ⟨hp,?_⟩
  rw [he, ← hs]
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum h hn hb)

private theorem weighted_mesh_error_le
    (z : ℂ) (δ γ B L E : ℝ) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hL : 0 < L) (hE : 0 ≤ E) (hz : ‖z‖ / γ ≤ 1/2)
    (r : ℕ) (u₁ u₂ p₁ p₂ : ℂ)
    (h₁ : ‖u₁-p₁‖ ≤ (L / Real.pi)*((B/γ^(r+1))*E))
    (h₂ : ‖u₂-p₂‖ ≤ (L / Real.pi)*((B/γ^(r+1))*E)) :
    ‖z^(r+1)*(δ : ℂ)*(u₁+u₂) - z^(r+1)*(δ : ℂ)*(p₁+p₂)‖ ≤
      (2*δ*B/Real.pi*L*E)*(1/2 : ℝ)^(r+1) := by
  rw [← mul_sub, add_sub_add_comm, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hδ]
  calc
    ‖z‖^(r+1)*δ*‖u₁-p₁+(u₂-p₂)‖ ≤
      ‖z‖^(r+1)*δ*((L/Real.pi)*((B/γ^(r+1))*E) + (L/Real.pi)*((B/γ^(r+1))*E)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
    _ = (2*δ*B/Real.pi*L*E)*(‖z‖/γ)^(r+1) := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hγ.le) hz _) (by positivity)

/-- The matching defect of the resummed four-mode kinetic readout is
(O(L e^{-d\sqrt L})) on a common coupling disc. Both series use the
same normalized Gaussian, signed Fourier tests and ultraviolet limit
at each fixed period. -/
theorem gmt20NativeUVWidthGaussian_gradTwo_sub_planarMesh_le
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∃ d > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      let b₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
      let b₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
      ∃ A : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ r β, IsFiniteMeasure (A r β).variation ∧
          Integrable (fun x : ℝ × ℝ => ‖x‖^2) ((A r β).map D).variation ∧
          Tendsto (fun N : ℕ => (A r β -
            referencePlanar_widthCoefficient (r := r+1) w Fin.elim0 β 0 N (.inl 0)).variation univ)
              atTop (𝓝 0)) ∧
        ∀ (s : ℝ) (hs : 0 < s), 1 ≤ s → 1 ≤ w*s → Real.pi ≤ w*s → ∀ g : ℂ, ‖g‖ < R →
          let L := w*s
          let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
          let v := gmt20NativeUVWidthGaussian w hw
          let V := gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L
          let p (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
            (twoPointFourierMeshTwo L ((A r b₁).map D) + twoPointFourierMeshTwo L ((A r b₂).map D))
          Summable p ∧ ‖((finiteLocalValues 2 L V).grad 1).2 - ∑' r, p r‖ ≤
            C*L*Real.exp (-d*√L) := by
  obtain ⟨R,hR,γ,hγ,d,hd,B,hB,H⟩ :=
    gmt20NativeUVWidthGaussian_gradTwo_hasSum_with_planarMatching α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
  have hΔ' : 0 < P.discriminant := P.discriminant_pos'
  have hδ : 0 < P.sqrtDisc := P.sqrtDisc_pos
  let C := 2*P.sqrtDisc*B/Real.pi
  refine ⟨min R ((γ/2)*P.discriminant), lt_min hR (by positivity), d,hd,C,by positivity,?_⟩
  intro D b₁ b₂
  obtain ⟨A,hA,hT⟩ := H
  refine ⟨A,hA,?_⟩
  intro s hs hs₁ hL₁ hπ g hg L P' v V p
  have hg' : ‖g‖ < R := hg.trans_le (min_le_left _ _)
  have hL : 0 < L := mul_pos hw hs
  have hz : ‖g / (P.discriminant : ℂ)‖ / γ ≤ 1/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ'.le, div_le_iff₀ hγ, div_le_iff₀ hΔ']
    exact (hg.trans_le (min_le_right _ _)).le.trans_eq (by ring)
  obtain ⟨T, hNative, hMatch⟩ := hT s hs hs₁ hL₁ hπ g hg'
  let f (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
    (twoPointFourierMeshTwo L ((T r b₁).map D) + twoPointFourierMeshTwo L ((T r b₂).map D))
  exact norm_sub_tsum_le_of_geometric f p _ hNative _ (by positivity) (fun r =>
    weighted_mesh_error_le _ _ _ _ _ _ hδ.le hγ hB hL (Real.exp_nonneg _) hz r _ _ _ _
      (hMatch r b₁) (hMatch r b₂))

private theorem stretchExp_mul_side_tendsto_zero (d C : ℝ) (hd : 0 < d) :
    Tendsto (fun L : ℝ => C*L*Real.exp (-d*√L)) atTop (𝓝 0) := by
  have hs := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop hd)
  have ht : Tendsto (fun L : ℝ => (C/d^2) *
      ((d*√L)^2 * Real.exp (-(d*√L)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hs.const_mul (C/d^2)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [mul_pow, Real.sq_sqrt hL, neg_mul]
  field_simp [hd.ne']
  <;> ring

/-- Along real periods the difference between the actual kinetic readout
and the sum of the matched planar meshes tends to zero on one coupling
disc. The planar comparator uses the UV order limits on the same Gaussian. -/
theorem gmt20NativeUVWidthGaussian_gradTwo_sub_planarMesh_tendsto_zero
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ),
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      let b₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
      let b₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
      ∃ A : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ r β, IsFiniteMeasure (A r β).variation ∧
          Integrable (fun x : ℝ × ℝ => ‖x‖^2) ((A r β).map D).variation ∧
          Tendsto (fun N : ℕ => (A r β -
            referencePlanar_widthCoefficient (r := r+1) w Fin.elim0 β 0 N (.inl 0)).variation univ)
            atTop (𝓝 0)) ∧
        ∀ g : ℂ, ‖g‖ < R →
          let p (L : ℝ) (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
            (twoPointFourierMeshTwo L ((A r b₁).map D) + twoPointFourierMeshTwo L ((A r b₂).map D))
          Tendsto (fun L : ℝ => ((finiteLocalValues 2 L
            (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L)).grad 1).2 -
            ∑' r, p L r) atTop (𝓝 0) := by
  obtain ⟨R,hR,d,hd,C,hC,H⟩ :=
    gmt20NativeUVWidthGaussian_gradTwo_sub_planarMesh_le α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨R,hR,?_⟩
  intro P v D b₁ b₂
  obtain ⟨A,hA,hCompare⟩ := H
  refine ⟨A,hA,?_⟩
  intro g hg p
  let err (L : ℝ) := ((finiteLocalValues 2 L
    (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L)).grad 1).2 -
      ∑' r, p L r
  change Tendsto err atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (stretchExp_mul_side_tendsto_zero d C hd)
  filter_upwards [eventually_ge_atTop w, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop Real.pi] with L hLw hL₁ hLπ
  have hL : 0 < L := hw.trans_le hLw
  have hs : 0 < L/w := div_pos hL hw
  have he : w*(L/w) = L := mul_div_cancel₀ _ hw.ne'
  have hh := hCompare (L/w) hs ((one_le_div hw).mpr hLw)
    (by rwa [he]) (by rwa [he]) g hg
  have hErr : ‖err (w*(L/w))‖ ≤ C*(w*(L/w))*Real.exp (-d*√(w*(L/w))) := hh.2
  rwa [he] at hErr

end TiltedIsing.Impl.Reference

