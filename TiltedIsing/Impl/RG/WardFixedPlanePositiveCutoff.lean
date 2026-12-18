-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneTopFromPositiveOrders
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.Reference.NativeUVInputC3UniformVolumeLimit
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

private theorem weightedVariation_le_cutoff_add_error {X : Type*} [MeasurableSpace X]
    (W : X → ℝ≥0∞) (K : ℝ≥0∞) (hW : ∀ x, W x ≤ K)
    (μ ν : VectorMeasure X ℂ) :
    (∫⁻ x, W x ∂μ.variation) ≤
      (∫⁻ x, W x ∂ν.variation) + K * (μ-ν).variation univ := by
  have hv : μ.variation ≤ ν.variation + (μ-ν).variation := by
    have h := VectorMeasure.variation_add_le (μ := ν) (ν := μ-ν)
    rwa [add_sub_cancel] at h
  refine (lintegral_mono' hv le_rfl).trans ?_
  rw [lintegral_add_measure]
  exact add_le_add le_rfl ((lintegral_mono hW).trans_eq (lintegral_const _))

/-- A joint signed bound on the pinned cutoff differences passes to the
positive-order premise of the fixed-plane seed comparison. The cutoff
limit is taken for each finite sum before passing to all orders. -/
theorem wardFixedPlane_positiveOrders_of_cutoff
    (T κ ρ J w L : ℝ) [Fact (0 < T)] (g z γ : ℂ)
    (U V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (A B : ℕ → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hA : ∀ f hf β r, Tendsto (fun n => VectorMeasure.etvDist (U f hf β (r+1)) (A n f hf β (r+1)))
      atTop (𝓝 0))
    (hB : ∀ f hf β r, Tendsto (fun n => VectorMeasure.etvDist (V f hf β (r+1)) (B n f hf β (r+1)))
      atTop (𝓝 0)) :
    let D (n f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
      else 0
    let M (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(U f hf β (r+1)-V f hf β (r+1)).variation)
      else 0
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal (ρ^f) * D n f) ≤
      ENNReal.ofReal (J*‖g‖*Real.exp (-w*Real.sqrt L))) →
    (∑' f, ENNReal.ofReal (ρ^f) * M f) ≤
      ENNReal.ofReal (J*‖g‖*Real.exp (-w*Real.sqrt L)) := by
  classical
  intro D M hCut
  have hK (f : ℕ) (hf : 2 ≤ f) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : (Fin f ⊕ Fin 0) → ℝ × ℝ, referenceUV_torusSteinerWeight T κ x ≤ ENNReal.ofReal B := by
    let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
    exact referencePlanar_torusSteinerWeight_bounded T κ
  choose K _ hK_le using hK
  let c (f r : ℕ) := ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ
  let k (f : ℕ) := ENNReal.ofReal (ρ^f)
  let W (f : ℕ) := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin 0) T κ
  let μ f hf β r := U f hf β (r+1) - V f hf β (r+1)
  let ν n f hf β r := A n f hf β (r+1) - B n f hf β (r+1)
  let E n f hf β r := ENNReal.ofReal (K f hf) * (μ f hf β r - ν n f hf β r).variation univ
  let p f r := if hf : 2 ≤ f then c f r * ∑ β, ∫⁻ x, W f x ∂(μ f hf β r).variation else 0
  let q n f r := if hf : 2 ≤ f then c f r * ∑ β, ∫⁻ x, W f x ∂(ν n f hf β r).variation else 0
  let e n f r := if hf : 2 ≤ f then c f r * ∑ β, E n f hf β r else 0
  have hE f hf β r : Tendsto (fun n => E n f hf β r) atTop (𝓝 0) := by
    have hD n : (μ f hf β r - ν n f hf β r).variation univ ≤
        VectorMeasure.etvDist (U f hf β (r+1)) (A n f hf β (r+1)) +
          VectorMeasure.etvDist (V f hf β (r+1)) (B n f hf β (r+1)) := by
      rw [show μ f hf β r - ν n f hf β r =
        (U f hf β (r+1) - A n f hf β (r+1)) - (V f hf β (r+1) - B n f hf β (r+1)) by
          dsimp only [μ, ν]; abel]
      exact (VectorMeasure.variation_sub_le _).trans (Measure.add_apply _ _ univ).le
    have h := (hA f hf β r).add (hB f hf β r)
    rw [zero_add] at h
    have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hD
    simpa only [E, mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  have he n f r : p f r ≤ q n f r + e n f r := by
    by_cases hf : 2 ≤ f
    · simp only [p, q, e, dite_eq_left hf, ← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun β _ =>
        weightedVariation_le_cutoff_add_error (W f) _ (hK_le f hf)
          _ _)
    · simp [p, q, e, hf]
  have hlim f r : Tendsto (fun n => e n f r) atTop (𝓝 0) := by
    by_cases hf : 2 ≤ f
    · simpa only [e, dite_eq_left hf, Finset.sum_const_zero, mul_zero] using
        (ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun β _ => hE f hf β r)
          (Or.inr enorm_ne_top : (∑ _β : Fin f → Bool × Bool, (0 : ℝ≥0∞)) ≠ 0 ∨ c f r ≠ ⊤))
    · simp [e, hf]
  have hM f : M f = ∑' r, p f r := by
    by_cases hf : 2 ≤ f <;> simp [M, p, μ, W, c, hf]
  have hD n f : D n f = ∑' r, q n f r := by
    by_cases hf : 2 ≤ f <;> simp [D, q, ν, W, c, hf]
  let target := ENNReal.ofReal (J*‖g‖*Real.exp (-w*Real.sqrt L))
  have hfinite (F R : Finset ℕ) : (∑ f ∈ F, k f * ∑ r ∈ R, p f r) ≤ target := by
    have h := tendsto_finsetSum F fun f _ =>
      ENNReal.Tendsto.const_mul (tendsto_finsetSum R fun r _ => hlim f r)
        (Or.inr ENNReal.ofReal_ne_top : (∑ _r ∈ R, (0 : ℝ≥0∞)) ≠ 0 ∨ k f ≠ ⊤)
    simp only [Finset.sum_const_zero, mul_zero] at h
    have hb := (tendsto_const_nhds (x := target)).add h
    rw [add_zero] at hb
    apply ge_of_tendsto hb
    filter_upwards [hCut] with n hn
    calc
      _ ≤ ∑ f ∈ F, k f * (∑ r ∈ R, (q n f r + e n f r)) :=
        Finset.sum_le_sum fun f _ => mul_le_mul' le_rfl (Finset.sum_le_sum fun r _ => he n f r)
      _ = (∑ f ∈ F, k f * ∑ r ∈ R, q n f r) + ∑ f ∈ F, k f * ∑ r ∈ R, e n f r := by
        simp only [Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        refine le_trans (Finset.sum_le_sum fun f _ => mul_le_mul' le_rfl (ENNReal.sum_le_tsum R)) ?_
        simp only [← hD]
        exact (ENNReal.sum_le_tsum F).trans hn
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  simp only [hM]
  have hRow (f : ℕ) : HasSum (p f) (∑' r, p f r) := ENNReal.summable.hasSum
  refine le_of_tendsto (tendsto_finsetSum F fun f _ =>
    ENNReal.Tendsto.const_mul (hRow f) (Or.inr ENNReal.ofReal_ne_top : (∑' r, p f r) ≠ 0 ∨ k f ≠ ⊤)) ?_
  exact Eventually.of_forall (hfinite F)

/-- The planar cutoff coefficients converge to the prescribed fixed plane
measure when it is the volume limit of the finite-period cutoff limits. -/
theorem wardFixedPlane_cutoff_tendsto_of_geometric {Side X : Type*} [MeasurableSpace X]
    {l : Filter Side} [l.NeBot]
    (W : Side → ℕ → VectorMeasure X ℂ) (U : Side → VectorMeasure X ℂ)
    (P : ℕ → VectorMeasure X ℂ) (V : VectorMeasure X ℂ) (A θ : ℝ≥0∞)
    (hA : A ≠ ⊤) (hθ : θ < 1)
    (hUV : ∀ L N, VectorMeasure.etvDist (W L N) (U L) ≤ A*θ^N)
    (hP : ∀ N (η : ℝ≥0∞), 0 < η → ∀ᶠ L in l, VectorMeasure.etvDist (P N) (W L N) ≤ η)
    (hV : Tendsto (fun L => VectorMeasure.etvDist (U L) V) l (𝓝 0)) :
    Tendsto (fun n => VectorMeasure.etvDist V (P n)) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, hU⟩ := TiltedIsing.Impl.Reference.uniform_volume_limit_of_geometric
    (fun (_ : Unit) => W) (fun _ => U) (fun _ => P) A θ hA hθ (fun _ => hUV)
    (fun n η hη => (hP n η hη).mono fun _ h _ => h)
  have hQVol : Tendsto (fun L => VectorMeasure.etvDist (U L) (Q ())) l (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun η hη => (hU η hη).mono fun _ h => h ()
  have hzero : VectorMeasure.etvDist V (Q ()) = 0 := by
    have hlim := hV.add hQVol
    rw [zero_add] at hlim
    refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun L => ?_)) zero_le
    rw [VectorMeasure.etvDist_comm (U L) V]
    exact VectorMeasure.etvDist_triangle V (U L) (Q ())
  rw [(VectorMeasure.etvDist_eq_zero_iff _ _).mp hzero]
  have hb : (2*A)*(1-θ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hA)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hθ).ne')
  have hlim := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hb)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (fun n => by rw [VectorMeasure.etvDist_comm]; exact hQ () n)

end TiltedIsing.Impl.RG.Weak51.WardMerger
