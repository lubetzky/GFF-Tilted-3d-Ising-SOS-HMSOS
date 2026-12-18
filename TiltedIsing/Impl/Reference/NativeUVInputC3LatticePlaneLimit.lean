-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

/-! # Passing the pinned C.3 variation bound to the plane

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. The uniform upper-cutoff error allows a
cofinal diagonal for lower semicontinuity of the plane norm. The
identification of the limiting coefficients still uses the iterated
cutoff and volume limits.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A diagonal of the torus coefficients converges to the same pinned
plane measure as the iterated procedure. The order, word and width
are fixed in the total variation convergence. -/
theorem nativeUVC3Top_planeDiagonal_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (t : NativeUVC3TopDilation) :
    ∃ κ > 0, ∃ γ > 0, ∀ (f m : ℕ) (_ : 2 ≤ f)
      (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m),
      let X := (Fin f ⊕ Fin m) → ℝ × ℝ
      let Side := {L : ℝ // 1 ≤ L}
      let W (w : K) (L : Side) (top : NativeUVC3TopDilation) (M r : ℕ) :=
        let hL := zero_lt_one.trans_le L.property
        letI : Fact (0 < L.val) := ⟨hL⟩
        nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ) (V : K → ℕ → VectorMeasure X ℂ)
        (A : ℝ≥0∞), A ≠ ⊤ ∧
        (∀ (w : K) (L : Side) top M,
          let hL := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, ENNReal.ofReal γ ^ r * ∫⁻ x,
            nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
              (U w L r - W w L top M r).variation) ≤ A * (3/4 : ℝ≥0∞)^M) ∧
        (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
          VectorMeasure.etvDist (U w L r) (V w r) ≤ η) ∧
        ∀ (w : K) (r : ℕ),
          let L (k : ℕ) : Side := ⟨referencePlanar_side k, by
            unfold referencePlanar_side
            exact le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
          Tendsto (fun k => VectorMeasure.etvDist (V w r) (W w (L k) t k r))
            atTop (𝓝 0) := by
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_positiveCoefficient_iterated_on_compact
    K hK hpos ε hε hsmall t
  refine ⟨κ,hκ,γ,hγ,?_⟩
  intro f m hf χ α j X Side W
  obtain ⟨U,V,A,hA,hU,hV⟩ := H 0 m f hf χ α j
  have hU' (w : K) (L : Side) top M :
      let hL := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      (∑' r, ENNReal.ofReal γ ^ r * ∫⁻ x,
        nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
          (U w L r - W w L top M r).variation) ≤ A * (3/4 : ℝ≥0∞)^M := by
    simpa only [Nat.sub_zero] using hU w L top M (Nat.zero_le M)
  refine ⟨U,V,A,hA,hU',hV,?_⟩
  intro w r L
  have hLt : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop a.val] with k hk
    exact hk
  let g := ENNReal.ofReal γ ^ r
  have hg : g ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hgt : g ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by
    have ht : θ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.ofNat_ne_top) (by norm_num)
    apply (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mp
    norm_num [θ, ENNReal.toReal_div]
  have hUerr (k : ℕ) : VectorMeasure.etvDist (U w (L k) r) (W w (L k) t k r) ≤
      (g⁻¹ * A) * θ^k := by
    letI : Fact (0 < (L k).val) := ⟨zero_lt_one.trans_le (L k).property⟩
    let D := (U w (L k) r - W w (L k) t k r).variation
    have hterm : g * VectorMeasure.etvDist (U w (L k) r) (W w (L k) t k r) ≤ A * θ^k := by
      refine (mul_le_mul' le_rfl ?_).trans ((ENNReal.le_tsum r).trans (hU' w (L k) t k))
      change D univ ≤ _
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have h := mul_le_mul' (le_refl (a := g⁻¹)) hterm
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hg hgt, one_mul, ← mul_assoc] at h
  have hUlim : Tendsto (fun k => VectorMeasure.etvDist (U w (L k) r) (W w (L k) t k r))
      atTop (𝓝 0) := by
    have hconst : g⁻¹ * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hg) hA
    have hrate := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hconst)
    rw [mul_zero] at hrate
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate
      (fun _ => zero_le) hUerr
  have hVlim : Tendsto (fun k => VectorMeasure.etvDist (V w r) (U w (L k) r)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ h => (not_lt_zero h).elim, fun a ha => ?_⟩
    let b := min 1 (a / 2)
    have hb : 0 < b := lt_min zero_lt_one (ENNReal.half_pos ha.ne')
    have hba : b < a := by
      by_cases ht : a = ⊤
      · exact (min_le_left _ _).trans_lt (ht ▸ ENNReal.one_lt_top)
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self ha.ne' ht)
    filter_upwards [hLt.eventually (hV r b hb)] with k hk
    rw [VectorMeasure.etvDist_comm]
    exact (hk w).trans_lt hba
  have hsum := hVlim.add hUlim
  rw [zero_add] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun _ => VectorMeasure.etvDist_triangle _ _ _)

/-- Total-variation convergence preserves the zero anchor, including
for mass on the coincidence diagonals. -/
theorem nativeUVC3_pin_of_etvDist_tendsto
    {I : Type*} [Fintype I] (j : I)
    (W : ℕ → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hW : ∀ k, ∀ᵐ x ∂(W k).variation, x j = 0)
    (hV : Tendsto (fun k => VectorMeasure.etvDist V (W k)) atTop (𝓝 0)) :
    ∀ᵐ x ∂V.variation, x j = 0 := by
  rw [ae_iff]
  let S : Set (I → ℝ × ℝ) := {x | ¬ x j = 0}
  change V.variation S = 0
  apply le_antisymm _ bot_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro η hη
  obtain ⟨k, hk⟩ := (hV.eventually (gt_mem_nhds hη)).exists
  have hzero : (W k).variation S = 0 := ae_iff.mp (hW k)
  calc
    V.variation S = ((V - W k) + W k).variation S := by rw [sub_add_cancel]
    _ ≤ (V - W k).variation S + (W k).variation S := VectorMeasure.variation_add_le S
    _ ≤ VectorMeasure.etvDist V (W k) := by
      rw [hzero, add_zero]
      exact measure_mono (subset_univ _)
    _ ≤ η := hk.le

/-- The plane coefficient inherits the compact-width torus variation
bound. The torus geometry is used on each bounded configuration
before removing the spatial restriction. -/
theorem nativeUVC3_planeSteinerMass_le_liminf
    {I : Type*} [Fintype I] [Nonempty I] (c : ℝ) (hc : 0 ≤ c)
    (W : ℕ → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hV : Tendsto (fun k => VectorMeasure.etvDist V (W k)) atTop (𝓝 0)) :
    (∫⁻ x, referencePlanar_steinerWeight c x ∂V.variation) ≤
      liminf (fun k =>
        let L := referencePlanar_side k
        letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
        ∫⁻ x, nativeUVWeight (2*c) (referenceUV_toSquareTorus L ∘ x) ∂(W k).variation) atTop := by
  apply referencePlanar_lintegral_variation_le_liminf W V hV _
    (referencePlanar_steinerWeight_measurable c) _ _ boxes_measurableSet boxes_mono boxes_cover
    (referencePlanar_steinerWeight_bdd c)
  intro R
  filter_upwards [referencePlanar_steinerWeight_eventually_le (I := I) c hc R] with k hk x hx
  letI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
  exact (hk x hx).trans (referenceUV_torusSteinerWeight_le_nativeUVWeight _ c hc x)

end TiltedIsing.Impl.Reference
