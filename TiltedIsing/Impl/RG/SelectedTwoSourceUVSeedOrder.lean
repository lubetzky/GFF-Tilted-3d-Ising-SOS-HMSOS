-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PlaneShellCard
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.RG.ReferencePlanarCoefficientTransfer
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import Mathlib.Tactic

/-! # Calibrated positive-field UV seed orders in real period -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Each positive-field, two-source order of the calibrated UV seed
has a fixed-period cutoff limit and a real-period plane limit in total
variation. The amplitudes (c(0,chi_0)) and (c(1,chi_1)) specify the
two ordered profiles before the chirality-resolved UV coefficients are
combined. -/
theorem packet8_twoSourceUVSeedOrder_iteratedVariation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (t : NativeUVC3TopDilation)
    {f : ℕ} (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (a : Fin f ⊕ Fin 2)
    (c : Fin 2 → Bool → ℂ) (r : ℕ) :
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    let C (χ : Fin 2 → Bool) := (2 : ℂ) * ((g : ℂ) / P.discriminant)^r *
      ∏ l, c l (χ l) /
        ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g (if χ l then 1 else -1))
    let W (L : ℝ) (hL : 1 ≤ s*L) (M : ℕ) :=
      have hT : 0 < s*L := zero_lt_one.trans_le hL
      letI : Fact (0 < s*L) := ⟨hT⟩
      ∑ χ : Fin 2 → Bool, C χ • nativeUVC3TopCoefficient (s*L) s hT
        (packet7InitialRadius_half_pos D) t 0 M r χ α a
    ∃ (U : ℝ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
      (V : VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ L hL, Tendsto (fun M => VectorMeasure.etvDist (W L hL M) (U L)) atTop (𝓝 0)) ∧
      Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0) := by
  classical
  intro s P C W
  let X := (Fin f ⊕ Fin 2) → ℝ × ℝ
  let K : Set ℝ := {s}
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hK : IsCompact K := isCompact_singleton
  have hpos : K ⊆ Ioi 0 := singleton_subset_iff.mpr hs
  let w : K := ⟨s, rfl⟩
  let e : ℝ := (64 * Real.sqrt 1000)⁻¹
  have he : 0 < e := by positivity
  have hsmall : Real.sqrt 1000 * e ≤ 1/64 := by
    dsimp only [e]
    have hp : 0 < Real.sqrt (1000 : ℝ) := by positivity
    field_simp
    exact le_rfl
  obtain ⟨κ, hκ, γ, hγ, H⟩ :=
    nativeUVC3Top_positiveCoefficient_iterated_on_compact K hK hpos e he hsmall t
  have hWeight {Y : Type} [PseudoMetricSpace Y] (y : (Fin f ⊕ Fin 2) → Y) :
      1 ≤ nativeUVWeight κ y := by
    let S := Finset.univ.image y
    have hS : S.Nonempty := ⟨y a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hlen : 0 ≤ nativeUVTreeLength S :=
      (referenceUV_steinerLength_nonneg S hS).trans
        (referenceUV_steinerLength_le_nativeUVTreeLength S hS)
    unfold nativeUVWeight
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Metric.diam_nonneg (s := (S : Set Y))]))
      (Real.one_le_exp (mul_nonneg hκ.le hlen))
  choose U V A hA hUV hPlane using fun χ : Fin 2 → Bool => H 0 2 f hf χ α a
  let liftU (χ : Fin 2 → Bool) (L : ℝ) : VectorMeasure X ℂ :=
    if hL : 1 ≤ s*L then U χ w ⟨s*L, hL⟩ r else 0
  let liftV (χ : Fin 2 → Bool) : VectorMeasure X ℂ := V χ w r
  have hSum {I : Type} (l : Filter I) (u : I → (Fin 2 → Bool) → VectorMeasure X ℂ)
      (v : (Fin 2 → Bool) → VectorMeasure X ℂ)
      (h : ∀ χ, Tendsto (fun z => VectorMeasure.etvDist (u z χ) (v χ)) l (𝓝 0)) :
      Tendsto (fun z => VectorMeasure.etvDist (∑ χ, C χ • u z χ) (∑ χ, C χ • v χ)) l (𝓝 0) := by
    have hmaj : Tendsto (fun z => ∑ χ, ‖C χ‖ₑ * VectorMeasure.etvDist (u z χ) (v χ)) l (𝓝 0) := by
      have hm (χ : Fin 2 → Bool) :=
        ENNReal.Tendsto.const_mul (h χ) (Or.inr (enorm_ne_top (x := C χ)))
      simp only [mul_zero] at hm
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun χ _ => hm χ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun _ => zero_le)
    intro z
    dsimp only [VectorMeasure.etvDist]
    rw [← Finset.sum_sub_distrib]
    have hb := referencePlanar_variation_finsetSum_univ_le Finset.univ
      (fun χ => C χ • u z χ - C χ • v χ)
    refine hb.trans_eq (Finset.sum_congr rfl fun χ _ => ?_)
    rw [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply]
    rfl
  refine ⟨fun L => ∑ χ, C χ • liftU χ L, ∑ χ, C χ • liftV χ, ?_, ?_⟩
  · intro L hL
    let T := s*L
    let ℓ : {L : ℝ // 1 ≤ L} := ⟨T, hL⟩
    let hT : 0 < T := zero_lt_one.trans_le hL
    letI : Fact (0 < T) := ⟨hT⟩
    let u (M : ℕ) (χ : Fin 2 → Bool) :=
      nativeUVC3TopCoefficient T s hT hs t 0 M r χ α a
    change Tendsto (fun M => VectorMeasure.etvDist (∑ χ, C χ • u M χ)
      (∑ χ, C χ • liftU χ L)) atTop (𝓝 0)
    refine hSum atTop u (fun χ => liftU χ L) ?_
    intro χ
    let G := ENNReal.ofReal γ ^ r
    have hG : G ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr hγ).ne')
    have hg : G ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hbound (M : ℕ) :
        VectorMeasure.etvDist (u M χ) (liftU χ L) ≤ G⁻¹ * (A χ) * (3/4 : ℝ≥0∞)^M := by
      have hi := hUV χ w ℓ t M (Nat.zero_le M)
      simp only [Nat.sub_zero] at hi
      have hterm := (ENNReal.le_tsum r).trans hi
      have hb : G * VectorMeasure.etvDist (u M χ) (liftU χ L) ≤
          A χ * (3/4 : ℝ≥0∞)^M := by
        refine le_trans ?_ hterm
        rw [VectorMeasure.etvDist_comm]
        unfold VectorMeasure.etvDist
        rw [show liftU χ L = U χ w ℓ r from dite_eq_left hL, ← lintegral_one]
        apply mul_le_mul' le_rfl
        exact lintegral_mono fun x => hWeight _
      have hscaled := mul_le_mul' (le_refl G⁻¹) hb
      rw [← mul_assoc, ENNReal.inv_mul_cancel hG hg, one_mul, ← mul_assoc] at hscaled
      exact hscaled
    have hθ : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).mp
      norm_num [ENNReal.toReal_div]
    have hK' : G⁻¹ * A χ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hG) (hA χ)
    have hlimit := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hK')
    rw [mul_zero] at hlimit
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
      (fun _ => zero_le) hbound
  · apply hSum
    intro χ
    apply ENNReal.tendsto_nhds_zero.mpr
    intro η hη
    let δ := min η 1
    have hδ : 0 < δ := lt_min hη zero_lt_one
    have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨lower, hlower⟩ := eventually_atTop.mp (hPlane χ r (δ/2)
      (ENNReal.div_pos hδ.ne' (by norm_num)))
    have hSide : Tendsto (fun L : ℝ => s*L) atTop atTop := tendsto_id.const_mul_atTop hs
    filter_upwards [hSide.eventually_ge_atTop lower.val] with L hL
    have hsL : 1 ≤ s*L := lower.property.trans hL
    have hp := hlower ⟨s*L, hsL⟩ hL w
    have hhalf : δ / 2 < η :=
      (ENNReal.half_lt_self hδ.ne' hδtop).trans_le (min_le_left _ _)
    have heq : liftU χ L = U χ w ⟨s*L, hsL⟩ r := dite_eq_left hsL
    rw [heq]
    exact (hp.trans_lt hhalf).le

end TiltedIsing.Impl.RG.Weak51
