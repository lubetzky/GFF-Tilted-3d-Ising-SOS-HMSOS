-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import TiltedIsing.Impl.Reference.NativeUVInputWeightBounds
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # Local weighted plane limits of the positive-field band

See the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. The empty unit band vanishes at every coupling order
above one. The uniform cutoff estimate thus gives a common absolute
tail with one extra coupling reserve for the outer volume limit.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem local_weight_le_etvDist {I : Type*} [Fintype I] [Nonempty I]
    (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (μ ν : VectorMeasure (I → ℝ × ℝ) ℂ) :
    (∫⁻ x in Metric.closedBall 0 R, nativeUVWeight c x ∂(μ-ν).variation) ≤
      ENNReal.ofReal ((1+2*R)^2*Real.exp (c*(Fintype.card I : ℝ)*Real.sqrt (2*R))) *
        VectorMeasure.etvDist μ ν := by
  classical
  let A := ENNReal.ofReal ((1+2*R)^2*Real.exp (c*(Fintype.card I : ℝ)*Real.sqrt (2*R)))
  have hw (x : I → ℝ × ℝ) (hx : x ∈ Metric.closedBall 0 R) : nativeUVWeight c x ≤ A := by
    apply nativeUVWeight_le_of_diam _ _ hc
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hi : dist (x i) 0 ≤ R := (dist_le_pi_dist x 0 i).trans (Metric.mem_closedBall.mp hx)
    have hj : dist (x j) 0 ≤ R := (dist_le_pi_dist x 0 j).trans (Metric.mem_closedBall.mp hx)
    have h := dist_triangle_right (x i) (x j) 0
    linarith
  refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet (fun _ hx => hw _ hx)).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact mul_le_mul' le_rfl (measure_mono (subset_univ _))

private theorem eventually_summed_of_geometric {Width Side : Type*} (l : Filter Side)
    (E : Width → Side → ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hfinite : ∀ r η, 0 < η → ∀ᶠ L in l, ∀ w, E w L r ≤ η)
    (htail : ∀ w L r, 2 ≤ r → E w L r ≤ B*(2⁻¹ : ℝ≥0∞)^r) :
    ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ L in l, ∀ w, (∑' r, E w L r) < η := by
  let b (r : ℕ) := B*(2⁻¹ : ℝ≥0∞)^r
  have hsum : (∑' r, b r) ≠ ⊤ := by
    unfold b
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top hB (by norm_num)
  intro η hη
  let τ := min 1 (η/2)
  have hτ : 0 < τ := lt_min zero_lt_one (ENNReal.half_pos hη.ne')
  have hτη : τ < η := by
    by_cases h : η = ⊤
    · exact (min_le_left _ _).trans_lt (by simp [h])
    · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self hη.ne' h)
  let δ := τ/2
  have hδ : 0 < δ := ENNReal.half_pos hτ.ne'
  have ht : Tendsto (fun s : Finset ℕ => ∑' r : ↥(s : Set ℕ)ᶜ, b r) atTop (𝓝 0) :=
    ENNReal.tendsto_tsum_compl_atTop_zero hsum
  obtain ⟨s,hs⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hδ))
  let t := s ∪ Finset.range 2
  have hst : s ≤ t := Finset.subset_union_left
  have htt := hs t hst
  let e (L : Side) (r : ℕ) := ⨆ w, E w L r
  have he (r : ℕ) : Tendsto (fun L => e L r) l (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun _ h => (not_lt_zero h).elim, fun ε h => ?_⟩
    let d := min 1 (ε/2)
    have hd : 0 < d := lt_min zero_lt_one (ENNReal.half_pos h.ne')
    have hde : d < ε := by
      by_cases ht : ε = ⊤
      · exact (min_le_left _ _).trans_lt (by simp [ht])
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self h.ne' ht)
    filter_upwards [hfinite r d hd] with L hL
    exact (iSup_le hL).trans_lt hde
  have hhead : Tendsto (fun L => ∑ r ∈ t, e L r) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum t (fun r _ => he r)
  filter_upwards [hhead.eventually (gt_mem_nhds hδ)] with L hL w
  rw [← ENNReal.sum_add_tsum_compl t]
  have hh : (∑ r ∈ t, E w L r) ≤ δ :=
    (Finset.sum_le_sum fun r _ => le_iSup (E · L r) w).trans hL.le
  have ht' : (∑' r : ↥(t : Set ℕ)ᶜ, E w L r) ≤ δ := by
    refine (ENNReal.tsum_le_tsum fun (r : ↥(t : Set ℕ)ᶜ) => htail w L r ?_).trans htt.le
    by_contra! hr
    exact r.property (Finset.mem_union_right _ (Finset.mem_range.mpr hr))
  exact ((add_le_add hh ht').trans_eq (ENNReal.add_halves τ)).trans_lt hτη

private theorem weighted_difference_le_of_tails {Width Side X : Type*} [MeasurableSpace X]
    (l : Filter Side) [NeBot l] (U : Width → Side → ℕ → VectorMeasure X ℂ)
    (V : Width → ℕ → VectorMeasure X ℂ) (G A : ℝ≥0∞) (hG : G ≠ 0) (hG' : G ≠ ⊤)
    (habs : ∀ w L r, 2 ≤ r → G^r * VectorMeasure.etvDist (U w L r) 0 ≤ A)
    (hV : ∀ r η, 0 < η → ∀ᶠ L in l, ∀ w, VectorMeasure.etvDist (U w L r) (V w r) ≤ η)
    (wgt : X → ℝ≥0∞) (s : Set X) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hA : A ≠ ⊤)
    (hlocal : ∀ μ ν : VectorMeasure X ℂ, (∫⁻ x in s, wgt x ∂(μ-ν).variation) ≤
      B * VectorMeasure.etvDist μ ν) :
    ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ L in l, ∀ w,
      (∑' r, (G/2)^r * ∫⁻ x in s, wgt x ∂(U w L r - V w r).variation) < η := by
  let E w L r := (G/2)^r * ∫⁻ x in s, wgt x ∂(U w L r - V w r).variation
  have hE w L r : E w L r ≤
      ((G/2)^r*B) * VectorMeasure.etvDist (U w L r) (V w r) :=
    (mul_le_mul' le_rfl (hlocal _ _)).trans_eq (by rw [mul_assoc])
  have hfinite (r : ℕ) (η : ℝ≥0∞) (hη : 0 < η) : ∀ᶠ L in l, ∀ w, E w L r ≤ η := by
    let a := (G/2)^r*B
    have ha : 1+a ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num,
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.div_ne_top hG' (by norm_num))) hB⟩
    have hb : 1+a ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
    have hη' : 0 < η/(1+a) := ENNReal.div_pos hη.ne' ha
    filter_upwards [hV r _ hη'] with L hL w
    calc
      E w L r ≤ a * VectorMeasure.etvDist (U w L r) (V w r) := hE w L r
      _ ≤ (1+a)*(η/(1+a)) := mul_le_mul' le_add_self (hL w)
      _ = η := by rw [mul_comm, ENNReal.div_mul_cancel hb ha]
  have habsV (w : Width) (r : ℕ) (hr : 2 ≤ r) :
      G^r * VectorMeasure.etvDist (V w r) 0 ≤ 1+A := by
    have hg : G^r ≠ 0 := pow_ne_zero _ hG
    have hgt : G^r ≠ ⊤ := ENNReal.pow_ne_top hG'
    obtain ⟨L,hL⟩ := (hV r (G^r)⁻¹ (ENNReal.inv_pos.mpr hgt)).exists
    have htri := VectorMeasure.etvDist_triangle (V w r) (U w L r) 0
    rw [VectorMeasure.etvDist_comm (V w r) (U w L r)] at htri
    calc
      _ ≤ G^r * (VectorMeasure.etvDist (U w L r) (V w r) + VectorMeasure.etvDist (U w L r) 0) :=
        mul_le_mul' le_rfl htri
      _ ≤ _ := by
        rw [mul_add]
        refine add_le_add ((mul_le_mul' le_rfl (hL w)).trans_eq ?_) (habs w L r hr)
        exact ENNReal.mul_inv_cancel hg hgt
  refine eventually_summed_of_geometric l E (B*(A+(1+A)))
    (ENNReal.mul_ne_top hB (ENNReal.add_ne_top.mpr ⟨hA, ENNReal.add_ne_top.mpr ⟨by norm_num,hA⟩⟩))
    hfinite ?_
  intro w L r hr
  have htri := VectorMeasure.etvDist_triangle (U w L r) 0 (V w r)
  rw [VectorMeasure.etvDist_zero_left, ← VectorMeasure.etvDist_zero_right] at htri
  have hmass : G^r * VectorMeasure.etvDist (U w L r) (V w r) ≤ A+(1+A) := by
    refine (mul_le_mul' le_rfl htri).trans ?_
    rw [mul_add]
    exact add_le_add (habs w L r hr) (habsV w r hr)
  calc
    _ ≤ (G/2)^r*B*VectorMeasure.etvDist (U w L r) (V w r) := hE w L r
    _ = B*(2⁻¹ : ℝ≥0∞)^r*(G^r*VectorMeasure.etvDist (U w L r) (V w r)) := by
      rw [div_eq_mul_inv, mul_pow]
      ac_rfl
    _ ≤ B*(2⁻¹ : ℝ≥0∞)^r*(A+(1+A)) := mul_le_mul' le_rfl hmass
    _ = _ := by ac_rfl

/-- The positive-field coefficients satisfy the full compact-width
iterated limit in the native norm. The same coefficient limits work at
every upper dilation, which remains fixed in the finite-cutoff plane
comparison. The extra factor (1/2) in the coupling radius pays the
orders of the local weighted volume limit. -/
theorem nativeUVC3Top_positive_local_iterated_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (t : NativeUVC3TopDilation) :
    ∃ κ > 0, ∃ γ > 0, ∀ (h q f : ℕ), 2 ≤ f →
      ∀ (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q),
        NativeUVC3UniformIteratedLimit (Width := K) γ
          (fun L hL x =>
            letI : Fact (0 < L) := ⟨lt_of_lt_of_le (by norm_num) hL⟩
            nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x))
          (nativeUVWeight κ)
          (fun w t L hL M r =>
            let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
            letI : Fact (0 < L) := ⟨hp⟩
            nativeUVC3TopCoefficient L w hp (hpos w.property) t h (max h M) r χ α j) := by
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_positiveCoefficient_iterated_on_compact K hK hpos ε hε hsmall t
  refine ⟨κ,hκ,γ/2,half_pos hγ,?_⟩
  intro h q f hf χ α j
  obtain ⟨U,V,A,hA,hU,hV⟩ := H h q f hf χ α j
  let G := ENNReal.ofReal γ
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hG' : G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hradius : ENNReal.ofReal (γ/2) = G/2 := by
    unfold G
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  let side (L : ℝ) (hL : 8 ≤ L) : {L : ℝ // 1 ≤ L} := ⟨L,(by norm_num : (1 : ℝ) ≤ 8).trans hL⟩
  refine ⟨fun w L hL => U w (side L hL),V,?_ ,?_⟩
  · intro L hL η hη
    have hθ : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hconv : Tendsto (fun N : ℕ => A*(3/4 : ℝ≥0∞)^N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hA)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hconv.eventually (gt_mem_nhds hη))
    refine ⟨h+N,fun M hM w top => ?_⟩
    have hM' : h ≤ M := by omega
    simp only [max_eq_right hM']
    letI : Fact (0 < L) := ⟨lt_of_lt_of_le (by norm_num) hL⟩
    refine ((ENNReal.tsum_le_tsum fun r => ?_).trans (hU w (side L hL) top M hM')).trans_lt
      (hN (M-h) (by omega))
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ γ/2)]
    refine mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith)) _) ?_
    rw [← neg_sub, VectorMeasure.variation_neg]
  · intro R hR η hη
    let slots : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
    let B := ENNReal.ofReal ((1+2*R)^2*Real.exp (κ*(Fintype.card (Fin f ⊕ Fin q) : ℝ)*Real.sqrt (2*R)))
    have habs (w : K) (L : {L : ℝ // 1 ≤ L}) (r : ℕ) (hr : 2 ≤ r) :
        G^r * VectorMeasure.etvDist (U w L r) 0 ≤ A := by
      let hL := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      obtain ⟨_,_,_,_,_,_,hp⟩ :=
        nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
      have hz := nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (r := r)
        (by omega : 2 ≤ r+q) L w hL (hpos w.property) (hp L hL L.property).continuous h χ α j
      have hterm := (ENNReal.le_tsum r).trans (hU w L unit h le_rfl)
      rw [Nat.sub_self, pow_zero, mul_one] at hterm
      refine (mul_le_mul' le_rfl ?_).trans hterm
      rw [show nativeUVC3TopCoefficient L w hL (hpos w.property) unit h h r χ α j = 0 from hz]
      unfold VectorMeasure.etvDist
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hlocal := weighted_difference_le_of_tails atTop U V G A hG hG' habs hV
      (nativeUVWeight κ) (Metric.closedBall 0 R) B ENNReal.ofReal_ne_top hA
      (local_weight_le_etvDist κ R hκ.le hR.le) η hη
    obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hlocal
    refine ⟨L₀,fun L hL hL' w => ?_⟩
    simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ γ/2), hradius] using
      hL₀ (side L hL) hL' w

end TiltedIsing.Impl.Reference
