-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderJetRealization
public import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
public import TiltedIsing.Impl.RG.ReferencePlanarLocalReadoutCentralLift
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # Weighted variation of the signed quartic Taylor coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem centerDisplacement_le
    {I : Type*} [Fintype I] (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ)
    (pin i : I) (x : I → ℝ × ℝ) :
    ‖referenceUV_wrapReanchor T pin x i‖ₑ *
      referenceUV_torusSteinerWeight T (κ/2) (referenceUV_wrapReanchor T pin x) ≤
      ENNReal.ofReal (2/κ^2) *
        referenceUV_torusSteinerWeight T κ (referenceUV_wrapReanchor T pin x) := by
  classical
  let y := referenceUV_wrapReanchor T pin x
  let q (i : I) := referenceUV_toSquareTorus T (y i)
  let S := Finset.univ.image q
  let n := referenceUV_steinerLength S
  have hS : S.Nonempty := ⟨q pin, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hn : 0 ≤ n := referenceUV_steinerLength_nonneg S hS
  have hp : y pin = 0 := by
    change referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x pin - x pin)) = 0
    rw [sub_self]
    exact referenceUV_squareCellLift_zero T
  have hdist : dist (q i) (q pin) = ‖y i‖ := by
    have hq : q pin = 0 := by
      change referenceUV_toSquareTorus T (y pin) = 0
      rw [hp]
      rfl
    rw [hq, dist_zero_right]
    change ‖referenceUV_toSquareTorus T (referenceUV_squareCellLift T _)‖ = _
    rw [referenceUV_squareCellLift_quotient]
    exact (referenceUV_squareCellLift_norm T Fact.out _).symm
  have hd : ‖y i‖ ≤ n^2 := by
    have h := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem q (Finset.mem_univ i))
      (Finset.mem_image_of_mem q (Finset.mem_univ pin))
    rw [hdist] at h
    exact (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hm : ‖y i‖ ≤ (2/κ^2)*Real.exp (κ*n) := by
    have h := Real.pow_div_factorial_le_exp (x := κ*n) (mul_nonneg hκ.le hn) 2
    norm_num [mul_pow] at h
    apply hd.trans
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hκ 2)).mpr
    nlinarith only [h]
  change ‖y i‖ₑ * ENNReal.ofReal (referenceUV_steinerWeight (κ/2) S) ≤
    ENNReal.ofReal (2/κ^2) * ENNReal.ofReal (referenceUV_steinerWeight κ S)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hm (by unfold referenceUV_steinerWeight; positivity)).trans_eq ?_
  unfold referenceUV_steinerWeight
  rw [show 2 * κ * referenceUV_steinerLength S = κ*n + 2*(κ/2)*n by unfold n; ring,
    Real.exp_add]
  ring

private theorem quarticJet_torus_pointwise
    (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ) (pin : Fin 4 ⊕ Fin 0)
    (i : (Fin 4 ⊕ Fin 0) × Fin 2) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    let u := referenceUV_wrapReanchor T pin
    let m (y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) := ![(u y i.1).1, (u y i.1).2] i.2
    ‖m x‖ₑ * referencePlanar_steinerWeight (κ/8) ((1/2 : ℝ) • u x) ≤
      ENNReal.ofReal (8/κ^2) * referenceUV_torusSteinerWeight T κ x := by
  intro u m
  let W (y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :=
    referencePlanar_steinerWeight (κ/8) ((1/2 : ℝ) • y)
  have hp : u x pin = 0 := by
    change referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x pin - x pin)) = 0
    rw [sub_self]
    exact referenceUV_squareCellLift_zero T
  have hc (l : Fin 4 ⊕ Fin 0) : ‖u x l‖ ≤ T/2 := by
    rw [show u x l = referenceUV_squareCellLift T (referenceUV_relativeTorusPositions T pin x l)
      from rfl, referenceUV_squareCellLift_norm T Fact.out, Prod.norm_def]
    apply max_le
    · simpa only [abs_of_pos (Fact.out : 0 < T)] using
        (AddCircle.norm_le_half_period (p := T) (Fact.out : 0 < T).ne'
          (x := (referenceUV_relativeTorusPositions T pin x l).1))
    · simpa only [abs_of_pos (Fact.out : 0 < T)] using
        (AddCircle.norm_le_half_period (p := T) (Fact.out : 0 < T).ne'
          (x := (referenceUV_relativeTorusPositions T pin x l).2))
  have hnorm : ‖m x‖ₑ ≤ ‖u x i.1‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases i with ⟨i,b⟩
    fin_cases b
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hW₀ : W (u x) ≤ 4 * referenceUV_torusSteinerWeight T (κ/2) (u x) := by
    refine (referencePlanar_p115_steinerWeight_smul_le (1/2 : ℝ) _ (by norm_num)
      (by norm_num) (by positivity) _).trans ?_
    have h := referencePlanar_centralSteinerWeight_le_torus pin T (κ/2) (by positivity)
      (u x) hp hc
    simpa only [Fintype.card_sum, Fintype.card_fin, add_zero, Nat.cast_ofNat, div_div,
      show (2 : ℝ)*4 = 8 by norm_num] using h
  calc
    _ ≤ ‖u x i.1‖ₑ * (4 * referenceUV_torusSteinerWeight T (κ/2) (u x)) :=
      mul_le_mul' hnorm hW₀
    _ = 4 * (‖u x i.1‖ₑ * referenceUV_torusSteinerWeight T (κ/2) (u x)) := by ac_rfl
    _ ≤ 4 * (ENNReal.ofReal (2/κ^2) * referenceUV_torusSteinerWeight T κ (u x)) :=
      mul_le_mul' le_rfl (centerDisplacement_le T κ hκ pin i.1 x)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        referenceUV_torusSteinerWeight_wrap]
      exact congrArg (fun q : ℝ => ENNReal.ofReal q * referenceUV_torusSteinerWeight T κ x)
        (by ring)

private theorem quarticJet_reanchor_mass_le
    (T κ : ℝ) [Fact (0 < T)] (pin : Fin 4 ⊕ Fin 0)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (∫⁻ x, referenceUV_torusSteinerWeight T κ x
      ∂(referenceUV_wrappedCoefficientReanchor T pin μ).variation) ≤
      ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le T pin μ) le_rfl).trans_eq ?_
  rw [lintegral_map (referenceUV_torusSteinerWeight_measurable T κ)
    (referenceUV_wrapReanchor_measurable T pin)]
  exact lintegral_congr (referenceUV_torusSteinerWeight_wrap T κ pin)

/-- Each first-order quartic Taylor measure has a period-independent
planar Steiner bound. The central lift spends a fixed part of the
torus exponent, and the displacement spends the remaining half.
The outgoing weight is evaluated at the halved receiving radius. -/
theorem selectedOrdinaryQuarticRead_halfRadius_mass_le
    (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ) (pin : Fin 4 ⊕ Fin 0)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (i : (Fin 4 ⊕ Fin 0) × Fin 2) :
    let η := referenceUV_wrappedCoefficientReanchor T pin μ
    let u := referenceUV_wrapReanchor T pin
    let m (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) := ![(u x i.1).1, (u x i.1).2] i.2
    let J := referencePlanar_p115_taylorJetMeasure 0 η u m
    (∫⁻ y, referencePlanar_steinerWeight (κ/8) ((1/2 : ℝ) • y) ∂J.variation) ≤
      ENNReal.ofReal (8/κ^2) * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  intro η u m J
  let W (y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :=
    referencePlanar_steinerWeight (κ/8) ((1/2 : ℝ) • y)
  let thisFinite : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T pin μ)
  have hu : Measurable u := referenceUV_wrapReanchor_measurable T pin
  have hm : Measurable m := by
    have hi := (measurable_pi_apply i.1).comp hu
    rcases i with ⟨i,b⟩
    fin_cases b
    · exact hi.fst
    · exact hi.snd
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable _).comp (show Measurable
      (fun y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ => (1/2 : ℝ) • y) by fun_prop)
  have hw : ∀ y, ∀ t ∈ Ioc (0 : ℝ) 1, W (t • y) ≤ W y := by
    intro y t ht
    change referencePlanar_steinerWeight _ ((1/2 : ℝ) • (t • y)) ≤
      referencePlanar_steinerWeight _ ((1/2 : ℝ) • y)
    rw [smul_comm (1/2 : ℝ) t]
    exact referencePlanar_p115_steinerWeight_smul_le t _ ht.1.le ht.2 (by positivity) _
  have hJet : (∫⁻ y, W y ∂J.variation) ≤ ∫⁻ x, ‖m x‖ₑ * W (u x) ∂η.variation :=
    referencePlanar_p115_taylorJetMeasure_weightedVariation_le 0 η u hu m hm W hW (fun x => hw (u x))
  calc
    _ ≤ ∫⁻ x, ‖m x‖ₑ * W (u x) ∂η.variation := hJet
    _ ≤ ∫⁻ x, ENNReal.ofReal (8/κ^2) * referenceUV_torusSteinerWeight T κ x ∂η.variation :=
      lintegral_mono (quarticJet_torus_pointwise T κ hκ pin i)
    _ = ENNReal.ofReal (8/κ^2) * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂η.variation :=
      lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable T κ)
    _ ≤ _ := mul_le_mul' le_rfl (quarticJet_reanchor_mass_le T κ pin μ)

private theorem halfPlanarSteinerWeight_le
    {I : Type*} [Fintype I] [Nonempty I] (κ : ℝ) (hκ : 0 ≤ κ)
    (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ ((1/2 : ℝ) • x) ≤
      referencePlanar_steinerWeight (3*κ/4) x := by
  classical
  let e : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
    ⟨fun p => (1/2 : ℝ) • p, fun p => (2 : ℝ) • p,
      fun p => by change (2 : ℝ) • ((1/2 : ℝ) • p) = p; rw [smul_smul]; norm_num,
      fun p => by change (1/2 : ℝ) • ((2 : ℝ) • p) = p; rw [smul_smul]; norm_num⟩
  let X := Finset.univ.image x
  let Y := X.map e.toEmbedding
  have hX : X.Nonempty := Finset.univ_nonempty.image x
  have he (p q : ℝ × ℝ) : dist (e p) (e q) ≤ (1/2)*dist p q := by
    change dist ((1/2 : ℝ) • p) ((1/2 : ℝ) • q) ≤ _
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num), le_refl]
  have hY : Finset.univ.image ((1/2 : ℝ) • x) = Y := by
    change Finset.univ.image ((1/2 : ℝ) • x) = X.map e.toEmbedding
    rw [show ((1/2 : ℝ) • x) = e ∘ x from rfl, ← Finset.image_image, Finset.map_eq_image]
    rfl
  have hd : Metric.diam (Y : Set (ℝ × ℝ)) ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    simp only [Y, Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ((he p q).trans (by linarith only [dist_nonneg (x := p) (y := q)])).trans
      (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hp hq)
  have hlen := referenceUV_steinerLength_map_le e (1/2) (by norm_num) he X hX
  have hr : Real.sqrt (1/2 : ℝ) ≤ 3/4 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have hlen' : referenceUV_steinerLength Y ≤ (3/4)*referenceUV_steinerLength X :=
    hlen.trans (mul_le_mul_of_nonneg_right hr (referenceUV_steinerLength_nonneg X hX))
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
  rw [hY]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hd]) 2)
    (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hlen' (show 0 ≤ 2*κ by positivity)]

/-- For a pinned planar quartic coefficient, halving the radius pays
the first displacement moment while preserving the spatial exponent.
The variation is of the same first-derivative measure used in the
quartic Taylor splitting. -/
theorem selectedOrdinaryQuarticJet_plane_halfRadius_mass_le
    (κ : ℝ) (hκ : 0 < κ) (pin : Fin 4 ⊕ Fin 0)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x pin = 0) (i : (Fin 4 ⊕ Fin 0) × Fin 2) :
    let m (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) := ![(x i.1).1, (x i.1).2] i.2
    let J := referencePlanar_p115_taylorJetMeasure 0 μ id m
    (∫⁻ y, referencePlanar_steinerWeight κ ((1/2 : ℝ) • y) ∂J.variation) ≤
      ENNReal.ofReal (8/κ^2) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
  classical
  intro m J
  let W (y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ ((1/2 : ℝ) • y)
  have hm : Measurable m := by
    have hi : Measurable (fun x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ => x i.1) :=
      measurable_pi_apply i.1
    rcases i with ⟨i,b⟩
    fin_cases b
    · exact hi.fst
    · exact hi.snd
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable _).comp (show Measurable
      (fun y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ => (1/2 : ℝ) • y) by fun_prop)
  have hw : ∀ y, ∀ t ∈ Ioc (0 : ℝ) 1, W (t • y) ≤ W y := by
    intro y t ht
    change referencePlanar_steinerWeight _ ((1/2 : ℝ) • (t • y)) ≤
      referencePlanar_steinerWeight _ ((1/2 : ℝ) • y)
    rw [smul_comm (1/2 : ℝ) t]
    exact referencePlanar_p115_steinerWeight_smul_le t _ ht.1.le ht.2 hκ.le _
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le 0 μ id
    measurable_id m hm W hW hw).trans ?_
  rw [← lintegral_const_mul _ (referencePlanar_steinerWeight_measurable κ)]
  apply lintegral_mono_ae
  filter_upwards [hpin] with x hx
  let X := Finset.univ.image x
  let n := referenceUV_steinerLength X
  have hn : 0 ≤ n := referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image x)
  have hd : ‖x i.1‖ ≤ n^2 := by
    have h := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem x (Finset.mem_univ i.1))
      (Finset.mem_image_of_mem x (Finset.mem_univ pin))
    rw [hx, dist_zero_right] at h
    exact (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hnorm : ‖m x‖ ≤ ‖x i.1‖ := by
    rcases i with ⟨i,b⟩
    fin_cases b
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hmoment : ‖m x‖ ≤ (8/κ^2)*Real.exp ((κ/2)*n) := by
    have h := Real.pow_div_factorial_le_exp (x := (κ/2)*n) (by positivity) 2
    norm_num [mul_pow] at h
    apply hnorm.trans (hd.trans ?_)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hκ 2)).mpr
    nlinarith only [h]
  change ‖m x‖ₑ * W x ≤ _
  refine (mul_le_mul' le_rfl (halfPlanarSteinerWeight_le κ hκ.le x)).trans ?_
  change ‖m x‖ₑ * ENNReal.ofReal (referenceUV_steinerWeight (3*κ/4) X) ≤
    ENNReal.ofReal (8/κ^2) * ENNReal.ofReal (referenceUV_steinerWeight κ X)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hmoment (by unfold referenceUV_steinerWeight; positivity)).trans_eq ?_
  unfold referenceUV_steinerWeight
  rw [show 2 * κ * referenceUV_steinerLength X = (κ/2)*n + 2*(3*κ/4)*n by unfold n; ring,
    Real.exp_add]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
