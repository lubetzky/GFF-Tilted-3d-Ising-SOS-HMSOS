-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeSampledLattice
import all TiltedIsing.Impl.Reference.NativeUVInputC3LatticeScaledRow
import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointReconstruction
import Mathlib.Tactic

/-! # Per-leg reconstruction in the torus comparison weight -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The input row is measured in the torus Steiner weight. Each external
reconstruction edge can use its planar weight by quotient nonexpansion. -/
theorem nativeJetTorusSampling_glue (T κ : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ)
    {I : Type*} [Fintype I] [Nonempty I] (w : ℝ × ℝ) (u y : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ y ≤
      referenceUV_torusSteinerWeight T κ u *
        ∏ i, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u i) (y i)) := by
  classical
  let Q := referenceUV_toSquareTorus T
  letI : DecidableEq (ReferenceUVSquareTorus T) := Classical.decEq _
  let x i := Q (w + u i)
  let z i := Q (y i)
  have hdist (a b : ℝ × ℝ) : dist (Q a) (Q b) ≤ dist a b := by
    dsimp only [Q]
    rw [dist_eq_norm, dist_eq_norm, ← referencePlanar_toSquareTorus_sub]
    exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
  have hweight (a : I → ℝ × ℝ) :
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => Q (a i))) =
        referenceUV_torusSteinerWeight T κ a := by
    let W (d : DecidableEq (ReferenceUVSquareTorus T)) :=
      ENNReal.ofReal (@referenceUV_steinerTupleWeight I (ReferenceUVSquareTorus T)
        _ _ d κ (fun i => Q (a i)))
    exact congrArg W (Subsingleton.elim (Classical.decEq _) (fun a b => instDecidableEqProd a b))
  have hx : ENNReal.ofReal (referenceUV_steinerTupleWeight κ x) =
      referenceUV_torusSteinerWeight T κ u := by
    let v := referenceUV_restoreLift T (Q w, u)
    have htranslate (i : I) : Q (v i) = x i := by
      have he : Q (v i) = Q (u i) + Q w := referenceUV_squareCellLift_quotient T _
      rw [he, add_comm]
      rfl
    rw [← funext htranslate, hweight v]
    exact referenceUV_torusSteinerWeight_restore T κ (Q w, u)
  have h := ENNReal.ofReal_le_ofReal (referenceUV_steinerTupleWeight_reconstruction_le κ hκ x z)
  rw [ENNReal.ofReal_mul (by unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight; positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity),
    hx, show ENNReal.ofReal (referenceUV_steinerTupleWeight κ z) =
      referenceUV_torusSteinerWeight T κ y from hweight y] at h
  refine h.trans (mul_le_mul' le_rfl (Finset.prod_le_prod' fun i _ => ?_))
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerEdgeWeight
  gcongr <;> exact hdist _ _

/-- The pinned reconstruction bound in the torus comparison weight. The
root pays the integral version of the row bound, and the other legs pay
the absolute lattice row bound. -/
theorem nativeJetSampledValue_torusWeight_le (s T κ : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ)
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (B : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (s • x) (s • rgIntegerDisplacement z)) * ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (n : ℕ) (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    (∑' y : RGAnchoredPositionTuple n,
      referenceUV_torusSteinerWeight T κ (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖referencePlanar_sampledValue k μ y.val‖ₑ) ≤
      B^(n+1) * ∫⁻ u, referenceUV_torusSteinerWeight T κ (fun i => s • u i) ∂μ.variation := by
  classical
  let X := Fin (n+1) → ℝ × ℝ
  let Y := RGAnchoredPositionTuple n
  let E (x y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • x) (s • y))
  let W (u : X) := referenceUV_torusSteinerWeight T κ (fun i => s • u i)
  let R (w : ℝ × ℝ) := E w 0 * ‖k w‖ₑ
  let F (w : ℝ × ℝ) (u : X) (i : Fin (n+1)) (z : ℤ × ℤ) :=
    E (w + u i) (rgIntegerDisplacement z) * ‖k (w + u i - rgIntegerDisplacement z)‖ₑ
  let G (y : Y) (p : (ℝ × ℝ) × X) :=
    W p.2 * ∏ i, F p.1 p.2 i (y.val i)
  have hE : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      referenceUV_steinerEdgeWeight κ (s • p.1) (s • p.2)) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable T κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s)
  have hR : Measurable R := ((hE.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal).mul hk.enorm
  have hG (y : Y) : Measurable (G y) := by
    apply (hW.comp measurable_snd).mul
    apply Finset.measurable_prod _
    intro i _
    have hi : Measurable (fun p : (ℝ × ℝ) × X => p.1 + p.2 i) :=
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
    exact ((hE.measurable.comp (hi.prodMk measurable_const)).ennreal_ofReal).mul
      ((hk.comp (hi.sub_const _)).enorm)
  have hglue (w : ℝ × ℝ) (u : X) (y : Y) :
      referenceUV_torusSteinerWeight T κ (fun i => s • rgIntegerDisplacement (y.val i)) ≤
        W u * ∏ i, E (w + u i) (rgIntegerDisplacement (y.val i)) := by
    simpa only [smul_add, W, E] using
      nativeJetTorusSampling_glue T κ hκ (s • w) (fun i => s • u i)
        (fun i => s • rgIntegerDisplacement (y.val i))
  have hgiven (w : ℝ × ℝ) (u : X) (hu : u 0 = 0) : (∑' y : Y, G y (w,u)) ≤ R w * (B^n * W u) := by
    have hroot : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
      ext <;> simp [rgIntegerDisplacement]
    rw [← (referencePlanar_anchoredEquiv n).tsum_eq]
    have hrow' (y : Fin n → ℤ × ℤ) :
        G ((referencePlanar_anchoredEquiv n) y) (w,u) =
          (W u * R w) * ∏ i, F w u i.succ (y i) := by
      unfold G
      rw [Fin.prod_univ_succ, ← mul_assoc]
      change W u * F w u 0 0 * _ = _
      have hy (i : Fin n) : ((referencePlanar_anchoredEquiv n) y).val i.succ = y i := rfl
      simp only [F, hu, hroot, add_zero, sub_zero, R, hy]
    simp only [hrow', ENNReal.tsum_mul_left]
    rw [show R w * (B^n * W u) = (W u * R w) * B^n by ac_rfl]
    apply mul_le_mul' le_rfl
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      referencePlanar_tsum_pi_prod_le n (fun i => F w u i.succ) (fun _ => B)
        (fun i => hrow (w+u i.succ))
  have hr : (∫⁻ w, R w) ≤ B := by
    simp only [R, E, smul_zero]
    exact scaledRootIntegral_le s κ k hk B hrow
  calc
    _ ≤ ∑' y : Y, ∫⁻ w, ∫⁻ u, G y (w,u) ∂μ.variation := by
      apply ENNReal.tsum_le_tsum
      intro y
      let a := referenceUV_torusSteinerWeight T κ (fun i => s • rgIntegerDisplacement (y.val i))
      have hat : a ≠ ⊤ := by
        unfold a referenceUV_torusSteinerWeight
        exact ENNReal.ofReal_ne_top
      refine (mul_le_mul' le_rfl (referencePlanar_sampledValue_enorm_le k μ y.val)).trans ?_
      rw [← lintegral_const_mul' _ _ hat]
      refine lintegral_mono fun w => ?_
      rw [← lintegral_const_mul' _ _ hat]
      refine lintegral_mono fun u => ?_
      refine (mul_le_mul' (hglue w u y) le_rfl).trans_eq ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
    _ = ∫⁻ w, ∫⁻ u, ∑' y : Y, G y (w,u) ∂μ.variation :=
      referencePlanar_tsum_iterated_lintegral μ.variation G hG
    _ ≤ ∫⁻ w, ∫⁻ u, R w * (B^n * W u) ∂μ.variation :=
      lintegral_mono fun w => lintegral_mono_ae (hpin.mono fun u hu => hgiven w u hu)
    _ = (∫⁻ w, R w) * (B^n * ∫⁻ u, W u ∂μ.variation) := by
      rw [← lintegral_mul_const _ hR]
      refine lintegral_congr fun w => ?_
      rw [lintegral_const_mul _ (hW.const_mul _), lintegral_const_mul _ hW]
    _ ≤ _ := (mul_le_mul' hr le_rfl).trans_eq (by ring)

/-- The selected lattice coefficient has the same per-leg cost in
the torus comparison weight as in the planar estimate. -/
theorem packet7C3NativePComposition_torusWeight_le
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (s T κ : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ)
    (B : ℝ≥0∞) (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ (s • x) (s • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    (∑' y : RGAnchoredPositionTuple n,
      referenceUV_torusSteinerWeight T κ (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖packet7C3NativePComposition G j μ y‖ₑ) ≤
      B ^ (n + 1) * ∫⁻ u, referenceUV_torusSteinerWeight T κ (fun i => s • u i) ∂μ.variation := by
  exact nativeJetSampledValue_torusWeight_le s T κ hκ (packet7C3NativeP G j)
    ((jetF54SamplingKernel G).continuous G.shell j).measurable B hrow n μ hpin

/-- One reconstruction reserve works for every selected chart, depth
and quotient period, with the spatial argument in sampler shell units. -/
theorem exists_packet7C3NativePComposition_torusWeight_bound :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j n : ℕ) (T κ : ℝ) [Fact (0 < T)],
        0 ≤ κ → κ ≤ κ₀ →
        ∀ (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation],
          (∀ᵐ u ∂μ.variation, u 0 = 0) →
          let s := infraredScale G.shell j
          (∑' y : RGAnchoredPositionTuple n,
            referenceUV_torusSteinerWeight T κ (fun i => s • rgIntegerDisplacement (y.val i)) *
              ‖packet7C3NativePComposition G j μ y‖ₑ) ≤
            B ^ (n + 1) * ∫⁻ u, referenceUV_torusSteinerWeight T κ (fun i => s • u i)
              ∂μ.variation := by
  obtain ⟨B, hB, κ₀, hκ₀, hrow⟩ := nativeUVC3_f54ScaledRow_bound
  refine ⟨B, hB, κ₀, hκ₀, ?_⟩
  intro G j n T κ _ hκ hcap μ _ hpin
  exact packet7C3NativePComposition_torusWeight_le G j n _ T κ hκ B
    (hrow G j κ hκ hcap) μ hpin

end TiltedIsing.Impl.Reference.Packet7R1
