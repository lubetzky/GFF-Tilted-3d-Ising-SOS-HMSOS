-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksDiscEnvelope
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
public import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
import Mathlib.Tactic

/-! # Absolute source-site bounds for marked UV readouts -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A weighted sampling-row bound also bounds the kernel pointwise. This
is the domination needed to justify mapping the pinned source coordinate
inside the sampled vector integral. -/
theorem markedUV_kernel_norm_le_of_steinerRow
    (κ : ℝ) (hκ : 0 ≤ κ) (k : ℝ × ℝ → ℂ) (C : ℝ≥0∞)
    (hC : C ≠ ⊤)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) * ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (x : ℝ × ℝ) : ‖k x‖ ≤ C.toReal := by
  have hdist : 0 ≤ dist x (0 : ℝ × ℝ) := dist_nonneg
  have hsqrt : 0 ≤ Real.sqrt (dist x (0 : ℝ × ℝ)) := Real.sqrt_nonneg _
  have hpoly : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hexp : 1 ≤ Real.exp (2 * κ * Real.sqrt (dist x (0 : ℝ × ℝ))) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) hκ) hsqrt)
  have hweight : 1 ≤ referenceUV_steinerEdgeWeight κ x 0 := by
    unfold referenceUV_steinerEdgeWeight
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ (1 + dist x 0) ^ 2 * Real.exp (2 * κ * Real.sqrt (dist x 0)) := by
        have hp : 1 ≤ (1 + dist x 0) ^ 2 := by
          simpa [dist_eq_norm] using hpoly
        exact mul_le_mul hp hexp (by norm_num) (by positivity)
  have hterm : ‖k x‖ₑ ≤
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x 0) * ‖k x‖ₑ := by
    calc
      ‖k x‖ₑ = ENNReal.ofReal 1 * ‖k x‖ₑ := by simp
      _ ≤ ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x 0) * ‖k x‖ₑ := by
        gcongr
  let F : ℤ × ℤ → ℝ≥0∞ := fun z => ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ
  have hsum := ENNReal.le_tsum (f := F) (0, 0)
  have henorm : ‖k x‖ₑ ≤ C := by
    have hF : F (0, 0) = ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ x 0) * ‖k x‖ₑ := by
      dsimp [F]
      have hz : rgIntegerDisplacement (0, 0) = (0 : ℝ × ℝ) := by
        simp [rgIntegerDisplacement]
      rw [hz, sub_zero]
    rw [hF] at hsum
    exact hterm.trans (hsum.trans (hrow x))
  have hreal : ENNReal.ofReal ‖k x‖ ≤ C := by
    simpa only [ofReal_norm] using henorm
  calc
    ‖k x‖ = (ENNReal.ofReal ‖k x‖).toReal := by
      symm
      exact ENNReal.toReal_ofReal (norm_nonneg _)
    _ ≤ C.toReal := ENNReal.toReal_mono hC hreal

/-- Summing the sampled readout over the zero-momentum source site is
controlled by the full anchored lattice sum when the distinguished
continuum source coordinate is pinned at the origin. -/
theorem markedUV_sourceSite_tsum_le_of_pinnedVariation
    (κ : ℝ) (hκ : 0 ≤ κ) (k : ℝ × ℝ → ℂ) (hk : Measurable k)
    (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) * ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    {n : ℕ} (hn : 0 < n)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x 0 = 0)
    (y : Fin n → ℤ × ℤ) :
    (∑' b : ℤ × ℤ,
      ‖referencePlanar_sampledValue k μ (Fin.cons b y)‖ₑ) ≤
      C^(n+1) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
  classical
  let φ (b : ℤ × ℤ) : RGAnchoredPositionTuple n :=
    referencePlanar_anchoredEquiv n (fun i => y i - b)
  have hφ : Function.Injective φ := by
    intro b b' h
    have hi : y ⟨0, hn⟩ - b = y ⟨0, hn⟩ - b' := by
      have hh := congrArg (fun z : RGAnchoredPositionTuple n => z.val (Fin.succ ⟨0, hn⟩)) h
      simpa only [φ, referencePlanar_anchoredEquiv, Equiv.coe_fn_mk, Fin.cons_succ] using hh
    exact sub_right_inj.mp hi
  have hsite (b : ℤ × ℤ) :
      referencePlanar_sampledValue k μ (Fin.cons b y) =
        referencePlanar_sampledValue k μ (φ b).val := by
    let site : Fin (n + 1) → ℤ × ℤ := Fin.cons b y
    have heq : (fun i => site i + (-b)) = (φ b).val := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [site, Fin.cons_zero]
        simp [φ, referencePlanar_anchoredEquiv]
      · change y j + (-b) = y j - b
        simp only [sub_eq_add_neg]
    have ht := referencePlanar_sampledValue_translate k μ site (-b)
    rw [heq] at ht
    exact ht.symm
  let F (z : RGAnchoredPositionTuple n) : ℝ≥0∞ :=
    referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (z.val i)) *
      ‖referencePlanar_sampledValue k μ z.val‖ₑ
  have hpoint (b : ℤ × ℤ) :
      ‖referencePlanar_sampledValue k μ (Fin.cons b y)‖ₑ ≤ F (φ b) := by
    rw [hsite b]
    have hw := referencePlanar_steinerWeight_one_le κ hκ
      (fun i => rgIntegerDisplacement ((φ b).val i))
    dsimp only [F]
    calc
      ‖referencePlanar_sampledValue k μ (φ b).val‖ₑ =
          1 * ‖referencePlanar_sampledValue k μ (φ b).val‖ₑ := by simp
      _ = ‖referencePlanar_sampledValue k μ (φ b).val‖ₑ * 1 := by simp
      _ ≤ ‖referencePlanar_sampledValue k μ (φ b).val‖ₑ *
          referencePlanar_steinerWeight κ
            (fun i => rgIntegerDisplacement ((φ b).val i)) := mul_le_mul_right hw _
      _ = referencePlanar_steinerWeight κ
          (fun i => rgIntegerDisplacement ((φ b).val i)) *
          ‖referencePlanar_sampledValue k μ (φ b).val‖ₑ := mul_comm _ _
  have hweighted := referencePlanar_sampledValue_weighted_le κ hκ k hk C hrow n μ hpin
  have himage (x : Fin (n + 1) → ℝ × ℝ) :
      @Finset.image (Fin (n + 1)) (ℝ × ℝ) (Classical.decEq _) x Finset.univ =
        @Finset.image (Fin (n + 1)) (ℝ × ℝ) (inferInstance) x Finset.univ := by
    ext z
    simp
  calc
    _ ≤ ∑' b : ℤ × ℤ, F (φ b) := ENNReal.tsum_le_tsum hpoint
    _ ≤ ∑' z : RGAnchoredPositionTuple n, F z :=
      ENNReal.tsum_comp_le_tsum_of_injective hφ F
    _ ≤ C^(n+1) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
      simpa only [F, referencePlanar_steinerWeight, referenceUV_steinerTupleWeight,
        himage] using hweighted

/-- The same source-site estimate when the distinguished continuum source
is the final coordinate. The cyclic coordinate reindexing puts the pinned
source first before applying the weighted sampled-row bound. -/
theorem markedUV_sourceSite_tsum_le_of_lastPinnedVariation
    (κ : ℝ) (hκ : 0 ≤ κ) (k : ℝ × ℝ → ℂ) (hk : Measurable k)
    (C : ℝ≥0∞) (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) * ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (K : ℝ) (hK : 0 ≤ K) (hkBound : ∀ x, ‖k x‖ ≤ K)
    {n : ℕ} (hn : 0 < n)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x (Fin.last n) = 0)
    (y : Fin n → ℤ × ℤ) :
    (∑' b : ℤ × ℤ,
      ‖referencePlanar_sampledValue k μ (Fin.snoc y b)‖ₑ) ≤
      C^(n+1) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
  classical
  letI nonemptyFin : Nonempty (Fin (n + 1)) := ⟨⟨0, by omega⟩⟩
  let lastCoords : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ≃
      (Fin (n + 1) → ℝ × ℝ) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => ℝ × ℝ))
  let firstCoords : (ℝ × ℝ) × (Fin n → ℝ × ℝ) ≃
      (Fin (n + 1) → ℝ × ℝ) := Fin.consEquiv (fun _ : Fin (n + 1) => ℝ × ℝ)
  let rotate : (Fin (n + 1) → ℝ × ℝ) ≃ (Fin (n + 1) → ℝ × ℝ) :=
    lastCoords.symm.trans ((Equiv.prodComm _ _).trans firstCoords)
  have hroot (x : Fin (n + 1) → ℝ × ℝ) : rotate x 0 = x (Fin.last n) := by
    simp [rotate, lastCoords, firstCoords, Fin.snocEquiv, Fin.consEquiv]
  have htail (x : Fin (n + 1) → ℝ × ℝ) (i : Fin n) :
      rotate x i.succ = x i.castSucc := by
    simp [rotate, lastCoords, firstCoords, Fin.snocEquiv, Fin.consEquiv] <;> rfl
  have hrotate : Measurable rotate := Measurable.of_eval fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hroot] using (measurable_pi_apply (Fin.last n))
    · simpa only [htail] using (measurable_pi_apply j.castSucc)
  let μrot := μ.map rotate
  letI finiteRot : IsFiniteMeasure μrot.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hpinMap : ∀ᵐ x ∂μ.variation.map rotate, x 0 = 0 := by
    have hset : MeasurableSet {x : Fin (n + 1) → ℝ × ℝ | x 0 = 0} :=
      (measurable_pi_apply 0) (measurableSet_singleton 0)
    apply (ae_map_iff hrotate.aemeasurable hset).mpr
    filter_upwards [hpin] with x hx
    simpa only [hroot] using hx
  have hpinRot : ∀ᵐ x ∂μrot.variation, x 0 = 0 :=
    (ae_mono VectorMeasure.variation_map_le) hpinMap
  let W : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞ :=
    referencePlanar_steinerWeight (I := Fin (n + 1)) κ
  have hWeightMeas : Measurable W :=
    referencePlanar_steinerWeight_measurable (I := Fin (n + 1)) κ
  have hWeightRotate (x : Fin (n + 1) → ℝ × ℝ) :
      W (rotate x) = W x := by
    change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image (rotate x))) =
      ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image x))
    have himage : Finset.univ.image (rotate x) = Finset.univ.image x := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hOut : ∃ j, rotate x i = x j := by
          refine Fin.cases ?_ (fun j => ?_) i
          · exact ⟨Fin.last n, hroot x⟩
          · exact ⟨j.castSucc, htail x j⟩
        obtain ⟨j, hj⟩ := hOut
        exact ⟨j, hj.symm.trans hi⟩
      · rintro ⟨j, hj⟩
        have hIn : ∃ i, rotate x i = x j := by
          refine Fin.lastCases ?_ (fun i => ?_) j
          · exact ⟨0, hroot x⟩
          · exact ⟨i.succ, htail x i⟩
        obtain ⟨i, hi⟩ := hIn
        exact ⟨i, hi.trans hj⟩
    rw [himage]
  let integrand (w : ℝ × ℝ) (site : Fin (n + 1) → ℤ × ℤ)
      (x : Fin (n + 1) → ℝ × ℝ) : ℂ :=
    ∏ i, k (w + x i - rgIntegerDisplacement (site i))
  have hIntegrandMeas (w : ℝ × ℝ) (site : Fin (n + 1) → ℤ × ℤ) :
      Measurable (integrand w site) := by
    apply Finset.measurable_prod
    intro i hi
    have harg : Measurable (fun x : Fin (n + 1) → ℝ × ℝ =>
        w + x i - rgIntegerDisplacement (site i)) := by
      have hconst : Measurable (fun _ : Fin (n + 1) → ℝ × ℝ => w) := measurable_const
      exact (hconst.add (measurable_pi_apply i)).sub_const
        (rgIntegerDisplacement (site i))
    change Measurable (fun a : Fin (n + 1) → ℝ × ℝ =>
      k (w + a i - rgIntegerDisplacement (site i)))
    change Measurable (k ∘ fun a : Fin (n + 1) → ℝ × ℝ =>
      w + a i - rgIntegerDisplacement (site i))
    exact hk.comp harg
  have hIntegrandBound (w : ℝ × ℝ) (site : Fin (n + 1) → ℤ × ℤ)
      (x : Fin (n + 1) → ℝ × ℝ) : ‖integrand w site x‖ ≤ K^(n+1) := by
    change ‖∏ i, k (w + x i - rgIntegerDisplacement (site i))‖ ≤ K^(n+1)
    rw [norm_prod]
    calc
      ∏ i, ‖k (w + x i - rgIntegerDisplacement (site i))‖ ≤ ∏ _i : Fin (n + 1), K :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hkBound _)
      _ = K^(n+1) := by simp
  have hsample (b : ℤ × ℤ) :
      referencePlanar_sampledValue k μ (Fin.snoc y b) =
        referencePlanar_sampledValue k μrot (Fin.cons b y) := by
    have hprod (w : ℝ × ℝ) (x : Fin (n + 1) → ℝ × ℝ) :
        integrand w (Fin.cons b y) (rotate x) = integrand w (Fin.snoc y b) x := by
      unfold integrand
      conv_lhs => rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
        hroot, htail]
      ac_rfl
    have hinner (w : ℝ × ℝ) :
        ∫ᵛ u, integrand w (Fin.cons b y) u ∂[ContinuousLinearMap.mul ℝ ℂ; μrot] =
          ∫ᵛ x, integrand w (Fin.snoc y b) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      have hI : μ.Integrable (integrand w (Fin.cons b y) ∘ rotate) :=
        Integrable.of_bound
          ((hIntegrandMeas w (Fin.cons b y)).comp hrotate).aestronglyMeasurable
          (K^(n+1)) (Filter.Eventually.of_forall fun x => hIntegrandBound w _ (rotate x))
      rw [VectorMeasure.integral_map hrotate
        (hIntegrandMeas w (Fin.cons b y)).aestronglyMeasurable hI]
      apply VectorMeasure.integral_congr_ae
      filter_upwards [] with x
      exact hprod w x
    unfold referencePlanar_sampledValue
    apply integral_congr_ae
    filter_upwards [] with w
    exact (hinner w).symm
  have hsum : (∑' b : ℤ × ℤ,
      ‖referencePlanar_sampledValue k μ (Fin.snoc y b)‖ₑ) =
      ∑' b : ℤ × ℤ,
        ‖referencePlanar_sampledValue k μrot (Fin.cons b y)‖ₑ := by
    apply tsum_congr
    intro b
    rw [hsample b]
  have hfirst := markedUV_sourceSite_tsum_le_of_pinnedVariation κ hκ k hk C hrow hn μrot hpinRot y
  have hWeightRotIntegral :
      ∫⁻ x, W x ∂μrot.variation ≤
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
    calc
      _ ≤ ∫⁻ x, W x ∂(μ.variation.map rotate) :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = ∫⁻ x, W (rotate x) ∂μ.variation :=
        lintegral_map hWeightMeas hrotate
      _ = ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation :=
        lintegral_congr_ae (ae_of_all _ fun x => hWeightRotate x)
  rw [hsum]
  exact hfirst.trans (mul_le_mul' le_rfl hWeightRotIntegral)

private theorem markedUV_finiteVariation_of_etvDist_lt_top
    {X : Type*} [MeasurableSpace X] (μ ν : VectorMeasure X ℂ)
    [IsFiniteMeasure ν.variation]
    (h : VectorMeasure.etvDist μ ν < ⊤) : IsFiniteMeasure μ.variation := by
  have hdiff : IsFiniteMeasure (μ - ν).variation := ⟨h⟩
  have hle : μ.variation ≤ (μ - ν).variation + ν.variation := by
    simpa only [sub_add_cancel] using
      (VectorMeasure.variation_add_le (μ := μ - ν) (ν := ν))
  exact isFiniteMeasure_of_le _ hle

/-- The compact-width C.3 limit keeps the distinguished source coordinate
at the origin on its variation measure. -/
theorem markedUVOrders_source_pin_ae
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ)
    (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
    ∀ᵐ x ∂(markedUVOrders G w f hf.1 β (r+1)).variation, x (.inr 0) = 0 := by
  classical
  let s := packet7InitialRadius G / 2
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let W (k : ℕ) :=
    let L := referencePlanar_side k
    letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
    nativeUVC3TopCoefficient L s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos G) top 0 k (r+1)
      (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)
  have hW (k : ℕ) : ∀ᵐ x ∂(W k).variation, x (.inr 0) = 0 := by
    let L := referencePlanar_side k
    let hL : 0 < L := referencePlanar_side_pos k
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨_, _, _, _, _, _, hpotential⟩ :=
      nativeUVTorusPotential_uniformBounds s 0 (packet7C3PositionScale_pos G) le_rfl
    have hside : 1 ≤ L := by
      dsimp [L, referencePlanar_side]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact nativeUVC3TopCoefficient_pin_ae L s hL (packet7C3PositionScale_pos G)
      (hpotential L hL hside).continuous
      top 0 k (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)
  have hdiag := markedUVPositionSeed_finitePeriodCoordinate_tendsto G w f hf.1 β r
  exact nativeUVC3_pin_of_etvDist_tendsto (.inr 0) W
    (markedUVOrders G w f hf.1 β (r+1)) hW hdiag

/-- Each positive marked limit row has finite total variation. -/
theorem markedUVOrders_isFiniteMeasure
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ)
    (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
    IsFiniteMeasure (markedUVOrders G w f hf.1 β (r+1)).variation := by
  classical
  let s := packet7InitialRadius G / 2
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let W (k : ℕ) :=
    let L := referencePlanar_side k
    letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
    nativeUVC3TopCoefficient L s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos G) top 0 k (r+1)
      (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)
  have hdiag := markedUVPositionSeed_finitePeriodCoordinate_tendsto G w f hf.1 β r
  obtain ⟨k, hk⟩ := (hdiag.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  let L := referencePlanar_side k
  let hL : 0 < L := referencePlanar_side_pos k
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, _, _, _, _, _, hpotential⟩ :=
    nativeUVTorusPotential_uniformBounds s 0 (packet7C3PositionScale_pos G) le_rfl
  have hside : 1 ≤ L := by
    dsimp [L, referencePlanar_side]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hW : IsFiniteMeasure (W k).variation :=
    topCoefficient_finiteVariation L hL s (packet7C3PositionScale_pos G)
      (hpotential L hL hside).continuous
      top 0 k (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)
  exact markedUV_finiteVariation_of_etvDist_lt_top _ (W k) hk

end TiltedIsing.Impl.Reference.Packet7R1
