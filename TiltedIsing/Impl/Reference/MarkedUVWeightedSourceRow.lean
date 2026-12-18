-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedUVReadoutAbsolute
public import TiltedIsing.Impl.RG.ReferencePlanarMarkBound
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointSymmetry
import Mathlib.Tactic

/-! # Joint weighted source-site sum for marked UV rows -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The source-site sum and the anchored field-position sum are controlled
together by the Steiner variation of a row whose final continuum coordinate
is pinned. The output diameter weight is paid by the full tuple that also
contains the sampled source site. -/
theorem markedUV_sampledValue_weightedSourceSite_le_of_lastPinnedVariation
    (κ κ' s : ℝ) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hs : 0 ≤ s)
    (hκs : κ' * Real.sqrt s ≤ 2 * κ)
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    {m : ℕ} (μ : VectorMeasure (Fin (m + 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x (Fin.last (m + 1)) = 0) :
    (∑' y : RGAnchoredPositionTuple m, ∑' b : ℤ × ℤ,
      ENNReal.ofReal (jetPositionWeight κ' s y.val) *
        ‖referencePlanar_sampledValue k μ (Fin.snoc y.val b)‖ₑ) ≤
      C^(m + 2) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
  classical
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let lastCoords : (Fin (m + 1) → ℝ × ℝ) × (ℝ × ℝ) ≃
      (Fin (m + 2) → ℝ × ℝ) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (m + 2) => ℝ × ℝ))
  let firstCoords : (ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ) ≃
      (Fin (m + 2) → ℝ × ℝ) := Fin.consEquiv (fun _ : Fin (m + 2) => ℝ × ℝ)
  let rotate : (Fin (m + 2) → ℝ × ℝ) ≃ (Fin (m + 2) → ℝ × ℝ) :=
    lastCoords.symm.trans ((Equiv.prodComm _ _).trans firstCoords)
  let indexRotate : Fin (m + 2) ≃ Fin (m + 2) :=
    { toFun := fun i => Fin.cases (Fin.last (m + 1)) (fun j => j.castSucc) i
      invFun := fun i => Fin.lastCases 0 (fun j => j.succ) i
      left_inv := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  have hroot (x : Fin (m + 2) → ℝ × ℝ) : rotate x 0 = x (Fin.last (m + 1)) := by
    simp [rotate, lastCoords, firstCoords, Fin.snocEquiv, Fin.consEquiv]
  have htail (x : Fin (m + 2) → ℝ × ℝ) (i : Fin (m + 1)) :
      rotate x i.succ = x i.castSucc := by
    simp [rotate, lastCoords, firstCoords, Fin.snocEquiv, Fin.consEquiv] <;> rfl
  have hrotate_eq (x : Fin (m + 2) → ℝ × ℝ) : rotate x = x ∘ indexRotate := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [indexRotate] using hroot x
    · simpa [indexRotate] using htail x j
  have hrotate : Measurable rotate := Measurable.of_eval fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hroot] using (measurable_pi_apply (Fin.last (m + 1)))
    · simpa only [htail] using (measurable_pi_apply j.castSucc)
  let μrot := μ.map rotate
  letI finiteRot : IsFiniteMeasure μrot.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hpinMap : ∀ᵐ x ∂μ.variation.map rotate, x 0 = 0 := by
    have hset : MeasurableSet {x : Fin (m + 2) → ℝ × ℝ | x 0 = 0} :=
      (measurable_pi_apply 0) (measurableSet_singleton 0)
    apply (ae_map_iff hrotate.aemeasurable hset).mpr
    filter_upwards [hpin] with x hx
    simpa only [hroot] using hx
  have hpinRot : ∀ᵐ x ∂μrot.variation, x 0 = 0 :=
    (ae_mono VectorMeasure.variation_map_le) hpinMap
  have hK := markedUV_kernel_norm_le_of_steinerRow κ hκ k C hC hrow
  let integrand (w : ℝ × ℝ) (site : Fin (m + 2) → ℤ × ℤ)
      (x : Fin (m + 2) → ℝ × ℝ) : ℂ :=
    ∏ i, k (w + x i - rgIntegerDisplacement (site i))
  have hIntegrandMeas (w : ℝ × ℝ) (site : Fin (m + 2) → ℤ × ℤ) :
      Measurable (integrand w site) := by
    apply Finset.measurable_prod
    intro i hi
    have harg : Measurable (fun x : Fin (m + 2) → ℝ × ℝ =>
        w + x i - rgIntegerDisplacement (site i)) := by
      have hp : Measurable (fun x : Fin (m + 2) → ℝ × ℝ => w + x i) :=
        measurable_const.add (measurable_pi_apply i)
      have hc : Measurable (fun _ : Fin (m + 2) → ℝ × ℝ =>
          rgIntegerDisplacement (site i)) := measurable_const
      exact hp.sub hc
    exact hk.comp harg
  let K := C.toReal
  have hIntegrandBound (w : ℝ × ℝ) (site : Fin (m + 2) → ℤ × ℤ)
      (x : Fin (m + 2) → ℝ × ℝ) : ‖integrand w site x‖ ≤ K^(m + 2) := by
    change ‖∏ i, k (w + x i - rgIntegerDisplacement (site i))‖ ≤ K^(m + 2)
    rw [norm_prod]
    calc
      ∏ i, ‖k (w + x i - rgIntegerDisplacement (site i))‖ ≤
          ∏ _i : Fin (m + 2), K :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hK _)
      _ = K^(m + 2) := by simp [K]
  have hsample (y : RGAnchoredPositionTuple m) (b : ℤ × ℤ) :
      referencePlanar_sampledValue k μ (Fin.snoc y.val b) =
        referencePlanar_sampledValue k μrot (Fin.cons b y.val) := by
    have hprod (w : ℝ × ℝ) (x : Fin (m + 2) → ℝ × ℝ) :
        integrand w (Fin.cons b y.val) (rotate x) =
          integrand w (Fin.snoc y.val b) x := by
      unfold integrand
      conv_lhs => rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
        hroot, htail]
      ac_rfl
    have hinner (w : ℝ × ℝ) :
        ∫ᵛ u, integrand w (Fin.cons b y.val) u
            ∂[ContinuousLinearMap.mul ℝ ℂ; μrot] =
          ∫ᵛ x, integrand w (Fin.snoc y.val b) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      have hI : μ.Integrable (integrand w (Fin.cons b y.val) ∘ rotate) :=
        Integrable.of_bound
          ((hIntegrandMeas w (Fin.cons b y.val)).comp hrotate).aestronglyMeasurable
          (K^(m+2)) (Filter.Eventually.of_forall fun x =>
            hIntegrandBound w _ (rotate x))
      rw [VectorMeasure.integral_map hrotate
        (hIntegrandMeas w (Fin.cons b y.val)).aestronglyMeasurable hI]
      apply VectorMeasure.integral_congr_ae
      filter_upwards [] with x
      exact hprod w x
    unfold referencePlanar_sampledValue
    apply integral_congr_ae
    filter_upwards [] with w
    exact (hinner w).symm
  have hsampleRoot (y : RGAnchoredPositionTuple m) (b : ℤ × ℤ) :
      referencePlanar_sampledValue k μ (Fin.snoc y.val b) =
        referencePlanar_sampledValue k μrot
          (Fin.cons 0 (fun i => y.val i - b)) := by
    rw [hsample]
    let site : Fin (m + 2) → ℤ × ℤ := Fin.cons b y.val
    have hshift : (fun i => site i + (-b)) =
        Fin.cons 0 (fun i => y.val i - b) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [site]
      · change y.val j + (-b) = y.val j - b
        simp only [sub_eq_add_neg]
    have htrans := referencePlanar_sampledValue_translate k μrot site (-b)
    rw [hshift] at htrans
    exact htrans.symm
  let φ (v : RGAnchoredPositionTuple m × (ℤ × ℤ)) : RGAnchoredPositionTuple (m + 1) :=
    referencePlanar_anchoredEquiv (m + 1) (fun i => v.1.val i - v.2)
  have hφ : Function.Injective φ := by
    intro v v' hv
    rcases v with ⟨y, b⟩
    rcases v' with ⟨y', b'⟩
    have hv' := congrArg Subtype.val hv
    let i0 : Fin (m + 1) := ⟨0, by omega⟩
    have hy0 : y.val (0 : Fin (m + 1)) = (0, 0) := y.property
    have hy'0 : y'.val (0 : Fin (m + 1)) = (0, 0) := y'.property
    have hb : b = b' := by
      have h := congrFun hv' i0.succ
      have hzero : (0, 0) - b = (0, 0) - b' := by
        simpa [φ, referencePlanar_anchoredEquiv, i0, hy0, hy'0] using h
      calc
        b = (0, 0) - ((0, 0) - b) := by simp
        _ = (0, 0) - ((0, 0) - b') := by rw [hzero]
        _ = b' := by simp
    have hy : y = y' := by
      apply Subtype.ext
      funext i
      have h := congrFun hv' i.succ
      simpa [φ, referencePlanar_anchoredEquiv, hb] using h
    exact Prod.ext hy hb
  let F (z : RGAnchoredPositionTuple (m + 1)) : ℝ≥0∞ :=
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ
      (fun i => rgIntegerDisplacement (z.val i))) *
      ‖referencePlanar_sampledValue k μrot z.val‖ₑ
  have hweight (y : RGAnchoredPositionTuple m) (b : ℤ × ℤ) :
      jetPositionWeight κ' s y.val ≤
        referenceUV_steinerTupleWeight κ
          (fun i => rgIntegerDisplacement ((φ (y, b)).val i)) := by
    have htrans : jetPositionWeight κ' s y.val =
        jetPositionWeight κ' s (fun i => y.val i - b) := by
      have hd := jetPositionDiameter_translate (fun i => y.val i - b) b
      unfold jetPositionWeight
      simpa only [sub_add_cancel] using congrArg
        (fun d : NNReal => Real.exp (κ' * Real.sqrt (s * d))) hd
    have hsub := jetPositionWeight_comap_le (φ (y, b)).val
      (fun i : Fin (m + 1) => i.succ) hκ' hs
    have hsubIndex :
        ((φ (y, b)).val ∘ fun i : Fin (m + 1) => i.succ) =
          (fun i => y.val i - b) := by
      funext i
      simp [φ, referencePlanar_anchoredEquiv]
    have hsub' : jetPositionWeight κ' s (fun i => y.val i - b) ≤
        jetPositionWeight κ' s (φ (y, b)).val := by
      rw [← hsubIndex]
      exact hsub
    have hSteiner := referencePlanar_jetPositionWeight_le_steiner
      (φ (y, b)).val κ κ' s hκ' hs hκs
    exact htrans.le.trans (hsub'.trans hSteiner)
  have hpoint (y : RGAnchoredPositionTuple m) (b : ℤ × ℤ) :
      ENNReal.ofReal (jetPositionWeight κ' s y.val) *
          ‖referencePlanar_sampledValue k μ (Fin.snoc y.val b)‖ₑ ≤
        F (φ (y, b)) := by
    rw [hsampleRoot]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hweight y b)) le_rfl
  have hweighted := referencePlanar_sampledValue_weighted_le κ hκ k hk C hrow
    (m + 1) μrot hpinRot
  have hpair (A : RGAnchoredPositionTuple m → ℤ × ℤ → ℝ≥0∞) :
      (∑' y : RGAnchoredPositionTuple m, ∑' b : ℤ × ℤ, A y b) =
        ∑' v : RGAnchoredPositionTuple m × (ℤ × ℤ), A v.1 v.2 := by
    rw [ENNReal.tsum_prod']
  calc
    _ = ∑' v : RGAnchoredPositionTuple m × (ℤ × ℤ),
        ENNReal.ofReal (jetPositionWeight κ' s v.1.val) *
          ‖referencePlanar_sampledValue k μ (Fin.snoc v.1.val v.2)‖ₑ :=
      hpair _
    _ ≤ ∑' v : RGAnchoredPositionTuple m × (ℤ × ℤ), F (φ v) :=
      ENNReal.tsum_le_tsum fun v => hpoint v.1 v.2
    _ ≤ ∑' z : RGAnchoredPositionTuple (m + 1), F z :=
      ENNReal.tsum_comp_le_tsum_of_injective hφ F
    _ ≤ C^(m + 2) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
      have hW (x : Fin (m + 2) → ℝ × ℝ) :
          referencePlanar_steinerWeight κ (rotate x) =
            referencePlanar_steinerWeight κ x := by
        rw [hrotate_eq]
        exact referencePlanar_steinerWeight_comp_equiv κ indexRotate x
      have hweightIntegral :
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂μrot.variation ≤
            ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
        calc
          _ ≤ ∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ.variation.map rotate) :=
            lintegral_mono' VectorMeasure.variation_map_le le_rfl
          _ = ∫⁻ x, referencePlanar_steinerWeight κ (rotate x) ∂μ.variation :=
            lintegral_map (referencePlanar_steinerWeight_measurable κ) hrotate
          _ = _ := lintegral_congr_ae (ae_of_all _ hW)
      have hweighted' :
          (∑' z : RGAnchoredPositionTuple (m + 1), F z) ≤
            C ^ (m + 1 + 1) *
              ∫⁻ x, referencePlanar_steinerWeight κ x ∂μrot.variation := by
        have hD (x : Fin (m + 2) → ℝ × ℝ) :
            ENNReal.ofReal (referenceUV_steinerTupleWeight κ x) =
              referencePlanar_steinerWeight κ x := by
          unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
          apply congrArg ENNReal.ofReal
          apply congrArg (referenceUV_steinerWeight κ)
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
        simpa only [F, hD] using hweighted
      exact hweighted'.trans (mul_le_mul' le_rfl hweightIntegral)

end TiltedIsing.Impl.Reference.Packet7R1
