-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedKineticCentralLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticPin
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Signed kinetic moment with moving incoming coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private noncomputable def kineticClip (R : ℝ) (z : ℂ) : ℂ :=
  (1 + ‖z‖/R)⁻¹ • z

private theorem kineticClip_continuous {R : ℝ} (hR : 0 < R) : Continuous (kineticClip R) := by
  have h (z : ℂ) : 1 + ‖z‖/R ≠ 0 := by positivity
  exact ((continuous_const.add (continuous_norm.div_const R)).inv₀ h).smul continuous_id

private theorem norm_kineticClip_le {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖kineticClip R z‖ ≤ R := by
  have h : 0 < 1 + ‖z‖/R := by positivity
  rw [kineticClip, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), ← div_eq_inv_mul,
    div_le_iff₀ h, mul_add, mul_one, mul_div_cancel₀ _ hR.ne']
  exact le_add_of_nonneg_left hR.le

private theorem norm_sub_kineticClip_le {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖z - kineticClip R z‖ ≤ ‖z‖^2/R := by
  have h : 0 < 1 + ‖z‖/R := by positivity
  have hcoef : 1 - (1 + ‖z‖/R)⁻¹ = (‖z‖/R)/(1+‖z‖/R) := by
    field_simp [h.ne', hR.ne']
    ring
  rw [kineticClip, show z - (1 + ‖z‖/R)⁻¹ • z = (1 - (1+‖z‖/R)⁻¹) • z by
    rw [sub_smul, one_smul], hcoef, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (‖z‖/R) * ‖z‖ := by
      exact mul_le_mul_of_nonneg_right
        (div_le_self (div_nonneg (norm_nonneg z) hR.le)
          (le_add_of_nonneg_right (div_nonneg (norm_nonneg z) hR.le))) (norm_nonneg z)
    _ = _ := by ring

private theorem kinetic_historyProduct_pair_tendsto
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (U : ℝ → ∀ i, VectorMeasure (X i) ℂ) [∀ L i, IsFiniteMeasure (U L i).variation]
    (V : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (V i).variation]
    (hV : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0))
    (F : ℝ → (∀ i, X i) → ℂ) (G : (∀ i, X i) → ℂ)
    (hF : ∀ᶠ L in atTop, Measurable (F L))
    (hG : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 (G x)))
    {B : ℝ} (hB : 0 ≤ B)
    (hSq : ∀ᶠ L in atTop, (∫⁻ x, ‖F L x‖ₑ^2 ∂(referenceUV_coefficientProduct (U L)).variation)
      ≤ ENNReal.ofReal B) :
    ∃ v, Tendsto (fun L => ∫ᵛ x, F L x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct (U L)]) atTop (𝓝 v) := by
  let mul := ContinuousLinearMap.mul ℝ ℂ
  let A (L : ℝ) := ∫ᵛ x, F L x ∂[mul; referenceUV_coefficientProduct (U L)]
  let A' (R L : ℝ) := ∫ᵛ x, kineticClip R (F L x) ∂[mul; referenceUV_coefficientProduct (U L)]
  have hLim {R : ℝ} (hR : 0 < R) : Tendsto (A' R) atTop
      (𝓝 (∫ᵛ x, kineticClip R (G x) ∂[mul; referenceUV_coefficientProduct V])) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro seq hseq
    exact referencePlanar_historyProduct_pair_tendsto_of_variation (fun k => U (seq k)) V
      (fun i => (hV i).comp hseq) (fun k x => kineticClip R (F (seq k) x)) (kineticClip R ∘ G)
      (hseq.eventually (hF.mono fun _ hm => (kineticClip_continuous hR).measurable.comp hm))
      R (Eventually.of_forall fun _ x => norm_kineticClip_le hR _)
      (fun x => ((kineticClip_continuous hR).tendsto _).comp ((hG x).comp hseq))
  have hErr {R : ℝ} (hR : 0 < R) : ∀ᶠ L in atTop, dist (A L) (A' R L) ≤ B/R := by
    filter_upwards [hF,hSq] with L hL hSq
    let μ := referenceUV_coefficientProduct (U L)
    letI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
    have hInt : μ.Integrable (F L) := by
      refine ⟨hL.aestronglyMeasurable, ?_⟩
      have hb (x : (∀ i, X i)) : ‖F L x‖ₑ ≤ 1+‖F L x‖ₑ^2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖F L x‖-1)])
      refine (lintegral_mono hb).trans_lt ?_
      rw [lintegral_add_left measurable_const, lintegral_const]
      exact ENNReal.add_lt_top.mpr ⟨by simp, hSq.trans_lt ENNReal.ofReal_lt_top⟩
    have hClip : μ.Integrable (fun x => kineticClip R (F L x)) :=
      Integrable.of_bound ((kineticClip_continuous hR).measurable.comp hL).aestronglyMeasurable R
        (Eventually.of_forall fun _ => norm_kineticClip_le hR _)
    have hmul : ‖mul‖ₑ ≤ 1 := by
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    rw [dist_eq_norm]
    apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg hB hR.le)).mp
    rw [ofReal_norm]
    change ‖(∫ᵛ x, F L x ∂[mul; μ]) - ∫ᵛ x, kineticClip R (F L x) ∂[mul; μ]‖ₑ ≤ _
    rw [← VectorMeasure.integral_sub hInt hClip]
    calc
      _ ≤ ‖mul‖ₑ * ∫⁻ x, ‖F L x - kineticClip R (F L x)‖ₑ ∂μ.variation :=
        VectorMeasure.enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ x, ENNReal.ofReal R⁻¹ * ‖F L x‖ₑ^2 ∂μ.variation := by
        refine (mul_le_of_le_one_left' hmul).trans (lintegral_mono fun x => ?_)
        simp only [← ofReal_norm]
        rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_kineticClip_le hR _).trans_eq (by ring))
      _ ≤ ENNReal.ofReal (B/R) := by
        rw [lintegral_const_mul _ (hL.enorm.pow_const _), div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
        exact mul_le_mul' le_rfl hSq
  have hC : CauchySeq A := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let R := (4*B+1)/ε
    have hR : 0 < R := by positivity
    have hsize : B/R < ε/4 := by
      apply (div_lt_iff₀ hR).mpr
      dsimp only [R]
      field_simp [hε.ne']
      linarith
    let v := ∫ᵛ x, kineticClip R (G x) ∂[mul; referenceUV_coefficientProduct V]
    have hv : Tendsto (A' R) atTop (𝓝 v) := hLim hR
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((hErr hR).and (hv.eventually (Metric.ball_mem_nhds v (half_pos (half_pos hε)))))
    refine ⟨N,fun i hi j hj => ?_⟩
    have h₁ := (hN i hi).1.trans_lt hsize
    have h₂ := Metric.mem_ball.mp (hN i hi).2
    have h₃ : dist v (A' R j) < ε/4 := by
      rw [dist_comm]
      have hh : dist (A' R j) v < ε/2/2 := (hN j hj).2
      linarith only [hh]
    have h₄ : dist (A' R j) (A j) < ε/4 := by
      rw [dist_comm]
      exact (hN j hj).1.trans_lt hsize
    have ht₁ := dist_triangle (A i) (A' R i) (A j)
    have ht₂ := dist_triangle (A' R i) v (A j)
    have ht₃ := dist_triangle v (A' R j) (A j)
    linarith only [h₁,h₂,h₃,h₄,ht₁,ht₂,ht₃]
  exact cauchySeq_tendsto_of_complete hC

/-- Each signed first-shell kinetic history has a plane limit under
variation convergence and the incoming squared-diameter bounds.
The finite probe uses the original retained pair and signed lines. -/
theorem tendsto_nativeOrdinaryKineticHistory_pair_of_variation_and_mass
    {n m : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (hf : ∀ i, 0 < f i) (D : AdaptedInfraredCutoffData) (g : ℂ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1)) (root : Fin (n+1))
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0))
    (B : Fin (n+1) → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hMass : ∀ᶠ L : ℝ in atTop,
      ∀ (hT : 0 < (packet7InitialRadius D/2)*L),
      letI : Fact (0 < (packet7InitialRadius D/2)*L) := ⟨hT⟩
      ∀ i,
      (∫⁻ x, referenceUV_torusSteinerWeight ((packet7InitialRadius D/2)*L) 0 x
        ∂(U L i).variation) ≤ ENNReal.ofReal (B i)) :
    ∃ v : ℂ, Tendsto (fun L : ℝ =>
      let T := (packet7InitialRadius D/2)*L
      if hT : 0 < T then
        letI : Fact (0 < T) := ⟨hT⟩
        ∫ᵛ y, nativeOrdinaryKineticHistoryTest D g L j H.1.val H.2.val pick χ ψ β y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
            (fun i => referenceUV_restoreCoefficient T (U L i))]
      else 0) atTop (𝓝 v) := by
  classical
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let s := packet7InitialRadius D/2
  let T (L : ℝ) := s*L
  let S := H.1.val
  let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let C := (wickSpanningTrees_isTree H.1.property).connected
  let I := {i : Fin (n+1) // i ≠ root}
  let p := renormalizedAnchorParent A C root
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
  let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
  let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
  let fwd (i : I) : Bool := decide ((b i).1 = i.val)
  let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
  let edge (y : Y) (z : I → ℝ × ℝ) (i : I) :=
    if fwd i then z i + (off y i - P z (p i)) else P z (p i) + (off y i - z i)
  let central (L : ℝ) (y : Y) := {z : I → ℝ × ℝ | ∀ i, ‖edge y z i‖ ≤ T L/2}
  let F (L : ℝ) := nativeOrdinaryKineticHistoryTest D g L j S H.2.val pick χ ψ β
  let J (L : ℝ) (y : Y) := ∫ z : I → ℝ × ℝ in central L y,
    (T L : ℂ)^2 * F L (fun i l => y i l + P z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  let W (L : ℝ) (y : Y) := ∏ i, (1 + Metric.diam (↑(Finset.univ.image
    fun a => referenceUV_toSquareTorus (T L) (y i a)) : Set (ReferenceUVSquareTorus (T L))))
  have h := nativeOrdinaryKineticHistory_centralIntegral_limit D g j hz pick χ ψ β hf H root
  obtain ⟨hJ, ⟨C₀, hC₀, hBound⟩, Jplane, hlim⟩ :
    (∀ᶠ L in atTop, Measurable (J L)) ∧ (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ᶠ L in atTop, ∀ y, ‖J L y‖ ≤ C₀ * W L y) ∧
        ∃ Jplane : Y → ℂ, ∀ y, Tendsto (fun L => J L y) atTop (𝓝 (Jplane y)) := h
  have hSq : ∀ᶠ L in atTop,
      (∫⁻ y, ‖J L y‖ₑ^2 ∂(referenceUV_coefficientProduct (U L)).variation) ≤
        ENNReal.ofReal (C₀^2 * ∏ i, B i) := by
    filter_upwards [hBound, hMass, eventually_gt_atTop (0 : ℝ)] with L hBound hMass hL
    have hT : 0 < T L := mul_pos (half_pos (packet7Radius_pos D)) hL
    letI : Fact (0 < T L) := ⟨hT⟩
    let M (i : Fin (n+1)) (y : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (T L) 0 y
    have hProd (y : Y) : ‖J L y‖ₑ^2 ≤ ENNReal.ofReal (C₀^2) * ∏ i, M i (y i) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hBound y) _)).trans_eq ?_
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      dsimp only [W]
      rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
      simp [M, referenceUV_torusSteinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
    letI (i : Fin (n+1)) : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0,hf i⟩⟩
    let μ := Measure.pi (fun i => (U L i).variation)
    have hMeas (i : Fin (n+1)) : Measurable (M i) :=
      referenceUV_torusSteinerWeight_measurable (T L) 0
    calc
      _ ≤ ∫⁻ y, ‖J L y‖ₑ^2 ∂μ :=
        lintegral_mono' (referenceUV_coefficientProduct_variation_le (U L)) le_rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal (C₀^2) * ∏ i, M i (y i) ∂μ := lintegral_mono hProd
      _ = ENNReal.ofReal (C₀^2) * ∏ i, ∫⁻ y, M i y ∂(U L i).variation := by
        have hm : Measurable (fun y : Y => ∏ i, M i (y i)) :=
          Finset.measurable_prod _ fun i _ => (hMeas i).comp (measurable_pi_apply i)
        rw [lintegral_const_mul _ hm]
        exact congrArg (ENNReal.ofReal (C₀^2) * ·) (lintegral_pi_mul _ _ hMeas)
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_prod_of_nonneg fun i _ => hB i]
        exact mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hMass hT i)
  have hNonneg : 0 ≤ C₀^2 * ∏ i, B i :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hB i)
  obtain ⟨v,hpair⟩ := kinetic_historyProduct_pair_tendsto U V hU J Jplane hJ hlim hNonneg hSq
  refine ⟨v, hpair.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hn
  have hT : 0 < T L := mul_pos (half_pos (packet7Radius_pos D)) hL
  letI : Fact (0 < T L) := ⟨hT⟩
  have hPin := nativeOrdinaryKineticHistory_pair_eq_pinned hEven D g L hL j hn
    S H.1.property H.2.val pick χ ψ β root (U L)
  have hCentral (y : Y) :=
    nativeOrdinaryKineticHistory_pinnedIntegral_eq_central hEven D g L hL j hn pick χ ψ β H root y
  dsimp only
  rw [dite_eq_left hT, hPin]
  exact congrArg (fun K : Y → ℂ => ∫ᵛ y, K y ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_coefficientProduct (U L)]) (funext fun y => (hCentral y).symm)

end TiltedIsing.Impl.Reference.Packet7R1
