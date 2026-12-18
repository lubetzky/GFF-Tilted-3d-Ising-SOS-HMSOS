-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryUniformSeed
import TiltedIsing.Impl.Reference.PositionVariationHolomorphy
import all TiltedIsing.Impl.Reference.PositionUniformSteiner
import all TiltedIsing.Impl.Reference.PositionShellMassLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Compact coupling sets for the matched ordinary seed -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- On a compact set of activities, the actual selected plane seeds admit a finite net
in the incoming labelled mass. The centers are selected seeds on the same chart. -/
theorem selectedPositionOrdinaryTrackSeed_finiteNet_of_uniformMeasures
    (D : AdaptedInfraredCutoffData) (d κ ρ : ℝ) (hκ : 0 < κ) (hρ : 1 ≤ ρ)
    (U : ℂ → ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (Y : ℂ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let T (L : ℝ) := packet7InitialRadius D/2*L
    (∀ L, 1 ≤ T L → ∀ (l : base.1 0) S, DifferentiableOn ℂ (fun g => U g L 0 l S) (ball 0 d)) →
    (∃ M : base.1 0 → ℝ≥0∞, (∑' l, M l) < ⊤ ∧
      ∀ L, 1 ≤ T L → ∀ (hT : 0 < T L) g, g ∈ ball (0 : ℂ) d →
        letI : Fact (0 < (1 : ℝ)*T L) := ⟨by simpa only [one_mul] using hT⟩
        ∀ l, nativeJetMass (T L) (2*κ) ρ 1 1 (base.2.directions 0 l) (U g L 0 l) ≤ M l) →
    (∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
      nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (U g L 0 - Y g 0) ≤ δ) →
    ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 d →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g ∈ K, ∃ q ∈ Q,
        nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (Y g 0 - Y q.val 0) ≤ ε := by
  classical
  intro base T hDiff hEnvelope hConverge K hK hSub ε hε
  let f := nativePositionOrdinaryTrackSeedLabels.2.degree 0
  let a (l : nativePositionOrdinaryTrackSeedLabels.1 0) := ENNReal.ofReal (ρ ^ f l)
  let t := packet7InitialRadius D / 2
  have ht : 0 < t := packet7InitialRadius_half_pos _
  have hSide := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop (1 : ℝ)
  letI (l : nativePositionOrdinaryTrackSeedLabels.1 0) : Nonempty (Fin (nativePositionOrdinaryTrackSeedLabels.2.degree 0 l) ⊕ Fin (0 : Fin 2).val) :=
    ⟨.inl ⟨0, nativePositionOrdinaryTrackSeedLabels.2.positive 0 l⟩⟩
  obtain ⟨M, hM, hStrong⟩ := hEnvelope
  have ha (l : nativePositionOrdinaryTrackSeedLabels.1 0) : 1 ≤ a l := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have hLimit g (hg : g ∈ ball (0 : ℂ) d) l :
      Tendsto (fun L => VectorMeasure.etvDist (U g L 0 l) (Y g 0 l)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
    filter_upwards [hSide, hConverge δ hδ] with L hL hErr
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
    have h := hErr g hg
    have hPos : 0 < T L :=
      zero_lt_one.trans_le hL
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hPos,
      nativeJetFamilyMass, nativeJetMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul] at h
    refine le_trans ?_ ((ENNReal.le_tsum l).trans h)
    change _ ≤ a l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
      ∂(U g L 0 l - Y g 0 l).variation)
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact (lintegral_mono (referenceUV_torusSteinerWeight_one_le _ _ hκ.le)).trans
      (le_mul_of_one_le_left' (ha l))
  have hEnv L (hL : 1 ≤ t*L) g (hg : g ∈ ball (0 : ℂ) d) l :
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      a l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (2*κ) x ∂(U g L 0 l).variation) ≤ M l := by
    have h := hStrong L hL (zero_lt_one.trans_le hL) g hg l
    simp only [nativeJetMass, one_mul, Real.sqrt_one, one_pow, mul_one, div_one, one_smul] at h
    change _ ≤ M l
    exact h
  have hPlane g (hg : g ∈ ball (0 : ℂ) d) l :
      a l * (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(Y g 0 l).variation) ≤ M l :=
    receivingPlane_steinerMass_le_of_tendsto ht (by positivity) _ _ (hLimit g hg l) _ _
      ENNReal.ofReal_ne_top (fun L hL => hEnv L hL g hg l)
  by_cases hKnonempty : K.Nonempty
  swap
  · exact ⟨∅, fun g hg => (hKnonempty ⟨g,hg⟩).elim⟩
  obtain ⟨q₀, hq₀, hMax⟩ := hK.exists_isMaxOn hKnonempty continuous_norm.continuousOn
  have hq₀d := mem_ball_zero_iff.mp (hSub hq₀)
  let r := (‖q₀‖ + d) / 2
  have hrd : r < d := by dsimp [r]; linarith
  have hKr : K ⊆ ball 0 r := fun z hz => mem_ball_zero_iff.mpr
    ((isMaxOn_iff.mp hMax z hz).trans_lt (by dsimp [r]; linarith))
  have hLip g (hg : g ∈ K) q (hq : q ∈ K) l :
      VectorMeasure.etvDist (Y g 0 l) (Y q 0 l) ≤
        ENNReal.ofReal ((M l).toReal / (d-r) * dist g q) := by
    have hMl : M l ≠ ⊤ := ((ENNReal.le_tsum l).trans_lt hM).ne
    have hlim := ((hLimit g (hSub hg) l).add (tendsto_const_nhds
      (x := ENNReal.ofReal ((M l).toReal / (d-r) * dist g q)))).add (hLimit q (hSub hq) l)
    simp only [zero_add, add_zero] at hlim
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hSide] with L hL
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
    have hBound (z : ℂ) (hz : z ∈ ball 0 d) : (U z L 0 l).variation univ ≤ ENNReal.ofReal (M l).toReal := by
      rw [ENNReal.ofReal_toReal hMl, ← lintegral_one]
      exact (lintegral_mono (referenceUV_torusSteinerWeight_one_le _ _ (by positivity))).trans
        ((le_mul_of_one_le_left' (ha l)).trans (hEnv L hL z hz l))
    have hFin := receivingVariation_sub_le_of_differentiableOn (fun z => U z L 0 l)
      hrd ENNReal.toReal_nonneg (fun B _ => hDiff L hL l B)
      hBound (hKr hg) (hKr hq)
    calc
      _ ≤ VectorMeasure.etvDist (Y g 0 l) (U g L 0 l) +
          (VectorMeasure.etvDist (U g L 0 l) (U q L 0 l) +
            VectorMeasure.etvDist (U q L 0 l) (Y q 0 l)) :=
        (VectorMeasure.etvDist_triangle ..).trans (add_le_add le_rfl (VectorMeasure.etvDist_triangle ..))
      _ ≤ _ := by
        rw [VectorMeasure.etvDist_comm (Y g 0 l), add_assoc]
        exact add_le_add le_rfl (add_le_add hFin le_rfl)
  let row (q g : ℂ) (l : nativePositionOrdinaryTrackSeedLabels.1 0) :=
    a l * (∫⁻ x, referencePlanar_steinerWeight κ x ∂(Y g 0 l - Y q 0 l).variation)
  have hSpace (g : ℂ) (hg : g ∈ K) (q : ℂ) (hq : q ∈ K)
      (l : nativePositionOrdinaryTrackSeedLabels.1 0) :
      a l * (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(Y g 0 l - Y q 0 l).variation)
        ≤ M l + M l := by
    refine (mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)).trans ?_
    rw [lintegral_add_measure, mul_add]
    exact add_le_add (hPlane g (hSub hg) l) (hPlane q (hSub hq) l)
  have hCont (q : K) : Tendsto (fun g => ∑' l, row q g l) (𝓝[K] q.val) (𝓝 0) := by
    refine tendsto_massSum_zero_of_envelope (row q) (fun l => M l + M l)
      (by rw [ENNReal.tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hM,hM⟩) ?_ fun l => ?_
    · filter_upwards [self_mem_nhdsWithin] with g hg l
      exact (mul_le_mul' le_rfl (lintegral_mono fun x =>
        referencePlanar_steinerWeight_mono_parameter (2*κ) κ (by linarith) x)).trans
          (hSpace g hg q q.property l)
    have hMl : M l + M l ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨((ENNReal.le_tsum l).trans_lt hM).ne, ((ENNReal.le_tsum l).trans_lt hM).ne⟩
    refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
    have hExp : Tendsto (fun R : ℝ => Real.exp (-2*κ*R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith : -2*κ < 0)).2 tendsto_id)
    have hTail : Tendsto (fun R => ENNReal.ofReal (Real.exp (-2*κ*R)) * (M l + M l)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp) (Or.inr hMl)
    obtain ⟨R, hR, hSmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (ENNReal.tendsto_nhds_zero.mp hTail _ (ENNReal.half_pos hδ.ne'))).exists
    let A := ENNReal.ofReal ((1+R^2)^2 * Real.exp (2*κ*R))
    let B := ENNReal.ofReal (Real.exp (-2*κ*R))
    let C := (M l).toReal / (d-r)
    have hNear : Tendsto (fun g => (A * a l) * ENNReal.ofReal (C * dist g q.val)) (𝓝[K] q.val) (𝓝 0) := by
      have hContinuous : Continuous (fun g : ℂ => ENNReal.ofReal (C * dist g q.val)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.dist continuous_const))
      have h : Tendsto (fun g : ℂ => ENNReal.ofReal (C * dist g q.val)) (𝓝[K] q.val) (𝓝 0) := by
        simpa only [dist_self, mul_zero, ENNReal.ofReal_zero] using
          (hContinuous.continuousAt (x := q.val)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := K))
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := A * a l) h
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    filter_upwards [self_mem_nhdsWithin, ENNReal.tendsto_nhds_zero.mp hNear _ (ENNReal.half_pos hδ.ne')]
      with g hg hSmallNear
    calc
      row q g l ≤ a l * (∫⁻ x, A + B * referencePlanar_steinerWeight (2*κ) x
          ∂(Y g 0 l - Y q 0 l).variation) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
        unfold A B referencePlanar_steinerWeight referenceUV_steinerTupleWeight
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)]
        · apply ENNReal.ofReal_le_ofReal
          simpa only [show 2*κ-κ = κ by ring] using
            steinerWeight_le_of_largerExponent (2*κ) κ R hκ.le (by linarith) hR
              (Finset.univ.image x)
        · unfold referenceUV_steinerWeight
          positivity
      _ = (A * a l) * VectorMeasure.etvDist (Y g 0 l) (Y q 0 l) +
          B * (a l * (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(Y g 0 l - Y q 0 l).variation)) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul _ (referencePlanar_steinerWeight_measurable _), mul_add]
        unfold VectorMeasure.etvDist
        congr 1 <;> ac_rfl
      _ ≤ δ := ((add_le_add ((mul_le_mul' le_rfl (hLip g hg q q.property l)).trans hSmallNear)
        ((mul_le_mul' le_rfl (hSpace g hg q q.property l)).trans hSmall))).trans_eq (ENNReal.add_halves δ)
  have hNeighborhood (q : K) := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (ENNReal.tendsto_nhds_zero.mp (hCont q) ε hε)
  choose N hN hCover using hNeighborhood
  obtain ⟨Q, hQ⟩ := hK.elim_finite_subcover (fun q => interior (N q))
    (fun _ => isOpen_interior) fun g hg =>
      mem_iUnion.mpr ⟨⟨g,hg⟩, mem_interior_iff_mem_nhds.mpr (hN ⟨g,hg⟩)⟩
  refine ⟨Q, fun g hg => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hQ hg)
  obtain ⟨hqQ, hqN⟩ := mem_iUnion.mp hq
  refine ⟨q, hqQ, ?_⟩
  have hMass : (∑' l, row q g l) ≤ ε := hCover q ⟨interior_subset hqN,hg⟩
  simpa only [nativeJetPlaneFamilyMass, row, a, f, Pi.sub_apply, Real.sqrt_one, one_pow,
    mul_one, div_one, one_smul] using hMass

theorem selectedPositionOrdinaryTrackSeed_finiteNet
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (i : W.weights × DressedSourceParameter s.val b) (κ : ℝ) (hκ : 0 < κ) :
    let S := selectedPositionOrdinaryTrackSeed_uniformComparison P
    let H := S.choose_spec.2 ρ hρ
    ∀ hcap : κ ≤ S.choose,
    let data := H.choose_spec.choose_spec.2.2 i κ hκ hcap
    let Y := data.choose_spec.choose
    ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 H.choose →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K,
        ∀ g ∈ K, ∃ q ∈ Q,
          nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
            κ ρ 1 1 (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
            (Y g 0 - Y q.val 0) ≤ ε := by
  intro S H hcap data Y
  exact selectedPositionOrdinaryTrackSeed_finiteNet_of_uniformMeasures
    (packet7C3SelectedChart P i) H.choose κ ρ hκ hρ data.choose Y
    data.choose_spec.choose_spec.2.2.2.1 data.choose_spec.choose_spec.2.2.2.2.1
    data.choose_spec.choose_spec.2.2.2.2.2

end TiltedIsing.Impl.Reference.Packet7R1
