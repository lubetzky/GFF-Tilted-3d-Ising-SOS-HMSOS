-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinarySeedSpatialReserve
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedSpatialReserve
import TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
public import TiltedIsing.Impl.Reference.PositionOrdinarySeedNeutral
import Mathlib.Tactic

/-! # A common period tail for the actual signed UV seed -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual matched UV measures converge in the weighted receiving mass
with a period threshold chosen before the coupling. The degree weight
can be chosen after the spatial cap. -/
theorem selectedPositionOrdinaryTrackSeed_uniformComparison_neutral
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ ρ ≥ (1 : ℝ), ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let base := nativePositionOrdinaryTrackSeedLabels
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      ∃ (U : ℂ → ℝ → NativePositionWords base.2) (Y : ℂ → NativePositionWords base.2),
      (∀ (L : ℝ), 1 ≤ T L → ∀ g ∈ ball (0 : ℂ) d,
        ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (U g L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) ∧
      (∀ (L : ℝ), 1 ≤ T L → ∀ g ∈ ball (0 : ℂ) d,
        nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (U g L 0) ≤
          ENNReal.ofReal (C * ‖g‖)) ∧
      (∀ g ∈ ball (0 : ℂ) d,
        nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (Y g 0) ≤
          ENNReal.ofReal (C * ‖g‖)) ∧
      (∀ (L : ℝ), 1 ≤ T L → ∀ (l : base.1 0) S,
        DifferentiableOn ℂ (fun g => U g L 0 l S) (ball 0 d)) ∧
      (∃ M : base.1 0 → ℝ≥0∞, (∑' l, M l) < ⊤ ∧
        ∀ L, 1 ≤ T L → ∀ (hT : 0 < T L) g, g ∈ ball (0 : ℂ) d →
          letI : Fact (0 < (1 : ℝ) * T L) := ⟨by simpa only [one_mul] using hT⟩
          ∀ l, nativeJetMass (T L) (2*κ) ρ 1 1 (base.2.directions 0 l) (U g L 0 l) ≤ M l) ∧
      (∀ g (l : base.1 0), PlaneFlavourNeutral D (base.2.colors 0 l) ∨ Y g 0 l = 0) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
        nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0)
          (U g L 0 - Y g 0) ≤ ε := by
  classical
  obtain ⟨k, hk, hSigned⟩ := selectedCenteredZeroInput_signedBudget_withSpatialReserve P
  obtain ⟨da, hda, hAna⟩ := selectedNativeInitialRatio_differentiableOn_disc P
  refine ⟨k/2, half_pos hk, ?_⟩
  intro ρ hρ
  have hρle : ρ ≤ 24*ρ := by linarith
  have hρBig : 1 ≤ 24*ρ := hρ.trans hρle
  obtain ⟨d,C,hd,hC,U,Uplane,hNeutral,hPlane,hU⟩ := hSigned (24*ρ) (by positivity)
  obtain ⟨dz,Cz,hdz,hCz,hGuard⟩ := selectedNativeUV_kinetic_le P
  let δ := min (min d dz) da / 4
  have hδ : 0 < δ := by positivity
  have hδU : 2*δ < d := by
    dsimp only [δ]
    linarith [(min_le_left (min d dz) da).trans (min_le_left d dz)]
  have hδZ : 2*δ < dz := by
    dsimp only [δ]
    linarith [(min_le_left (min d dz) da).trans (min_le_right d dz)]
  have hδA : 2*δ < da := by
    dsimp only [δ]
    linarith [min_le_right (min d dz) da]
  refine ⟨δ/2,6*C,half_pos hδ,by positivity,?_⟩
  intro i κ hκ hκcap base D c T
  let Q := packet7C3Parameters D
  let t := c/2
  let z (g : ℂ) := nativeStepRatio D g 0
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let Side := {T : ℝ // 1 ≤ T}
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let γ (g : ℂ) := g / (Q.discriminant : ℂ)
  let μ (g : ℂ) (L : ℝ) := nativeCenteredC3KineticCoefficient Q t (t*L) 0 (z g) a
  let μplane (g : ℂ) (ω : ℤˣ) :=
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 (z g) ω q))).map
      nativeCenteredKineticPositions
  let Ut (L : ℝ) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    if h : 1 ≤ t*L then U f hf β width ⟨t*L,h⟩ r else 0
  let Kt (g : ℂ) (L : ℝ) (w : ℤˣ) := if 1 ≤ t*L then μ g L w else 0
  let A (L : ℝ) (g : ℂ) := nativeCenteredZeroMeasure (z g) (γ g) (Ut L) (Kt g L)
  let V (g : ℂ) := nativeCenteredZeroMeasure (z g) (γ g) (fun f hf β r => Uplane f hf β width r) (μplane g)
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have htL : Tendsto (fun L : ℝ => t*L) atTop atTop := tendsto_id.const_mul_atTop ht
  have hAu (g : ℂ) (L : ℝ) (h : 1 ≤ t*L) :
      A L g = nativeCenteredZeroMeasure (z g) (γ g) (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ g L) := by
    simp only [A, Ut, Kt, dite_eq_left h, ite_eq_left h]
  have hlim (g : ℂ) (hg : ‖g‖ < d) (l : NativeCenteredZeroIndex) :
      Tendsto (fun L => VectorMeasure.etvDist (A L g l) (V g l)) atTop (𝓝 0) := by
    refine tendsto_centeredZeroMeasure_of_orders (z g) (γ g) Ut _ (Kt g) (μplane g) (fun f hf β r => ?_) (fun w => ?_) l
    · exact tendsto_c3_side_variation t ht (fun T => U f hf β width T r) (Uplane f hf β width r)
        (fun ε hε => (hPlane f hf β r ε hε).mono fun T hT => hT width)
    · refine (((hU i g hg).1 w).2.comp htL).congr' ?_
      filter_upwards [htL.eventually_ge_atTop 1] with L hL
      simp only [Kt, ite_eq_left hL, Function.comp_apply, μ]
      rfl
  let e (l : NativeCenteredZeroIndex) := match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let price (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l))
  have hprice (l : NativeCenteredZeroIndex) : 1 ≤ price l := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have hweight (l : NativeCenteredZeroIndex) : price l ≤ ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hρ) hρle _)
  letI hnonempty (l : NativeCenteredZeroIndex) : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, nativePositionOrdinaryTrackSeedLabels.2.positive 0 l⟩⟩
  have hEnv (g : ℂ) (hg : ‖g‖ ≤ δ) (L : ℝ) (hSide : 1 ≤ t*L) (l : NativeCenteredZeroIndex) :
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
      price l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x ∂(A L g l).variation) ≤
        ENNReal.ofReal (C*‖g‖) * e l := by
    have hgU : ‖g‖ < d := hg.trans_lt (by linarith)
    have hgZ : ‖g‖ < dz := hg.trans_lt (by linarith)
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le hSide) ht.le
    let g₀ : ℂ := (2*δ : ℝ)
    let z₀ := nativeStepRatio D g₀ 0
    let γ₀ := g₀ / (Q.discriminant : ℂ)
    let U₀ := Ut L
    let K₀ := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z₀ a
    have hn : ‖g₀‖ = 2*δ := Complex.norm_of_nonneg (by positivity)
    have hg₀U : ‖g₀‖ < d := hn ▸ hδU
    have hg₀Z : ‖g₀‖ < dz := hn ▸ hδZ
    have hDisc : (Q.discriminant : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Q.discriminant_pos'.ne'
    have hg₀ : g₀ ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
    have hγ₀ : γ₀ ≠ 0 := div_ne_zero hg₀ hDisc
    have hγ : ‖γ g‖ ≤ ‖γ₀‖/2 := by
      simp only [γ, γ₀, norm_div, hn]
      have he : 2*δ / ‖(Q.discriminant : ℂ)‖ / 2 = δ / ‖(Q.discriminant : ℂ)‖ := by ring
      rw [he]
      exact div_le_div_of_nonneg_right hg (norm_nonneg _)
    have hfactor : C * ‖g₀‖ * (‖γ g‖/‖γ₀‖) = C*‖g‖ := by
      simp only [γ, γ₀, norm_div]
      rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hDisc)]
      field_simp [norm_ne_zero_iff.mpr hg₀]
    letI positive : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
    have h₀sum : (∑' l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x
        ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l).variation)) ≤ ENNReal.ofReal (C*‖g₀‖) := by
      simpa only [U₀, Ut, dite_eq_left hSide, z₀, γ₀, K₀] using
        (nativeCenteredZeroMeasure_steinerMass_le (t*L) k z₀ γ₀
          (fun f hf β r => U f hf β width ⟨t*L,hSide⟩ r) K₀ (24*ρ)).trans
            (((hU i g₀ hg₀U).2 L hL hSide).2.2.1)
    have h₀ (l₀ : NativeCenteredZeroIndex) :
        ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l₀) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x
            ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l₀).variation) ≤ ENNReal.ofReal (C*‖g₀‖) :=
      (ENNReal.le_tsum (f := fun l => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x
        ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l).variation)) l₀).trans h₀sum
    have hAsum : (∑' l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x ∂(A L g l).variation)) ≤ ENNReal.ofReal (C*‖g‖) := by
      rw [hAu g L hSide]
      exact (nativeCenteredZeroMeasure_steinerMass_le (t*L) k (z g) (γ g)
        (fun f hf β r => U f hf β width ⟨t*L,hSide⟩ r) (μ g L) (24*ρ)).trans
          (((hU i g hgU).2 L hL hSide).2.2.1)
    have h (l₀ : NativeCenteredZeroIndex) :
        ENNReal.ofReal (ρ^nativeCenteredZeroDegree l₀) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x ∂(A L g l₀).variation) ≤
            ENNReal.ofReal (C*‖g₀‖*(‖γ g‖/‖γ₀‖)) := by
      rw [hfactor]
      exact (mul_le_mul' (hweight l₀) le_rfl).trans ((ENNReal.le_tsum
        (f := fun l => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x ∂(A L g l).variation)) l₀).trans hAsum)
    have he := nativeCenteredZeroMeasure_weightedEnvelope_of_comparison
      (hGuard i g hgZ).2.1 (hGuard i g₀ hg₀Z).2.1 hγ₀ hγ U₀ (Kt g L) K₀
      (t*L) k ρ (C*‖g₀‖) (zero_le_one.trans hρ) (by positivity) h₀ h l
    rw [hfactor] at he
    exact he
  have hsum (x : ℝ) (hx : 0 ≤ x) : (∑' l, ENNReal.ofReal (C*x) * e l) ≤ ENNReal.ofReal (6*C*x) := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*x)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hP (g : ℂ) (hg : ‖g‖ ≤ δ) (l : NativeCenteredZeroIndex) :
      price l * (∫⁻ x, referencePlanar_steinerWeight k x ∂(V g l).variation) ≤
        ENNReal.ofReal (C*‖g‖) * e l :=
    receivingPlane_steinerMass_le_of_tendsto ht hk.le (fun L => A L g l) (V g l)
      (hlim g (hg.trans_lt (by linarith)) l) _ _
      ENNReal.ofReal_ne_top
      (fun L hL => hEnv g hg L hL l)
  let M (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*δ) * e l
  have hM : (∑' l, M l) < ⊤ := (hsum δ hδ.le).trans_lt ENNReal.ofReal_lt_top
  let KG := closedBall (0 : ℂ) (δ/2)
  have hKG (g : ℂ) (hg : g ∈ KG) : ‖g‖ ≤ δ :=
    (mem_closedBall_zero_iff.mp hg).trans (half_le_self hδ.le)
  have hEval L (hL : 1 ≤ t*L) (l : NativeCenteredZeroIndex) S :
      DifferentiableOn ℂ (fun g => A L g l S) (ball 0 δ) := by
    simp only [A, Kt, ite_eq_left hL]
    exact nativeCenteredZeroMeasure_differentiableOn_of_ratio Q t (t*L) a z (Ut L)
      ((hAna i).mono (ball_subset_ball (by linarith)))
      (fun g hg => (hGuard i g ((mem_ball_zero_iff.mp hg).trans (by linarith))).2.2) l S
  have hVlim (l : NativeCenteredZeroIndex) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∀ᶠ L in atTop, ∀ g ∈ KG, VectorMeasure.etvDist (A L g l) (V g l) ≤ ε := by
    apply receivingVariation_uniform_tendsto_of_bounded (A · · l) (V · l)
      (show 3*δ/4 < δ by linarith) (show 0 ≤ 6*C*δ by positivity) (isCompact_closedBall _ _)
    · exact closedBall_subset_ball (by linarith)
    · filter_upwards [htL.eventually_ge_atTop 1] with L hL
      refine ⟨?_, ?_⟩
      · exact fun S _ => hEval L hL l S
      · intro g hg
        have hg' : ‖g‖ ≤ δ := (mem_ball_zero_iff.mp hg).le
        letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
        rw [← lintegral_one]
        refine (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le (t*L) k hk.le x)).trans ?_
        refine (le_mul_of_one_le_left' (hprice l)).trans ((hEnv g hg' L hL l).trans ?_)
        exact ((ENNReal.le_tsum l).trans (hsum ‖g‖ (norm_nonneg _))).trans
          (ENNReal.ofReal_le_ofReal (by gcongr))
    · exact fun g hg => hlim g ((hKG g hg).trans_lt (by linarith)) l
    · exact hε
  have hVar l ε (hε : (0 : ℝ≥0∞) < ε) :
      ∀ᶠ L in atTop, ∀ g ∈ KG, price l * VectorMeasure.etvDist (A L g l) (V g l) ≤ ε := by
    have h0 : price l ≠ 0 := (zero_lt_one.trans_le (hprice l)).ne'
    have hFin : price l ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp : 0 < ε / price l := ENNReal.div_pos_iff.mpr ⟨hε.ne', hFin⟩
    filter_upwards [hVlim l _ hp] with L hL g hg
    exact (mul_le_mul' le_rfl (hL g hg)).trans_eq (by
      rw [mul_comm, ENNReal.div_mul_cancel h0 hFin])
  have hT₀ := htL.eventually_ge_atTop 1
  have hWeighted := receivingSteinerSum_uniform_tendsto_of_envelope
    (K := KG) (fun L => t*L) (hT₀.mono fun _ h => zero_lt_one.trans_le h) hκ.le (hκcap.trans_lt (by linarith)) price
    (fun l => M l + M l) (by rw [ENNReal.tsum_add]; exact ENNReal.add_lt_top.2 ⟨hM,hM⟩) A V hVar
    (show ∀ᶠ L in atTop, ∀ g ∈ KG, ∀ l, ∀ hT : 0 < t*L,
      letI : Fact (0 < t*L) := ⟨hT⟩
      price l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) k x ∂(A L g l - V g l).variation) ≤
        M l + M l from by
      filter_upwards [hT₀] with L hL g hg l hT
      letI : Fact (0 < t*L) := ⟨hT⟩
      have hTorus := hEnv g (hKG g hg) L hL l
      have hPlane := hP g (hKG g hg) l
      have hMG : ENNReal.ofReal (C*‖g‖) * e l ≤ M l :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hKG g hg) hC.le)) le_rfl
      refine (mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)).trans ?_
      rw [lintegral_add_measure, mul_add]
      exact add_le_add (hTorus.trans hMG) (((mul_le_mul' le_rfl
        (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (t*L) k hk.le))).trans hPlane).trans hMG))
  let U₀ (g : ℂ) (L : ℝ) : NativePositionWords base.2 :=
    Fin.cases (A L g) fun _ l => PEmpty.elim l
  let Y₀ (g : ℂ) : NativePositionWords base.2 := Fin.cases (V g) fun _ l => PEmpty.elim l
  have hSmall g (hg : g ∈ ball (0 : ℂ) (δ/2)) : ‖g‖ ≤ δ :=
    hKG g (ball_subset_closedBall hg)
  refine ⟨U₀,Y₀,?_,?_,?_,?_,?_,?_,?_⟩
  · intro L hL g hg hT read mask hmask
    have hL' := pos_of_mul_pos_right hT ht.le
    have hgU := (hSmall g hg).trans_lt (show δ < d by linarith)
    letI : Fact (0 < t*L) := ⟨hT⟩
    let J := rescaleEven (1+z g)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 (z g))
    let row l := nativeCenteredPairedWord c L (t*L) a (nativeCenteredZeroColors l) (A L g l)
    have hRows : ∀ u, HasSum (fun l => (basis _).coord u (row l)) ((basis _).coord u J) := by
      rw [show row = fun l => nativeCenteredPairedWord c L (t*L) a (nativeCenteredZeroColors l) (A L g l) from rfl]
      simp_rw [hAu g L hL]
      exact ((((hU i g hgU).2 L hL' hL).2.2.2.2 hρBig).2.2)
    have hRead := nativeReceiving_hasSum_of_coordinateReconstruction c L 0 _ J row row
      (ordinaryZeroSeed_projection_eq D g L) (fun _ => rfl) hRows read hmask
    rw [hmask] at hRead
    rw [hmask]
    simp only [nativePositionTorusTrackTarget, ite_true, Nat.zero_add]
    change HasSum (fun l => read (nativeOrdinaryPairedJetWord c L (t*L) a
      (nativeCenteredZeroColors l) (fun _ => []) (A L g l))) _
    simpa only [nativeOrdinaryPairedJetWord_nil, row] using hRead
  · intro L hL g hg
    have hT : 0 < t*L := zero_lt_one.trans_le hL
    letI : Fact (0 < t*L) := ⟨hT⟩
    have hT' : 0 < T L := hT
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT', nativeJetFamilyMass, nativeJetMass,
      Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans (hsum ‖g‖ (norm_nonneg _))
    letI : Nonempty (Fin (base.2.degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0, base.2.positive 0 l⟩⟩
    exact (mul_le_mul' le_rfl (lintegral_mono (referenceTorus_torusSteinerWeight_mono (t*L)
      (hκcap.trans (half_le_self hk.le))))).trans (hEnv g (hSmall g hg) L hL l)
  · intro g hg
    simp only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans (hsum ‖g‖ (norm_nonneg _))
    letI : Nonempty (Fin (base.2.degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0, base.2.positive 0 l⟩⟩
    exact (mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter k κ (hκcap.trans (half_le_self hk.le)) x)).trans
        (hP g (hSmall g hg) l)
  · intro L hL l S
    exact (hEval L hL l S).mono (ball_subset_ball (half_le_self hδ.le))
  · refine ⟨M,hM,?_⟩
    intro L hL hT g hg l
    letI : Fact (0 < t*L) := ⟨hT⟩
    letI : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := hnonempty l
    simp only [nativeJetMass, one_mul, Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
    exact ((mul_le_mul' le_rfl (lintegral_mono
      (referenceTorus_torusSteinerWeight_mono (t*L) (show 2*κ ≤ k by linarith)))).trans
      (hEnv g (hSmall g hg) L hL l)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hSmall g hg) hC.le)) le_rfl)
  · intro g l
    exact nativeCenteredZeroMeasure_neutral_of_chiralitySupport D (z g) (γ g)
      (fun f hf β r => Uplane f hf β width r) (μplane g)
      (fun f hf β r hr ω hω => hNeutral f hf β width r hr ω hω) l
  · intro ε hε
    filter_upwards [hT₀, hWeighted ε hε] with L hL hL' g hg
    have hT : 0 < t*L := zero_lt_one.trans_le hL
    letI : Fact (0 < t*L) := ⟨hT⟩
    have hT' : 0 < T L := hT
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT', nativeJetFamilyMass, nativeJetMass,
      Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans (hL' g (ball_subset_closedBall hg) hT)
    exact mul_le_mul' le_rfl (lintegral_mono fun _ => le_rfl)

/-- The actual matched UV measures converge in the weighted receiving mass
with a period threshold chosen before the coupling. The degree weight
can be chosen after the spatial cap. -/
theorem selectedPositionOrdinaryTrackSeed_uniformComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ ρ ≥ (1 : ℝ), ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let base := nativePositionOrdinaryTrackSeedLabels
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      ∃ (U : ℂ → ℝ → NativePositionWords base.2) (Y : ℂ → NativePositionWords base.2),
      (∀ (L : ℝ), 1 ≤ T L → ∀ g ∈ ball (0 : ℂ) d,
        ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (U g L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) ∧
      (∀ (L : ℝ), 1 ≤ T L → ∀ g ∈ ball (0 : ℂ) d,
        nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (U g L 0) ≤
          ENNReal.ofReal (C * ‖g‖)) ∧
      (∀ g ∈ ball (0 : ℂ) d,
        nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (Y g 0) ≤
          ENNReal.ofReal (C * ‖g‖)) ∧
      (∀ (L : ℝ), 1 ≤ T L → ∀ (l : base.1 0) S,
        DifferentiableOn ℂ (fun g => U g L 0 l S) (ball 0 d)) ∧
      (∃ M : base.1 0 → ℝ≥0∞, (∑' l, M l) < ⊤ ∧
        ∀ L, 1 ≤ T L → ∀ (hT : 0 < T L) g, g ∈ ball (0 : ℂ) d →
          letI : Fact (0 < (1 : ℝ) * T L) := ⟨by simpa only [one_mul] using hT⟩
          ∀ l, nativeJetMass (T L) (2*κ) ρ 1 1 (base.2.directions 0 l) (U g L 0 l) ≤ M l) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
        nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0)
          (U g L 0 - Y g 0) ≤ ε := by
  obtain ⟨κ₀,hκ₀,hSeed⟩ := selectedPositionOrdinaryTrackSeed_uniformComparison_neutral P
  refine ⟨κ₀,hκ₀,?_⟩
  intro ρ hρ
  obtain ⟨d,C,hd,hC,hSeed'⟩ := hSeed ρ hρ
  refine ⟨d,C,hd,hC,?_⟩
  intro i κ hκ hκ₀' base D c T
  obtain ⟨U,Y,hRows,hTorus,hPlane,hDiff,hEnv,_,hLimit⟩ := hSeed' i κ hκ hκ₀'
  exact ⟨U,Y,hRows,hTorus,hPlane,hDiff,hEnv,hLimit⟩

end TiltedIsing.Impl.Reference.Packet7R1
