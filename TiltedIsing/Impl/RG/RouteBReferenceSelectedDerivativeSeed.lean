-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedRead
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedVariation
import all TiltedIsing.Impl.Reference.SelectedKineticInput
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWeightedInput
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import all TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import TiltedIsing.Impl.Reference.NativeCoefficientLift
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput

/-! # Cutoff-first ordinary rows with the depth-zero derivative subtraction -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Grassmann
  GMT20Parameters TwoBlock

/-- The selected cutoff-first rows, together with the derivative Diracs,
give the masked ordinary input. The bare families converge at half
the common Steiner exponent. The kinetic measures can coincide at
every period, so their difference is zero. -/
theorem packet9RouteB_selectedDerivativeSeed_read_and_comparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    let K := Icc (s.val / (4 * (1 + b*s.val))) (1/2 : ℝ)
    let Side := {T : ℝ // 1 ≤ T}
    have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ f hf β w (T : Side) top r,
        let hT := zero_lt_one.trans_le T.property
        letI : Fact (0 < T.val) := ⟨hT⟩
        Tendsto (fun M => VectorMeasure.etvDist (U f hf β w T r)
          (nativeUVC3TopCoefficient T w hT (hpos w.property) top 0 M r
            Fin.elim0 β (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
      (∀ f hf β w r, Tendsto (fun T : Side =>
        VectorMeasure.etvDist (U f hf β w T r) (V f hf β w r)) atTop (𝓝 0)) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c / 2
        let z := nativeStepRatio D g 0
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let w : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
        let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)
        let γ := g / (Q.discriminant : ℂ)
        let A (T : Side) (v : I) := nativeCenteredZeroMeasure z γ
          (fun f hf β r => U f hf β w T r) (fun _ => 0) (.inl v)
        let B (v : I) := nativeCenteredZeroMeasure z γ
          (fun f hf β r => V f hf β w r) (fun _ => 0) (.inl v)
        (((∑' v : I, ENNReal.ofReal (ρ^v.1.val) *
          ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂(B v).variation) ≤ ENNReal.ofReal (C * ‖g‖)) ∧
        (Tendsto (fun L : ℝ => if hL : 1 ≤ t*L then
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
          ∑' v : I, ENNReal.ofReal (ρ^v.1.val) *
            ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(A ⟨t*L,hL⟩ v - B v).variation
          else 0) atTop (𝓝 0))) ∧
        ∀ (L : ℝ), 0 < L → ∀ (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let X := nativePositionTorusTrackTarget D g 1 0 0 L 0
          let bare (v : I) := nativeCenteredPairedWord c L T a v.2.2 (A ⟨T,hSide⟩ v)
          let atoms (l : NativePositionLocalLabel 0) :=
            nativeSuccessorPairedJetWord (m := 0) c L T a (nativePositionLocalWordLabels.colors 0 l)
              (nativePositionLocalWordLabels.directions 0 l)
              (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l))
          let mask := nativeReceivingLowModeProjection c L 0
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Y, read (mask Y) = read Y) →
            HasSum (fun l => read (Sum.elim bare atoms l)) (read (mask X)) := by
  intro K Side hpos
  obtain ⟨κ,hκ,H⟩ := selectedCenteredZeroInput_signedBudget_withCutoffLimits P
  refine ⟨κ,hκ,?_⟩
  intro ρ hρ
  have hρ' : 1 ≤ 24*ρ := by linarith
  obtain ⟨d,C,hd,hC,U,V,_,hCut,hVol,hRead⟩ := H (24*ρ) (zero_lt_one.trans_le hρ')
  obtain ⟨dz,_,hdz,_,hGuard⟩ := selectedNativeUV_kinetic_le P
  let δ := min d dz / 4
  have hδ : 0 < δ := div_pos (lt_min hd hdz) (by norm_num)
  refine ⟨δ,6*C,hδ,by positivity,U,V,hCut,?_,?_⟩
  · intro f hf β w r
    exact ENNReal.tendsto_nhds_zero.mpr fun ε hε => (hVol f hf β r ε hε).mono (fun _ h => h w)
  · intro i g hg D Q c t z a w I γ A B
    have hgU : ‖g‖ < d := hg.trans (by dsimp [δ]; linarith [min_le_left d dz])
    have hgZ : ‖g‖ < dz := hg.trans (by dsimp [δ]; linarith [min_le_right d dz])
    constructor
    · let side (L : ℝ) : Side := ⟨max 1 (t*L),le_max_left _ _⟩
      have ht : 0 < t := packet7C3PositionScale_pos D
      have hSideLimit : Tendsto side atTop atTop := by
        apply tendsto_atTop.mpr
        intro T
        filter_upwards [(tendsto_id.const_mul_atTop ht).eventually_ge_atTop T.val] with L hL
        exact hL.trans (le_max_right _ _)
      let g₀ : ℂ := (2*δ : ℝ)
      let z₀ := nativeStepRatio D g₀ 0
      let γ₀ := g₀ / (Q.discriminant : ℂ)
      have hn : ‖g₀‖ = 2*δ := Complex.norm_of_nonneg (by positivity)
      have hg₀U : ‖g₀‖ < d := hn ▸ (by dsimp [δ]; linarith [min_le_left d dz])
      have hg₀Z : ‖g₀‖ < dz := hn ▸ (by dsimp [δ]; linarith [min_le_right d dz])
      have hDisc : (Q.discriminant : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Q.discriminant_pos'.ne'
      have hg₀ : g₀ ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
      have hγ₀ : γ₀ ≠ 0 := div_ne_zero hg₀ hDisc
      have hγ : ‖γ‖ ≤ ‖γ₀‖/2 := by
        simp only [γ, γ₀, norm_div, hn]
        rw [show 2*δ / ‖(Q.discriminant : ℂ)‖ / 2 = δ / ‖(Q.discriminant : ℂ)‖ by ring]
        exact div_le_div_of_nonneg_right hg.le (norm_nonneg _)
      have hfactor : C*‖g₀‖*(‖γ‖/‖γ₀‖) = C*‖g‖ := by
        simp only [γ, γ₀, norm_div]
        rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hDisc)]
        field_simp [norm_ne_zero_iff.mpr hg₀]
      let env : NativeCenteredZeroIndex → ℝ≥0∞ := fun l => ENNReal.ofReal (C*‖g‖) *
        match l with
        | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
        | .inr _ => 1
      have hEnv : (∑' v : I, env (.inl v)) < ⊤ :=
        (ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective env).trans_lt
          ((nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)))
      have hLim (v : I) : Tendsto (fun L => VectorMeasure.etvDist (A (side L) v) (B v)) atTop (𝓝 0) := by
        let weight : ℂ := (1+z)⁻¹ ^ (v.1.val/2) * γ^(v.2.1+1)
        have h := (ENNReal.tendsto_nhds_zero.mpr
          (fun ε hε => (hVol v.1.val v.1.property.1 v.2.2 (v.2.1+1) ε hε).mono (fun _ he => he w))).comp
            hSideLimit
        have h' := ENNReal.Tendsto.const_mul h (a := ‖weight‖ₑ) (Or.inr enorm_ne_top)
        rw [mul_zero] at h'
        refine h'.congr fun L => ?_
        let u := U v.1.val v.1.property.1 v.2.2 w (side L) (v.2.1+1)
        let v₀ := V v.1.val v.1.property.1 v.2.2 w (v.2.1+1)
        change ‖weight‖ₑ * VectorMeasure.etvDist u v₀ =
          VectorMeasure.etvDist (weight • u) (weight • v₀)
        rw [VectorMeasure.etvDist, VectorMeasure.etvDist, ← smul_sub,
          VectorMeasure.variation_smul, Measure.smul_apply]
        rfl
      have hMass (L : ℝ) (hL : 1 ≤ t*L) (v : I) :
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
          ENNReal.ofReal (ρ^v.1.val) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A (side L) v).variation) ≤ env (.inl v) := by
        have hLpos : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hL) ht.le
        let : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
        let U₀ f hf β r := U f hf β w ⟨t*L,hL⟩ r
        let K₀ := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z₀ a
        let row₀ := nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀
        have hBudget := (nativeCenteredZeroMeasure_steinerMass_le (t*L) κ z₀ γ₀ U₀ K₀ (24*ρ)).trans
          (((hRead i g₀ hg₀U).2 L hLpos hL).2.2.1)
        have hRow₀ := (ENNReal.le_tsum (f := fun l : NativeCenteredZeroIndex =>
          ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
            ∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(row₀ l).variation) (.inl v)).trans hBudget
        have hRow := nativeCenteredZeroWord_weightedMass_le_of_comparison
          (U₀ v.1.val v.1.property.1 v.2.2 (v.2.1+1)) (referenceUV_torusSteinerWeight (t*L) κ)
          (hGuard i g hgZ).2.1 (hGuard i g₀ hg₀Z).2.1 hγ₀ hγ ρ (C*‖g₀‖)
          (zero_le_one.trans hρ) (by positivity) hRow₀
        have he : side L = ⟨t*L,hL⟩ := Subtype.ext (max_eq_right hL)
        rw [he]
        refine hRow.trans_eq ?_
        rw [hfactor, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        have h8 : ENNReal.ofReal (1/8 : ℝ) = (8 : ℝ≥0∞)⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        have h2 : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/8),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2), h8, h2, mul_assoc]
      have hWeighted := packet9RouteB_seedBareMass_tendsto_zero_of_envelope (fun v : I => v.1.val)
        (fun v => zero_lt_two.trans_le v.1.property.1) ht hκ hρ (fun L => A (side L)) B
        (fun v => env (.inl v)) hEnv hLim hMass
      refine ⟨?_, hWeighted.2.congr ?_⟩
      · calc
          _ ≤ ∑' v : I, env (.inl v) := ENNReal.tsum_le_tsum hWeighted.1
          _ ≤ ENNReal.ofReal (C*‖g‖) * 6 :=
            (ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective env).trans
              (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖))
          _ = ENNReal.ofReal (6*C*‖g‖) := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
      · intro L
        by_cases hL : 1 ≤ t*L
        · simp only [dite_eq_left hL, show side L = ⟨t*L,hL⟩ from Subtype.ext (max_eq_right hL)]
          rfl
        · simp only [dite_eq_right hL]
    · intro L hL hSide T X bare atoms mask
      let : Fact (0 < c/2*L) := ⟨zero_lt_one.trans_le hSide⟩
      let J := rescaleEven (1+z)⁻¹
        (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
          nativeCenteredKinetic Q c L 0 z)
      let Kt := nativeCenteredC3KineticCoefficient Q t T 0 z a
      let signed := nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ))
        (fun f hf β r => U f hf β w ⟨T,hSide⟩ r) Kt
      let row l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (signed l)
      have hCoords : ∀ u, HasSum (fun l => (basis _).coord u (row l)) ((basis _).coord u J) :=
        (((hRead i g hgU).2 L hL hSide).2.2.2.2 hρ').2.2
      have hJ : mask J = mask X := ordinaryZeroSeed_projection_eq D g L
      refine packet9RouteB_derivativeSeed_maskedRead D g hL bare X ?_
      intro read hr
      have h := nativeReceiving_hasSum_of_coordinateReconstruction c L 0 X J row row
        hJ (fun _ => rfl) hCoords read hr
      rw [hr] at h
      refine h.congr_fun ?_
      intro l
      cases l <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
