-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
public import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform
import TiltedIsing.Impl.Reference.W4MarkedSumsZeroSelected
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Numerical plane-mass bound of the sector-one marked UV seed

The finite-mass proof of `selectedMarkedUVPositionSeed_planeMass_lt_top_of_series`
(`W4MarkedPlaneMassUniform`) retains a numerical bound: the contact row contributes
`ρ² ‖c'‖` and the word rows at most `‖c'‖ C ‖u‖`, where `c'` is the bare contact amplitude of the
calibrated seed and `u = g / discriminant`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- **Numerical plane mass of the calibrated marked UV rows**, given the degree-priced series
bound of the pinned orders (the same hypothesis as in the finite-mass theorem). -/
theorem selectedMarkedUVPositionSeed_planeMass_le_of_series
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (κ κ₀ ρ C : ℝ) (hκ : κ ≤ κ₀ / 2)
    (h : (∑' r : ℕ, ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (ρ^f) * ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight (κ₀/2) x ∂
                (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) ≤ ENNReal.ofReal (C * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖)) :
    nativeJetPlaneFamilyMass (m := 1) ((markedUVPositionLabels G w).degree 1) κ ρ 1 1
      ((markedUVPositionLabels G w).directions 1) (selectedMarkedUVPositionSeed G g w 1) ≤
      ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
        ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ *
      (ENNReal.ofReal (ρ ^ 2) +
        ENNReal.ofReal (C * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖)) := by
  classical
  have hagg := markedUVRowWeightedMass_aggregate_le G w κ₀ ρ
    (g / ((packet7C3Parameters G).discriminant : ℂ)) C h
  unfold nativeJetPlaneFamilyMass
  simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [tsum_eq_single () (fun i hi => absurd (Subsingleton.elim i ()) hi)]
    rw [selectedMarkedUVPositionSeed_contact]
    letI : Nonempty (Fin (markedUVPositionDegree 1 (Sum.inl ())) ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have hw : Measurable (referencePlanar_steinerWeight
        (I := Fin (markedUVPositionDegree 1 (Sum.inl ())) ⊕ Fin 1) κ) :=
      referencePlanar_steinerWeight_measurable κ
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hw]
    have hWeight : referencePlanar_steinerWeight κ
        (0 : (Fin (markedUVPositionDegree 1 (Sum.inl ())) ⊕ Fin 1) → ℝ × ℝ) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
        (fun _ : Fin (markedUVPositionDegree 1 (Sum.inl ())) ⊕ Fin 1 => (0 : ℝ × ℝ)))) = 1
      rw [Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    rw [hWeight]
    change ENNReal.ofReal (ρ ^ 2) * (‖_‖ₑ • (1 : ℝ≥0∞)) ≤ _
    simp only [smul_eq_mul, mul_one]
    rw [mul_comm]
  · have hterm : ∀ q : NativeUVMarkedIndex,
        ENNReal.ofReal (ρ ^ markedUVPositionDegree 1 (Sum.inr q)) *
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂(selectedMarkedUVPositionSeed G g w 1
            (Sum.inr q)).variation ≤
        ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ *
          (ENNReal.ofReal (ρ ^ q.1.val) *
            (ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^ (q.2.1 + 1)) *
              markedUVRowWeightedMass G w κ₀ q)) := by
      intro q
      have hword := selectedMarkedUVPositionSeed_word G g w q
      let μ : ℂ := (g / ((packet7C3Parameters G).discriminant : ℂ)) ^ (q.2.1 + 1) *
        ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
          ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹))
      let ν := markedUVOrders G w q.1.val q.1.property.1 q.2.2 (q.2.1 + 1)
      have key : ∫⁻ x : (Fin q.1.val ⊕ Fin 1) → ℝ × ℝ, referencePlanar_steinerWeight κ x ∂
          (μ • ν).variation =
          ‖μ‖ₑ * ∫⁻ x, referencePlanar_steinerWeight κ x ∂ν.variation := by
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        rfl
      have hEq : ENNReal.ofReal (ρ ^ q.1.val) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (selectedMarkedUVPositionSeed G g w 1 (Sum.inr q)).variation =
          ENNReal.ofReal (ρ ^ q.1.val) * (‖μ‖ₑ * ∫⁻ x, referencePlanar_steinerWeight κ x ∂
            ν.variation) := by
        rw [hword]
        exact congrArg _ key
      have hmono : ∫⁻ x, referencePlanar_steinerWeight κ x ∂ν.variation ≤
          markedUVRowWeightedMass G w κ₀ q :=
        lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ hκ x
      have hpow : ‖(g / ((packet7C3Parameters G).discriminant : ℂ)) ^ (q.2.1 + 1)‖ₑ =
          ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^ (q.2.1 + 1)) := by
        rw [← ofReal_norm, norm_pow]
      change ENNReal.ofReal (ρ ^ q.1.val) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (selectedMarkedUVPositionSeed G g w 1 (Sum.inr q)).variation ≤ _
      have hμ : ‖μ‖ₑ = ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^
            (q.2.1 + 1)) *
          ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ := by
        rw [show μ = (g / ((packet7C3Parameters G).discriminant : ℂ)) ^ (q.2.1 + 1) *
          ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹))
          from rfl, enorm_mul, hpow]
      rw [hEq, hμ]
      calc
        _ ≤ ENNReal.ofReal (ρ ^ q.1.val) *
            (ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^ (q.2.1 + 1)) *
              ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
                ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ *
              markedUVRowWeightedMass G w κ₀ q) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
        _ = _ := by ring
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hagg

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}

/-- The relevant and irrelevant sector-one plane masses of the combined plane seed are bounded by
the total sector-one plane mass of the calibrated marked UV rows, and hence by
`B ‖bare contact amplitude‖` once `‖c'‖ (ρ² + C ‖u‖) ≤ B ‖amplitude‖`. -/
theorem packet7W4_combinedSeedPlaneMass_of_series
    (G : AdaptedInfraredCutoffData) (g : ℂ) (κ κ₀ ρ C B : ℝ) (hκ : κ ≤ κ₀ / 2)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (h : (∑' r : ℕ, ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (ρ^f) * ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight (κ₀/2) x ∂
                (markedUVOrders G 1 f hf.1 β (r+1)).variation
          else 0) ≤ ENNReal.ofReal (C * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖))
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hB : ‖(packet7C3ComplexOutgoingDensity G g 0 1)⁻¹ *
        ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ *
      (ρ ^ 2 + C * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) ≤
        B * ‖nativePositionMarkedContactAmplitude G g 1 0‖) :
    let base := Packet7W1SelectedCombinedBase G 1
    let Z := packet7W1SelectedCombinedPlaneSeed G g 1 seedP
    let m := ENNReal.ofReal (B * ‖nativePositionMarkedContactAmplitude G g 1 0‖)
    nativePositionPlaneRelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
    nativePositionPlaneIrrelevantMass base.2 κ ρ 1 1 Z ≤ m := by
  intro base Z m
  have hnum := selectedMarkedUVPositionSeed_planeMass_le_of_series G g 1 κ κ₀ ρ C hκ h
  have htot : nativeJetPlaneFamilyMass (base.2.degree 1) κ ρ 1 1 (base.2.directions 1) (Z 1) ≤ m := by
    refine hnum.trans ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC (norm_nonneg _)),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hsplit := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant base.2 κ ρ 1 1 Z
  rw [hsplit] at htot
  exact ⟨le_trans le_add_self htot, le_trans le_self_add htot⟩

/-- **Floor of the initial outgoing density** of the one-source sector, uniform over the charts of
a member: the only analytic input of the numerical plane-mass bound beyond the unconditional
estimates.  It holds with `δ = 1/2` for every member (`packet7W4_outgoingDensityFloor` in
`W4OutgoingDensityFloor.lean`, from `selectedNativeUVRestart_initialColumn_guards`), so the
plane-mass clause needs no extra input (`packet7W4_combinedSeedPlaneMassProp`). -/
def Packet7W4OutgoingDensityFloor (P : VacuumPacketOneMember W support s b) (δ d₀ : ℝ) : Prop :=
  0 < δ ∧ 0 < d₀ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d₀ →
    δ ≤ ‖packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1‖

/-- **Plane-mass bound of the combined plane seed, uniformly in the chart, under a density
floor.**  For every degree weight `ρ ≥ 1` there are a spatial threshold, a coupling radius and a
constant `B`, before the chart, such that the sector-one relevant and irrelevant plane masses of
the combined plane seed are at most `B ‖bare contact amplitude‖`, whatever the ordinary plane
seed. -/
theorem packet7W4_combinedSeedPlaneMass_uniform
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) {δ d₀ : ℝ}
    (hfloor : Packet7W4OutgoingDensityFloor P δ d₀) :
    ∃ κ₀ d B : ℝ, 0 < κ₀ ∧ 0 < d ∧ 0 ≤ B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d →
      ∀ κ : ℝ, κ ≤ κ₀ →
      ∀ seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
        let G := packet7C3SelectedChart P i
        let base := Packet7W1SelectedCombinedBase G 1
        let Z := packet7W1SelectedCombinedPlaneSeed G g 1 seedP
        let m := ENNReal.ofReal (B * ‖nativePositionMarkedContactAmplitude G g 1 0‖)
        nativePositionPlaneRelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
        nativePositionPlaneIrrelevantMass base.2 κ ρ 1 1 Z ≤ m := by
  obtain ⟨hδ, hd₀, hDens⟩ := hfloor
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨κ, d, C, hκ, hd, hC, H⟩ := markedUVOrders_jointPlaneMass_degreePriced_uniform
    K isCompact_Icc hpos 1 ρ hρ
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  have hs2 : 0 < s.val ^ 2 := pow_pos s.property 2
  let M := ρ ^ 2 + C * d
  have hM : 0 ≤ M := by positivity
  refine ⟨κ / 2, min (min (d * s.val ^ 2) d₀) (r / 2), 17 * M / (16 * δ ^ 2), half_pos hκ,
    lt_min (lt_min (mul_pos hd hs2) hd₀) (half_pos hr), by positivity, ?_⟩
  intro i g hg κ' hκ' seedP
  have hg1 : ‖g‖ ≤ d * s.val ^ 2 := hg.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hg2 : ‖g‖ ≤ d₀ := hg.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hg3 : g ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr
    (hg.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))
  have hdisc := packet7W4_selectedChart_discriminant_ge P i
  have hΔ : 0 < (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
    hs2.trans_le hdisc
  have hu : ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤ d := by
    rw [norm_div, Complex.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    calc ‖g‖ ≤ d * s.val ^ 2 := hg1
      _ ≤ d * (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
        mul_le_mul_of_nonneg_left hdisc hd.le
  have hseries := H _ (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 _ hu
  have hdiv : (16 / 17 : ℝ) ≤ ‖nativeDivisor (packet7C3SelectedChart P i) g 0‖ := by
    have hd1 : nativeDivisor (packet7C3SelectedChart P i) g 0 =
        1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 := rfl
    have h1 := norm_sub_norm_le (1 : ℂ)
      (-packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)
    rw [sub_neg_eq_add, norm_neg, norm_one, ← hd1] at h1
    linarith [hratio i g hg3]
  have hdfloor := hDens i g hg2
  have hB : ‖(packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1)⁻¹ *
        ((((packet7InitialRadius (packet7C3SelectedChart P i) / 2) *
          (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℝ) : ℂ)⁻¹)‖ *
      (ρ ^ 2 + C * ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖) ≤
        17 * M / (16 * δ ^ 2) *
          ‖nativePositionMarkedContactAmplitude (packet7C3SelectedChart P i) g 1 0‖ := by
    have hamp : ‖nativePositionMarkedContactAmplitude (packet7C3SelectedChart P i) g 1 0‖ =
        ‖nativeDivisor (packet7C3SelectedChart P i) g 0‖ *
          ‖packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1‖ *
        ‖((((packet7InitialRadius (packet7C3SelectedChart P i) / 2) *
          (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℝ) : ℂ))‖⁻¹ := by
      unfold nativePositionMarkedContactAmplitude
      rw [norm_div, norm_mul, div_eq_mul_inv]
    rw [hamp, norm_mul, norm_inv, norm_inv]
    set a := ‖packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1‖ with ha
    set n := ‖nativeDivisor (packet7C3SelectedChart P i) g 0‖ with hn
    set q := ‖((((packet7InitialRadius (packet7C3SelectedChart P i) / 2) *
          (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℝ) : ℂ))‖⁻¹ with hq
    have hq0 : 0 ≤ q := by positivity
    have hXM : ρ ^ 2 + C * ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤ M :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hC.le)
    have hX0 : 0 ≤ ρ ^ 2 + C * ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ :=
      by positivity
    have h1 : a⁻¹ * (ρ ^ 2 + C * ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖) ≤
        δ⁻¹ * M := mul_le_mul (inv_anti₀ hδ hdfloor) hXM hX0 (by positivity)
    have h2 : δ⁻¹ * M ≤ 17 * M / (16 * δ ^ 2) * (n * a) := by
      have : δ⁻¹ * M = 17 * M / (16 * δ ^ 2) * ((16 / 17) * δ) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hdiv hdfloor hδ.le (by linarith)) (by positivity)
    calc a⁻¹ * q * _ = (a⁻¹ * (ρ ^ 2 + C * ‖g / ((packet7C3Parameters
            (packet7C3SelectedChart P i)).discriminant : ℂ)‖)) * q := by ring
      _ ≤ 17 * M / (16 * δ ^ 2) * (n * a) * q := mul_le_mul_of_nonneg_right (h1.trans h2) hq0
      _ = _ := by ring
  exact packet7W4_combinedSeedPlaneMass_of_series (packet7C3SelectedChart P i) g κ' κ ρ C _ hκ' seedP
    hseries (by linarith) hC.le hB

/-- **`Packet7W4CombinedSeedPlaneMass` under a density floor.**  For every degree weight `ρ ≥ 1`
there are thresholds `κ₀ d B₀` before the chart such that the clause holds for all `R ≤ d`,
`κ ≤ κ₀`, `B₀ ≤ B`, every chart and every ordinary plane seed. -/
theorem packet7W4_combinedSeedPlaneMassProp_of_densityFloor
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) {δ d₀ : ℝ}
    (hfloor : Packet7W4OutgoingDensityFloor P δ d₀) :
    ∃ κ₀ d B₀ : ℝ, 0 < κ₀ ∧ 0 < d ∧ 0 ≤ B₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (R ε κ B : ℝ), R ≤ d → κ ≤ κ₀ → B₀ ≤ B →
      ∀ seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
        Packet7W4CombinedSeedPlaneMass P i R ε κ ρ B seedP := by
  obtain ⟨κ₀, d, B₀, hκ₀, hd, hB₀, H⟩ := packet7W4_combinedSeedPlaneMass_uniform P ρ hρ hfloor
  refine ⟨κ₀, d, B₀, hκ₀, hd, hB₀, fun i R ε κ B hR hκ hB seedP g hpre => ?_⟩
  have hg : ‖g.1‖ ≤ d := (mem_ball_zero_iff.mp g.property).le.trans hR
  obtain ⟨h1, h2⟩ := H i g.1 hg κ hκ (seedP g)
  have hle : ENNReal.ofReal (B₀ * ‖nativePositionMarkedContactAmplitude
      (packet7C3SelectedChart P i) g.1 1 0‖) ≤ ENNReal.ofReal (B * ‖nativePositionMarkedContactAmplitude
      (packet7C3SelectedChart P i) g.1 1 0‖) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  exact ⟨h1.trans hle, h2.trans hle⟩

end TiltedIsing.Impl.Reference.Packet7R1
