-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthLimit

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed births on the plane use the same tuples and retained subsets
as the finite-volume birth family. -/
@[expose] noncomputable def earlierJoinPlaneBirthFamily
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {I : (r : ℕ) → Fin (r+2) → Type}
    (words : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k)) :
    Σ H : Type, H → NativeEarlierJoinWord 2 :=
  ⟨Σ (r : ℕ) (p : ∀ k, I r k),
      NativePositionRetainedSubset (fun k => (words r k (p k)).degree)
        (fun k => (words r k (p k)).colors),
    fun a =>
      let r := a.1
      let p := a.2.1
      let K := a.2.2
      let dirs k := (words r k (p k)).dirs
      ⟨K.degree, K.colors, K.directions dirs, K.degree_even, K.degree_pos,
        fun l => let z := K.pick (.inr (.inr l)); (words r z.1 (p z.1)).dirs_length z.2,
        earlierJoinPlaneBirthCoefficient D g j dirs (fun k => (words r k (p k)).measure) K⟩⟩

/-- Evaluate the finite-volume coefficient at the plane family's labels. -/
@[expose] noncomputable def earlierJoinMovingBirthMeasure
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {I : (r : ℕ) → Fin (r+2) → Type}
    (V : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
    (U : ∀ r k a, VM (V r k a).degree (earlierJoinBirthArity r k))
    (a : (earlierJoinPlaneBirthFamily D g j V).1) :
    VM ((earlierJoinPlaneBirthFamily D g j V).2 a).degree 2 :=
  let r := a.1
  let p := a.2.1
  earlierJoinBirthCoefficient D g L j 0 (fun k => (V r k (p k)).dirs)
    (earlierJoinBirthSlots r) (fun k => U r k (p k)) (fun _ => 1) a.2.2

/-- The moving measures form the finite-volume family used by the birth
read and the birth price. -/
theorem earlierJoinBirthFamily_eq_movingBirthMeasures
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {I : (r : ℕ) → Fin (r+2) → Type}
    (V : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
    (U : ∀ r k a, VM (V r k a).degree (earlierJoinBirthArity r k)) :
    (earlierJoinBirthFamily D g L j (fun r k a => {V r k a with measure := U r k a})).2 =
      fun a => {(earlierJoinPlaneBirthFamily D g j V).2 a with
        measure := earlierJoinMovingBirthMeasure D g j L V U a} := by
  funext a
  rcases a with ⟨r, p, K⟩
  rfl

private theorem earlierJoinBirth_spatialMass_le_of_tupleMass
    {I : Type*} (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 < ρ) (hR : 0 < R)
    (f : I → ℕ) (dirs : ∀ a, Fin (f a) → List (Fin 2)) (word : ∀ a, VM (f a) 2)
    (C : ℝ≥0∞) (hMass : nativeJetFamilyMass f T κ ρ R R dirs word ≤ C) (a : I) :
    let price := ENNReal.ofReal (ρ^(f a) * (Real.sqrt R)^(f a) *
      R^(ordinaryJetOrder (dirs a) + 2) / R^2)
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(word a).variation) ≤ price⁻¹ * C := by
  intro price
  have hPrice : price ≠ 0 := by dsimp [price]; positivity
  unfold nativeJetFamilyMass at hMass
  have hSingle := (ENNReal.le_tsum (f := fun b => nativeJetMass T κ ρ R R
    (dirs b) (word b)) a).trans hMass
  change price * (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(word a).variation) ≤ C
    at hSingle
  have h := mul_le_mul' (le_rfl (a := price⁻¹)) hSingle
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hPrice ENNReal.ofReal_ne_top, one_mul] at h

/-- A price for the retained-subset sum controls the spatial moment of
each signed birth and gives its moving plane comparison at the half scale. -/
theorem selectedEarlierJoinBirthCoefficient_tendsto_plane_of_tuplePrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (κ ρ : ℝ),
      0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ < 1/4 →
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      let mass (q : ℝ) (hq : 0 < q) (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < q*T L) := ⟨mul_pos hq
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (q*T L) κ (q • x) ∂μ.variation
      ∀ {r : ℕ} {f : Fin (r+2) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (dirs : ∀ k, Fin (f k) → List (Fin 2)),
      (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
      ∀ (U : Side → ∀ k, VM (f k) (earlierJoinBirthArity r k))
        (V : ∀ k, VM (f k) (earlierJoinBirthArity r k)) (C : ℝ≥0∞),
      C < ⊤ →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V k).variation) < ⊤) →
      (∀ k, Tendsto (fun L => mass R hR L (U L k - V k)) l (𝓝 0)) →
      let K := NativePositionRetainedSubset f β
      let moving (L : Side) (a : K) :=
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        earlierJoinBirthCoefficient D g L.val j 0 dirs (earlierJoinBirthSlots r) (U L) (fun _ => 1) a
      (∀ᶠ L in l,
        let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetFamilyMass (fun a : K => a.degree) (T L) κ ρ (R/2) (R/2)
          (fun a : K => a.directions dirs) (moving L) ≤ C) →
      ∀ a : K, let plane := earlierJoinPlaneBirthCoefficient D g j dirs V a
        Tendsto (fun L => mass (R/2) (half_pos hR) L (moving L a - plane)) l (𝓝 0) ∧
        (∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂plane.variation) < ⊤ := by
  obtain ⟨κ₀, hκ₀, hCmp⟩ := selectedEarlierJoinBirthCoefficient_tendsto_plane P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ ρ hκ hk hρ D hz Side l T R hR mass r f β dirs hd hf U V C hC hV hLim
    K moving hPrice a plane
  let price := ENNReal.ofReal (ρ^a.degree * (Real.sqrt (R/2))^a.degree *
    (R/2)^(ordinaryJetOrder (a.directions dirs) + 2) / (R/2)^2)
  have hPrice₀ : price ≠ 0 := by dsimp [price]; positivity
  have hB : price⁻¹ * C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hPrice₀).lt_top hC
  have hBound : ∀ᶠ L in l, mass (R/2) (half_pos hR) L (moving L a) ≤ price⁻¹ * C := by
    filter_upwards [hPrice] with L hL
    let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    exact earlierJoinBirth_spatialMass_le_of_tupleMass (T L) κ ρ (R/2) hρ (half_pos hR)
      (fun a : K => a.degree) (fun a => a.directions dirs) (moving L) C hL a
  obtain ⟨hLimit, hMoment, _⟩ :=
    hCmp i g j κ hκ hk hz a dirs hd hf U V (price⁻¹ * C) hB hV hLim hBound
  exact ⟨hLimit, hMoment⟩

/-- Assemble the weighted convergence and finite plane moments of the
retained fibres on the same dependent label family. -/
theorem earlierJoinBirthFamily_weightedLimits_of_fibres
    {Side : Type} (l : Filter Side) {I : ℕ → Type} {K : ∀ r, I r → Type}
    {degree : (Σ r p, K r p) → ℕ}
    (A : Side → ∀ a, VM (degree a) 2) (V : ∀ a, VM (degree a) 2)
    (mass : ∀ a, Side → VM (degree a) 2 → ℝ≥0∞)
    (planeMass : ∀ a, VM (degree a) 2 → ℝ≥0∞)
    (h : ∀ r p (k : K r p),
      let a : Σ r p, K r p := ⟨r, p, k⟩
      Tendsto (fun L => mass a L (A L a - V a)) l (𝓝 0) ∧ planeMass a (V a) < ⊤) :
    (∀ a, Tendsto (fun L => mass a L (A L a - V a)) l (𝓝 0)) ∧
      (∀ a, planeMass a (V a) < ⊤) :=
  ⟨fun ⟨r, p, k⟩ => (h r p k).1, fun ⟨r, p, k⟩ => (h r p k).2⟩

/-- A summable price on retained labels bounds each fibre. The resulting
fibre comparisons assemble the propagation limits on the dependent family. -/
theorem earlierJoinBirthFamily_weightedLimits_of_retainedPrices
    {Side : Type} (l : Filter Side) {I : ℕ → Type} {K : ∀ r, I r → Type}
    {degree : (Σ r p, K r p) → ℕ}
    (A : Side → ∀ a, VM (degree a) 2) (V : ∀ a, VM (degree a) 2)
    (mass : ∀ a, Side → VM (degree a) 2 → ℝ≥0∞)
    (planeMass : ∀ a, VM (degree a) 2 → ℝ≥0∞)
    (jetMass : Side → (Σ r p, K r p) → ℝ≥0∞)
    (C : (Σ r p, K r p) → ℝ≥0∞) (hC : (∑' a, C a) < ⊤)
    (hPrice : ∀ᶠ L in l, ∀ a, jetMass L a ≤ C a)
    (h : ∀ r p (B : ℝ≥0∞), B < ⊤ →
      (∀ᶠ L in l, (∑' k : K r p, jetMass L ⟨r,p,k⟩) ≤ B) →
      ∀ k : K r p, let a : Σ r p, K r p := ⟨r,p,k⟩
      Tendsto (fun L => mass a L (A L a - V a)) l (𝓝 0) ∧ planeMass a (V a) < ⊤) :
    (∀ a, Tendsto (fun L => mass a L (A L a - V a)) l (𝓝 0)) ∧
      (∀ a, planeMass a (V a) < ⊤) := by
  refine earlierJoinBirthFamily_weightedLimits_of_fibres (K := K) l A V mass planeMass ?_
  intro r p k
  let embed : K r p → Σ r p, K r p := fun k => ⟨r,p,k⟩
  have hInjective : Function.Injective embed :=
    (sigma_mk_injective (i := r)).comp (sigma_mk_injective (i := p))
  let B := ∑' k : K r p, C (embed k)
  have hB : B < ⊤ := (ENNReal.tsum_comp_le_tsum_of_injective hInjective C).trans_lt hC
  refine h r p B hB (hPrice.mono fun L hL => ?_) k
  exact ENNReal.tsum_le_tsum (fun k => hL (embed k))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
