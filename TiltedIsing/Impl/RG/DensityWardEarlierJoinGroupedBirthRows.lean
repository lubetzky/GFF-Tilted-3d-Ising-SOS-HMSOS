-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthEnvelope
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthPlaneFamily

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem groupedBirthPrice_tsum_lt_top {J H : Type} {K : J → Type}
    (e : (Σ a, K a) ≃ H) (P : H → ℝ≥0∞) (hP : (∑' a, P a) < ⊤) :
    (∑' a, ∑' k, P (e ⟨a,k⟩)) < ⊤ := by
  calc
    _ = ∑' z : Σ a, K a, P (e z) := (ENNReal.tsum_sigma' (f := fun z => P (e z))).symm
    _ = ∑' a, P a := e.tsum_eq P
    _ < ⊤ := hP

/-- The same retained-label price controls the signed birth comparison
and its finite fibres. The individual prices also supply the masked
read of the moving birth at the successor shell. -/
theorem selectedEarlierJoinGroupedBirthLimits_of_inputWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ θ ρMin : ℝ, 0 < κ₀ ∧ 0 < θ ∧ 0 < ρMin ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ρMin ≤ ρ →
      ∀ {I : ∀ r, Fin (r+2) → Type}
        (V : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
        (U : Side → ∀ r k a, VM (V r k a).degree (earlierJoinBirthArity r k))
        (E : ∀ r k, I r k → ℝ≥0∞) (B : ∀ r, Fin (r+2) → ℝ≥0∞) (M e : ℝ≥0∞),
      M < ⊤ → (∀ r k, (∑' a, E r k a) ≤ B r k) → (∀ r k, B r k < ⊤) →
      (∀ r, ∏ k, B r k ≤ M * e^r) → ENNReal.ofReal θ * e ≤ 1/4 →
      (∀ r k a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V r k a).measure.variation) < ⊤) →
      (∀ r k a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L
        (U L r k a - (V r k a).measure)) l (𝓝 0)) →
      (∀ᶠ L in l,
        let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∀ r k a, nativeJetMass (T L) κ (2*ρ) R R (V r k a).dirs (U L r k a) ≤ E r k a) →
      let K (r : ℕ) (p : ∀ k, I r k) :=
        NativePositionRetainedSubset (fun k => (V r k (p k)).degree) (fun k => (V r k (p k)).colors)
      let H := Σ r p, K r p
      let A (L : Side) (a : H) : VM a.2.2.degree 2 :=
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        earlierJoinBirthCoefficient D g L.val j 0 (fun k => (V a.1 k (a.2.1 k)).dirs)
          (earlierJoinBirthSlots a.1) (fun k => U L a.1 k (a.2.1 k)) (fun _ => 1) a.2.2
      let plane (a : H) : VM a.2.2.degree 2 :=
        earlierJoinPlaneBirthCoefficient D g j (fun k => (V a.1 k (a.2.1 k)).dirs)
          (fun k => (V a.1 k (a.2.1 k)).measure) a.2.2
      let J₀ := Σ r : ℕ, ∀ k, I r k
      let label : (Σ p : J₀, K p.1 p.2) ≃ H := @Equiv.sigmaAssoc ℕ (fun r => ∀ k, I r k) K
      let mass (L : Side) (a : H) :=
        earlierJoinBirthOutgoingJetMass D κ ρ (R/2) (half_pos hR)
          L (a.2.2.directions (fun k => (V a.1 k (a.2.1 k)).dirs)) (A L a)
      ∃ (Prc : H → ℝ≥0∞) (F : J₀ → ℝ≥0∞), (∑' a, Prc a) < ⊤ ∧ (∑' p, F p) < ⊤ ∧
        (∀ᶠ L in l, ∀ a, mass L a ≤ Prc a) ∧
        (∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ (R/2) (half_pos hR) L
          (A L a - plane a)) l (𝓝 0)) ∧
        (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂(plane a).variation) < ⊤) ∧
        (∀ᶠ L in l, ∀ p, (∑' k : K p.1 p.2, mass L (label ⟨p,k⟩)) ≤ F p) := by
  obtain ⟨θ, Γ, κP, hθ, hΓ, hκP, hPrices⟩ := selectedEarlierJoinBirth_retainedPrices_of_wordMajorants P
  obtain ⟨κC, hκC, hCompare⟩ := selectedEarlierJoinBirthFamily_tendsto_plane_of_retainedPrices P
  refine ⟨min κP κC, θ, 100 * Real.sqrt Γ, lt_min hκP hκC, hθ,
    mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ)), ?_⟩
  intro i g j D c R hR Side l T hz κ ρ hκ hCap hρMin I V U E B M e
    hM hE hB hProd hSmall hPlane hDiff hPriceWord K H A plane J₀ label mass
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρMin
  obtain ⟨Prc, hPrc, _, hP⟩ := hPrices (I := I) V E B M e hM hE hB hProd hSmall
  have hPull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hScale : ∀ᶠ L : Side in l, 1 ≤ R*L.val :=
    hPull.eventually ((tendsto_id.const_mul_atTop hR).eventually_ge_atTop 1)
  have hPrice : ∀ᶠ L in l, ∀ a, mass L a ≤ Prc a := by
    filter_upwards [hScale,hPriceWord] with L hScaleL hL
    rintro ⟨r,p,k⟩
    exact hP i g j L.val L.property hz hScaleL κ ρ hκ (hCap.trans (min_le_left ..)) hρMin (U L) hL r p k
  obtain ⟨hCmp,hPlaneMass⟩ := @hCompare i g j κ ρ hκ (hCap.trans (min_le_right ..)) hρ
    (hz.trans_lt (by norm_num)) I V U Prc hPrc hPlane hDiff hPrice
  let F (p : J₀) := ∑' k : K p.1 p.2, Prc (label ⟨p,k⟩)
  have hF : (∑' p, F p) < ⊤ := groupedBirthPrice_tsum_lt_top label Prc hPrc
  refine ⟨Prc,F,hPrc,hF,hPrice,?_,?_,?_⟩
  · intro a
    exact hCmp a
  · intro a
    exact hPlaneMass a
  · filter_upwards [hPrice] with L hL p
    exact ENNReal.tsum_le_tsum (fun k => hL (label ⟨p,k⟩))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
