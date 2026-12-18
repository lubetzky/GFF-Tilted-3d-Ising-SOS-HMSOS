-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthFromSlots
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinGroupedBirthRows
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthMaskedRead
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Express the grouped birth comparison on the plane and moving measures
used by the propagation and masked read. -/
theorem selectedEarlierJoinGroupedBirthLimits_of_slotWords_onPlaneLabels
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
      ∀ {I : Type} (word : ∀ m : Fin 2, I → NativeEarlierJoinWord m.val)
        (moving : Side → ∀ (m : Fin 2) a, VM (word m a).degree m.val) (E : Fin 2 → I → ℝ≥0∞),
      (∀ m, (∑' a, E m a) < ⊤) → ENNReal.ofReal θ * (∑' a, E 0 a) ≤ 1/4 →
      (∀ m a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word m a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L
          (moving L m a - (word m a).measure)) l (𝓝 0)) →
      (∀ᶠ L in l,
        let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∀ m a, nativeJetMass (T L) κ (2*ρ) R R (word m a).dirs (moving L m a) ≤ E m a) →
      let V (r : ℕ) (k : Fin (r+2)) (a : I) : NativeEarlierJoinWord (earlierJoinBirthArity r k) :=
        word (wardEarlierJoinBirthSlotKind r k) a
      let birth := earlierJoinPlaneBirthFamily D g j V
      let A (L : Side) : ∀ a, VM (birth.2 a).degree 2 :=
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        earlierJoinMovingBirthMeasure D g j L.val V
          (fun r k => moving L (wardEarlierJoinBirthSlotKind r k))
      let J₀ := Σ r : ℕ, Fin (r+2) → I
      let K (p : J₀) :=
        NativePositionRetainedSubset (fun k => (V p.1 k (p.2 k)).degree)
          (fun k => (V p.1 k (p.2 k)).colors)
      let label : (Σ p : J₀, K p) ≃ birth.1 := @Equiv.sigmaAssoc ℕ (fun r => Fin (r+2) → I) (fun r p => K ⟨r,p⟩)
      let mass (L : Side) (a : birth.1) :=
        earlierJoinBirthOutgoingJetMass D κ ρ (R/2) (half_pos hR) L (birth.2 a).dirs (A L a)
      ∃ (Prc : birth.1 → ℝ≥0∞) (F : J₀ → ℝ≥0∞), (∑' a, Prc a) < ⊤ ∧ (∑' p, F p) < ⊤ ∧
        (∀ᶠ L in l, ∀ a, mass L a ≤ Prc a) ∧
        (∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ (R/2) (half_pos hR) L
          (A L a - (birth.2 a).measure)) l (𝓝 0)) ∧
        (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂(birth.2 a).measure.variation) < ⊤) ∧
        (∀ᶠ L in l, ∀ p, (∑' k : K p, mass L (label ⟨p,k⟩)) ≤ F p) := by
  obtain ⟨κ₀, θ, ρMin, hκ₀, hθ, hρMin, h⟩ := selectedEarlierJoinGroupedBirthLimits_of_slotWords P
  refine ⟨κ₀, θ, ρMin, hκ₀, hθ, hρMin, ?_⟩
  intro i g j D c R hR Side l T hz κ ρ hκ hCap hρ I word moving E hE hSmall hV hWords V birth A J₀ K label mass
  obtain ⟨price, budget, hPrice, hBudget, hMass, hLimit, hMoment, hGroup⟩ :=
    h i g j hz κ ρ hκ hCap hρ (I := I) word moving E hE hSmall hV hWords
  refine ⟨price, budget, hPrice, hBudget, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hMass] with L hL a
    rcases a with ⟨r, p, k⟩
    exact hL ⟨r,p,k⟩
  · rintro ⟨r,p,k⟩
    exact hLimit ⟨r,p,k⟩
  · rintro ⟨r,p,k⟩
    simpa only [birth, V, D, R, earlierJoinPlaneBirthFamily] using! hMoment ⟨r,p,k⟩
  · filter_upwards [hGroup] with L hL p
    rcases p with ⟨r,p⟩
    simpa only [mass, label, birth, A, K, V, D, R, earlierJoinPlaneBirthFamily,
      earlierJoinMovingBirthMeasure, Equiv.sigmaAssoc, Equiv.coe_fn_mk] using! hL ⟨r,p⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
