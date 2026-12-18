-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Ward tests in adapted momentum coordinates -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open MeasureTheory
open TiltedIsing.Impl.Reference
open scoped SchwartzMap

/-- The supported native profile product gives an admissible punctured Ward
test after the determinant-one momentum change. Its adapted integral has
the pairing normalization. -/
theorem packet8WardAdaptedTest_of_profiles
    (P : GMT20Parameters) {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)}
    (h : Packet8WardTestProfiles U ψ J₁ J₂) :
    let φ := fun p => packet8ProfileFourier J₁ (P.chart (-p)) *
      packet8ProfileFourier J₂ (P.chart p)
    HasCompactSupport (packet8ProfileFourier J₁) ∧
      HasCompactSupport (packet8ProfileFourier J₂) ∧
      Continuous φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∀ M : ℝ × ℝ → ℂ,
        (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * (∫ p, φ p * M (P.chart p)) =
          packet8PlanePairing ψ M := by
  intro φ
  let e := P.chartCLE
  have hφ : φ = (fun k => (ψ k : ℂ)) ∘ e := by
    funext p
    have hneg : P.chart (-p) = -P.chart p := e.map_neg p
    change packet8ProfileFourier J₁ (P.chart (-p)) *
      packet8ProfileFourier J₂ (P.chart p) = (ψ (P.chart p) : ℂ)
    rw [hneg, h.2.2.2.1]
    obtain ⟨V, _, hV, hOne⟩ := h.2.2.2.2.1
    by_cases hz : ψ (P.chart p) = 0
    · simp only [hz, Complex.ofReal_zero, zero_mul]
    · rw [hOne _ (hV (subset_tsupport ψ hz)), mul_one]
  have hs : HasCompactSupport (fun k => (ψ k : ℂ)) := by
    apply h.2.1.mono
    intro k hk hz
    exact hk (by simp [hz])
  have hzero : ψ 0 = 0 := by
    by_contra hnonzero
    exact (h.2.2.1 (subset_tsupport ψ hnonzero)).2 (Set.mem_singleton _)
  have hJ₁ : HasCompactSupport (packet8ProfileFourier J₁) := by
    have heq : packet8ProfileFourier J₁ = (fun k => (ψ k : ℂ)) ∘ Homeomorph.neg _ := by
      funext k
      change packet8ProfileFourier J₁ k = (ψ (-k) : ℂ)
      simpa only [neg_neg] using h.2.2.2.1 (-k)
    rw [heq]
    exact hs.comp_homeomorph (Homeomorph.neg _)
  refine ⟨hJ₁, h.2.2.2.2.2.1, ?_, ?_, ?_, fun M => ?_⟩
  · rw [hφ]
    exact (Complex.continuous_ofReal.comp h.1.continuous).comp e.continuous
  · rw [hφ]
    exact hs.comp_homeomorph e.toHomeomorph
  · rw [hφ]
    simp [hzero]
  · have hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1 := P.chartCLE_det
    have hmap : Measure.map e volume = volume := by
      change Measure.map e.toLinearEquiv.toLinearMap volume = volume
      have hn : LinearMap.det e.toLinearEquiv.toLinearMap ≠ 0 := hdet.trans_ne one_ne_zero
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, hdet, inv_one,
        abs_one, ENNReal.ofReal_one, one_smul]
    have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      ⟨e.continuous.measurable, hmap⟩
    have hi := he.integral_comp' (g := fun k => (ψ k : ℂ) * M k)
    rw [hφ]
    unfold packet8PlanePairing
    have hπ : 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 := by ring
    rw [hπ]
    exact congrArg (fun z : ℂ => ((((2 * Real.pi) ^ 2 : ℝ) : ℂ))⁻¹ * z) hi

end TiltedIsing.Impl.RG.Weak51
