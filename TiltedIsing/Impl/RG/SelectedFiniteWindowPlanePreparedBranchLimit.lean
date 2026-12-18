-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneCutVariation
import TiltedIsing.Impl.Reference.PositionPlaneTrimRatio
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep

/-! # The outgoing plane Taylor branches under moving prepared inputs -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- On the actual retained cut, the incoming words and ratio may move
together with the outgoing field divisor. A fixed Taylor branch then
converges in the outgoing spatial weight with its source slots intact. -/
theorem selectedPositionPlaneRetainedSubset_preparedBranch_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
        (slots : ∀ k, Nonempty (Fin (f k) ⊕ Fin (src k))) (hm : m ≤ 2)
        (keep : Fin m → Σ k, Fin (src k)) (scale : Fin (r+1) → ℂ) (factor : ℂ)
        {ι : Type} (l : Filter ι) (z : ι → ℂ) (z₀ : ℂ) (a : ι → ℂ) (a₀ : ℂ)
        (U : ι → ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
        (V : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
        (cap : ℝ≥0∞), cap < ⊤ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let mass {p q : ℕ} (μ : VectorMeasure ((Fin p ⊕ Fin q) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      let ν (z' : ℂ) (Y : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
        K.coefficient (nativePositionShellGeometryPAtRatio D j z') root dirs keep Y scale factor
      let trim := nativePositionTrimOfPositiveAtMostTwo (K.directions dirs)
        K.degree_even K.degree_pos hm
      let branch (a' : ℂ) (μ : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ)
        (b : trim.Branch) := a'^(K.degree/2) • trim.measure nativePositionTrimGeometryP μ b
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ ≤ 1/4 → Tendsto z l (𝓝 z₀) →
      (∀ᶠ x in l, ‖z x‖ ≤ 1/4) → (∀ x, ‖a x‖ ≤ 2) → ‖a₀‖ ≤ 2 → Tendsto a l (𝓝 a₀) →
      (∀ k, mass (V k) ≤ cap) → (∀ᶠ x in l, ∀ k, mass (U x k) ≤ cap) →
      (∀ k, Tendsto (fun x => mass (U x k - V k)) l (𝓝 0)) →
      (∀ x, IsFiniteMeasure (ν (z x) (U x)).variation) →
      ∀ b, Tendsto (fun x => ∫⁻ y, referencePlanar_steinerWeight κ ((R/2) • y)
        ∂(branch (a x) (ν (z x) (U x)) b - branch a₀ (ν z₀ V) b).variation) l (𝓝 0) := by
  obtain ⟨κv,hκv,hVar⟩ := selectedPositionPlaneRetainedSubset_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κm,hκm,hMass⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κv κm,lt_min hκv hκm,?_⟩
  intro i g j κ hκ hκcap r m f src β K root dirs hd slots hm keep scale factor ι l z z₀ a a₀
    U V cap hCap D R mass ν trim branch hg hz₀ hz hGuard ha ha₀ hDiv hV hU hDiff hFin b
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hν (v : ℂ) (hv : ‖v‖ ≤ 1/4)
      (Y : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (hY : ∀ k, mass (Y k) ≤ cap) : mass (ν v Y) < ⊤ :=
    hMass i g j v hg hv κ hκ.le (hκcap.trans (min_le_right ..)) K root dirs hd slots keep
      Y scale factor (fun k => (hY k).trans_lt hCap)
  have hν₀ := hν z₀ hz₀ V hV
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  letI : IsFiniteMeasure (ν z₀ V).variation := ⟨by
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt hν₀⟩
  letI : ∀ x, IsFiniteMeasure (ν (z x) (U x)).variation := hFin
  have hMove := hVar i g j hg κ hκ.le (hκcap.trans (min_le_left ..)) K root dirs hd slots
    keep scale factor l z z₀ hz₀ U V cap hCap hz hGuard hV hU hDiff
  have hEventually : ∀ᶠ x in l, mass (ν (z x) (U x)) < ⊤ := by
    filter_upwards [hGuard,hU] with x hx hUx
    exact hν (z x) hx (U x) hUx
  have hDiv' : Tendsto (fun x => ‖a x - a₀‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hDiv
  exact trim.planeMeasure_sub_tendsto_of_comparison b K.degree_pos R κ hR hκ
    (fun x => ν (z x) (U x)) (fun _ => ν z₀ V) hEventually (mass (ν z₀ V)) hν₀.ne
    (Eventually.of_forall fun _ => le_rfl) hMove a (fun _ => a₀) ha (fun _ => ha₀) hDiv'

end TiltedIsing.Impl.Reference.Packet7R1
