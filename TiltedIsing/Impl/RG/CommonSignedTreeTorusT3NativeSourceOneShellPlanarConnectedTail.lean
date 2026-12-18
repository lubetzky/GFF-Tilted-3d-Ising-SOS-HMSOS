-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDegreeTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPlanarMass
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPhysicalTail
import Mathlib.Tactic

/-! # The omitted complete degrees in the periodized planar series -/

public section

namespace TiltedIsing.Impl.RG

open Classical Transfer

/-- The planar series and its omitted degrees have summable chart norms.
At the physical degree cap the omission spends the finite-size reserve.
Both sums use the same source word and the same signed selection chart. -/
theorem periodizedSourcedBBFConnected_tail_le_of_point
    (H s₀ : ℝ) (hH : 0 < H) (hs₀ : 0 < s₀) :
    ∃ rate > 0, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ {nd : ℕ}, (Fin nd ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) →
    ∀ (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
    let s := infraredScale D.shell k
    let Γ := torusFirstStepModePeriodLattice T
    s ≤ s₀ →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ (κ c ρ cg c₁ cΓ P : ℝ), 0 ≤ κ → 0 ≤ c → ∀ (hρ : 0 < ρ),
    0 < cg → 0 ≤ c₁ → cΓ ≤ cg → 0 ≤ P →
    SourceRGShellBounds D k (κ + c) c₁ cΓ g →
    ∀ (ζ : ℂ), ζ ≠ 0 →
    ∀ {m : ℕ} (e : Fin m → ℤ × ℤ), 0 < m →
    ∀ (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows), V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
    let G := finiteVolumeBBFLiftedUnitPairing D (finiteVolumeBBFFlavorTwist D.shell.p θ) g s cg
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    let U := (V.normAt (κ + c) ρ s).toReal
    let W := (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
    c₁ / cg * U + s ^ 2 * P * W ≤ 1 →
    let C (r : ℕ) (d : Fin (r + 1) → ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m d a
    let retained (r : ℕ) := ∑ d : Fin (r + 1) → Fin (2 * nd), C r (fun i => (d i).val)
    let full (r : ℕ) := ∑' d, C r d
    (∀ r, Summable (fun d => ‖C r d‖)) ∧ Summable (fun r => ‖full r‖) ∧
      Summable (fun r => ‖retained r - full r‖) ∧
      ‖(∑' r, retained r) - ∑' r, full r‖ ≤
        6 * W * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) := by
  obtain ⟨rate, hRate, hWinding⟩ := witnessLastMode_physicalVacuumDegreeTail_le_winding H 4 5 s₀
    hH (by norm_num) (by norm_num) hs₀
  refine ⟨rate, hRate, ?_⟩
  intro T hT nd grid D k g s Γ hs₁ θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg
    ζ hζ m e hm V F hV hF G hPoint hReserve U W hSmall C retained full
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let u (n : ℕ) := ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ) V F (κ + c) ρ s n b
  let v (n : ℕ) := ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s n b
  obtain ⟨hDegree, hFull, hTail⟩ := sourcedPlanarConnected_tail_le_of_allocations
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) (c₁ / cg) (s ^ 2 * P) U W
    (by positivity) (by positivity) (div_nonneg hc₁ hcg.le) (by positivity)
    ENNReal.toReal_nonneg hReserve u v
    (fun _ => Finset.sum_nonneg (fun _ _ => sourcedMixedPlanarColorMass_nonneg ..))
    (fun _ => Finset.sum_nonneg (fun _ _ => sourcedMixedPlanarColorMass_nonneg ..))
    (sourcedMixedPlanarColorMass_bulk_cap_le V F (κ + c) ρ s hρ hs hV)
    (sourcedMixedPlanarColorMass_sourced_cap_le e hm.ne' V F (κ + c) ρ s hρ hs hV hF) hSmall
    (fun _ d a => periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m d a)
    (fun _ d a root hr => periodizedSourcedBBFColorChartSum_norm_le_of_point Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V F d a root hr hV hF hPoint)
  refine ⟨hDegree, hFull, (hTail (2 * nd)).1, (hTail (2 * nd)).2.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hWinding T hT grid s hs.le hs₁) (by dsimp [W]; positivity)

end TiltedIsing.Impl.RG
