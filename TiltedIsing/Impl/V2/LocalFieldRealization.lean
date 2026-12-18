-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.LocalFieldPolish
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
public import TiltedIsing.Frozen.V2.Defs.PinnedMode
public import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
public import TiltedIsing.Frozen.Defs.TestPairing
import all TiltedIsing.Impl.V2.LocalFieldFourier
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import TiltedIsing.Impl.RG.HeightCurrentGaussian

/-! # Realization of pinned cell fields in the frozen local Sobolev carrier -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TiltedIsing.V2

open TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG.Weak51 (packet10_heightPairing_measurable)

noncomputable section

private abbrev Height := ℤ × ℤ → ℤ

private def pinnedHeight (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (ψ : Plane → ℝ) (u : Plane) : ℝ :=
  cellHeight μ k h u - testPairing (μ : Measure Height) k ψ h

private theorem measurable_pinnedHeight (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (ψ : Plane → ℝ) : Measurable (pinnedHeight μ k h ψ) :=
  (measurable_cellHeight μ k h).sub measurable_const

private theorem boundedOnCompacts_pinnedHeight (μ : ProbabilityMeasure Height)
    (k : ℕ+) (h : Height) (ψ : Plane → ℝ) : BoundedOnCompacts (pinnedHeight μ k h ψ) := by
  intro K hK
  obtain ⟨C, _, hC⟩ := cellHeight_bounded_on_compact μ k h K hK
  exact ⟨C + ‖testPairing (μ : Measure Height) k ψ h‖, fun u hu =>
    (norm_sub_le _ _).trans (add_le_add_left (hC u hu) _)⟩

private theorem integral_windowMode_pinnedHeight (μ : ProbabilityMeasure Height)
    (k : ℕ+) (h : Height) {s : ℝ} {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) (i : Mode) :
    modeWeight s i.1 * (∫ u, windowMode χ j i u * pinnedHeight μ k h ψ u) =
      testPairing (μ : Measure Height) k (pinnedMode s ψ χ j i) h := by
  let F := windowMode χ j i
  let M := ∫ u, F u
  let c := testPairing (μ : Measure Height) k ψ h
  let v := cellHeight μ k h
  let w := modeWeight s i.1
  have hF := continuous_windowMode hχ j i
  have hFc := hasCompactSupport_windowMode hχ j i
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hMv : Integrable (fun u => v u * ψ u) := integrable_cellHeight_test μ k h ψ hψi hψc
  have hFv : Integrable (fun u => v u * F u) := integrable_cellHeight_test μ k h F hFi hFc
  have hψv : (∫ u, v u * ψ u) = c := integral_cellHeight_test μ k h ψ hψi hψc
  have hpinc : HasCompactSupport (pinnedMode s ψ χ j i) := by
    change HasCompactSupport (w • (F - M • ψ))
    exact (hFc.sub hψc.smul_left).smul_left
  have hpini : Integrable (pinnedMode s ψ χ j i) := by
    change Integrable (fun u => w * (F u - M * ψ u))
    exact (hFi.sub (hψi.const_mul M)).const_mul w
  rw [← integral_cellHeight_test μ k h _ hpini hpinc]
  calc
    _ = w * ((∫ u, v u * F u) - c * M) := by
      change w * (∫ u, F u * (v u - c)) = _
      simp_rw [mul_comm (F _), sub_mul]
      rw [integral_sub hFv (hFi.const_mul c), integral_const_mul]
    _ = _ := by
      have he (u : Plane) : v u * pinnedMode s ψ χ j i u =
          w * (v u * F u - M * (v u * ψ u)) := by
        change v u * (w * (F u - M * ψ u)) = _
        ring
      change _ = ∫ u, v u * pinnedMode s ψ χ j i u
      rw [funext he]
      rw [integral_const_mul, integral_sub hFv (hMv.const_mul M), integral_const_mul, hψv, mul_comm M c]

private def realizedHeight (μ : ProbabilityMeasure Height) {s : ℝ} (hs : 0 ≤ s)
    (ψ : Plane → ℝ) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (k : ℕ+) (h : Height) :
    LocalField s χ :=
  ⟨windowArraysOfFunction hχ hs (measurable_pinnedHeight μ k h ψ)
      (boundedOnCompacts_pinnedHeight μ k h ψ),
    windowArraysOfFunction_mem_closure hχ hs (measurable_pinnedHeight μ k h ψ)
      (boundedOnCompacts_pinnedHeight μ k h ψ)⟩

private theorem realizedHeight_coord (μ : ProbabilityMeasure Height) {s : ℝ} (hs : 0 ≤ s)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (k : ℕ+) (h : Height) (j : ℕ) (i : Mode) :
    (realizedHeight μ hs ψ hχ k h).coord j i =
      testPairing (μ : Measure Height) k (pinnedMode s ψ χ j i) h := by
  change windowArraysOfFunction hχ hs (measurable_pinnedHeight μ k h ψ)
      (boundedOnCompacts_pinnedHeight μ k h ψ) j i = _
  rw [windowArraysOfFunction_apply]
  exact integral_windowMode_pinnedHeight μ k h hψ hψc hχ j i

local instance : MeasurableSpace ModeArray := borel _
local instance : BorelSpace ModeArray := ⟨rfl⟩

private theorem measurable_modeArray_of_coordinates {F : Height → ModeArray}
    (hF : ∀ i, Measurable fun h => F h i) : Measurable F := by
  classical
  have : IsCountablyGenerated (atTop : Filter (Finset Mode)) :=
    atTop_countable_basis.isCountablyGenerated
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset Mode))
    (f := fun t h => ∑ i ∈ t, lp.single 2 i (F h i)) ?_ ?_
  · intro t
    exact Finset.measurable_sum t fun i _ =>
      (lp.isometry_single (p := 2) i).continuous.measurable.comp (hF i)
  · exact tendsto_pi_nhds.mpr fun h => lp.hasSum_single (by norm_num) (F h)

private theorem measurable_realizedHeight (μ : ProbabilityMeasure Height) {s : ℝ} (hs : 0 ≤ s)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (k : ℕ+) :
    Measurable (realizedHeight μ hs ψ hχ k) := by
  change Measurable[_, borel (LocalField s χ)] _
  let forget : LocalField s χ → WindowArrays := Subtype.val
  have hbor : borel (LocalField s χ) = (borel WindowArrays).comap forget :=
    borel_comap
  rw [hbor, ← BorelSpace.measurable_eq (α := WindowArrays)]
  refine measurable_comap_iff.mpr ?_
  apply Measurable.of_eval
  intro j
  apply measurable_modeArray_of_coordinates
  intro i
  change Measurable fun h => (realizedHeight μ hs ψ hχ k h).coord j i
  simpa only [realizedHeight_coord μ hs hψ hψc hχ k] using
    packet10_heightPairing_measurable (μ : Measure Height) k (pinnedMode s ψ χ j i)

end

public section

/-- The pinned weighted modes of every rescaled height sample have a measurable realization. -/
theorem exists_localFieldRealization (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) {s : ℝ} (hs : 0 < s)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ) :
    ∃ X : ℕ+ → (ℤ × ℤ → ℤ) → LocalField s χ,
      (∀ k h j i, (X k h).coord j i =
        testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode s ψ χ j i) h) ∧
      ∀ k, Measurable (X k) :=
  ⟨realizedHeight μ hs.le ψ hχ, realizedHeight_coord μ hs.le hψ hψc hχ,
    measurable_realizedHeight μ hs.le hψ hψc hχ⟩

end

end TiltedIsing.V2
