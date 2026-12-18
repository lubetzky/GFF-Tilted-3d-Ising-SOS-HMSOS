-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthSelectionTransfer
import Mathlib.Tactic

/-! # Fixed-width selected-density convergence -/
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The selected fixed-width planar density is integrable and is the L¹ limit of
its lifted torus counterparts. -/
theorem referencePlanar_widthSelection_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Integrable (referencePlanar_widthSelectedDensity w χ s j h n)
        (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) ∧
      Tendsto (fun k => ∫⁻ x, ‖referencePlanar_widthSelectedDensity w χ s j h n x -
          referencePlanar_widthLiftedDensity w (referencePlanar_side k) (referencePlanar_side_pos k)
            M h n χ s j x‖ₑ
          ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) atTop (𝓝 0) := by
  classical
  set ν := referencePlanar_barePinnedMeasure (r := r) (q := q) (referenceUV_bareOutputSite s j)
  let F : ℕ → ReferenceUVBarePositions r q → ℂ := fun k =>
    if w ≤ referencePlanar_side k then
      referencePlanar_widthLiftedDensity w (referencePlanar_side k) (referencePlanar_side_pos k)
        M h n χ s j else 0
  let g := referencePlanar_widthSelectedDensity w χ s j h n
  have he : ∀ᶠ k in atTop, w ≤ referencePlanar_side k :=
    referencePlanar_side_tendsto.eventually_ge_atTop w
  have hF : ∀ᶠ k in atTop, F k = referencePlanar_widthLiftedDensity w
      (referencePlanar_side k) (referencePlanar_side_pos k) M h n χ s j := by
    filter_upwards [he] with k hk
    simp [F, hk]
  have hFm (k : ℕ) : Measurable (F k) := by
    dsimp only [F]
    split_ifs with hk
    · exact referencePlanar_widthLiftedDensity_measurable w _ hw _ hk M h n χ s j
    · exact measurable_const
  have hlim (x : ReferenceUVBarePositions r q) : Tendsto (fun k => F k x) atTop (𝓝 (g x)) :=
    (referencePlanar_widthLiftedDensity_tendsto w hw M h n hM χ s j x).congr'
      (hF.mono fun k hk => congrFun hk x |>.symm)
  have hgm : Measurable g := measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hlim)
  have hT := referencePlanar_widthTorusSelectionTails w hw M h n hM χ s j
  have hlocal : ∀ R : ℕ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ k in atTop,
      ∀ x ∈ referencePlanar_boxConfigs R, ‖F k x‖ₑ ≤ K := by
    intro R
    obtain ⟨K, hK, hk⟩ := hT.1 R
    refine ⟨K, hK, ?_⟩
    filter_upwards [hk, hF] with k hk heq
    simpa only [heq] using hk
  have htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℕ, ∀ᶠ k in atTop,
      ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ‖F k x‖ₑ ∂ν ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hT.2 ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, hF] with k hk heq
    simpa only [heq] using hk
  have hL1 := referencePlanar_tendsto_lintegral_sub_of_tails ν F g
    (fun k => (hFm k).aestronglyMeasurable) hgm.aestronglyMeasurable
    referencePlanar_boxConfigs referencePlanar_boxConfigs_measurableSet
    (referencePlanar_barePinnedMeasure_boxConfigs_ne_top _) (ae_of_all _ hlim) hlocal htail
  have hL1' : Tendsto (fun k => ∫⁻ x, ‖g x - F k x‖ₑ ∂ν) atTop (𝓝 0) :=
    hL1.congr fun k => lintegral_congr fun x => enorm_sub_rev _ _
  have hgoal : Tendsto (fun k => ∫⁻ x, ‖g x -
      referencePlanar_widthLiftedDensity w (referencePlanar_side k) (referencePlanar_side_pos k)
        M h n χ s j x‖ₑ ∂ν) atTop (𝓝 0) := by
    apply hL1'.congr'
    filter_upwards [hF] with k hk
    rw [hk]
  refine ⟨⟨hgm.aestronglyMeasurable, ?_⟩, hgoal⟩
  obtain ⟨k, hk, hwk⟩ := ((hL1'.eventually (gt_mem_nhds zero_lt_one)).and he).exists
  have hFi : Integrable (F k) ν := by
    simp only [F, if_pos hwk]
    exact referencePlanar_widthLiftedDensity_integrable w _ hw _ hwk M h n χ s j
  have hle : ∫⁻ x, ‖g x‖ₑ ∂ν ≤ ∫⁻ x, ‖g x - F k x‖ₑ ∂ν + ∫⁻ x, ‖F k x‖ₑ ∂ν := by
    calc ∫⁻ x, ‖g x‖ₑ ∂ν ≤ ∫⁻ x, (‖g x - F k x‖ₑ + ‖F k x‖ₑ) ∂ν :=
          lintegral_mono fun x => by
            calc ‖g x‖ₑ = ‖(g x - F k x) + F k x‖ₑ := by rw [sub_add_cancel]
              _ ≤ ‖g x - F k x‖ₑ + ‖F k x‖ₑ := enorm_add_le _ _
      _ = _ := lintegral_add_left (hgm.sub (hFm k)).enorm _
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hk.trans ENNReal.one_lt_top, hFi.2⟩)

end TiltedIsing.Impl.RG
