-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFullReduction
import all TiltedIsing.Impl.V2.AffineSchwartz
import all TiltedIsing.Impl.V2.AffinePairing
import all TiltedIsing.Impl.V2.PhysicalLocalLimitTightness
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import all TiltedIsing.Impl.V2.LocalFieldFourier
import TiltedIsing.Impl.V2.PinnedModeScaling
import TiltedIsing.Impl.V2.LocalFieldCoordinates
import TiltedIsing.Impl.V2.LocalFieldTightBall
import TiltedIsing.Impl.RG.HeightCovarianceGlue
import Mathlib.Tactic

public section

namespace TiltedIsing.V2

open MeasureTheory Set Filter
open scoped ContDiff ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "EProd" => coordinateChangeEuclideanProductMeasurableEquiv

private noncomputable def affineHeight (ν : StationaryErgodicLozengeLaw)
    (k : ℕ+) (M : PlaneHoneycombMatching) (u : Plane) : ℝ :=
  quantitativeCoordinateChangeG ν M ((k : ℝ) • EProd u)

private theorem affineHeight_continuous (ν : StationaryErgodicLozengeLaw)
    (k : ℕ+) (M : PlaneHoneycombMatching) : Continuous (affineHeight ν k M) := by
  unfold affineHeight
  simp_rw [hmsosPhysicalProductCoordinateEquiv_apply]
  exact (centered_surface_continuous ν M).comp (by fun_prop)

private theorem affineHeight_cellHeight_bound
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (M : PlaneHoneycombMatching) (u : Plane) :
    ‖affineHeight ν k M u - cellHeight (hmsosDiagonalHeightLaw ν) k (matchingHeight M) u‖ ≤ 32 := by
  let t : DiagonalPoint := (k : ℝ) • EProd u
  let x : HexCoord := (⌊t.1⌋, ⌊t.2⌋)
  let y : DiagonalPoint := (t.1 - x.1, t.2 - x.2)
  have hy : y ∈ hmsosDiagonalOriginCell :=
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  have ht : y + diagonalPointOfHexCoord x = t := by
    apply Prod.ext <;> simp [y, diagonalPointOfHexCoord]
  have hc := centered_affineCellHeightV2_1 ν k M u
  change quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord x) =
    cellHeight (hmsosDiagonalHeightLaw ν) k (matchingHeight M) u at hc
  rw [← hc, Real.norm_eq_abs]
  simpa only [ht, affineHeight, t] using quantitativeCoordinateChangeG_cell_increment_bound ν M x y hy

private theorem integral_pinnedMode_eq_window
    {f ψ : Plane → ℝ} (hf : Measurable f) (hfb : BoundedOnCompacts f)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (s : ℝ) (j : ℕ) (i : Mode) :
    (∫ u, f u * pinnedMode s ψ χ j i u) = modeWeight s i.1 *
      ∫ u, windowMode χ j i u * (f u - ∫ z, f z * ψ z) := by
  let w := windowMode χ j i
  let c := ∫ z, f z * ψ z
  let I := ∫ z, w z
  let a := modeWeight s i.1
  have hw := continuous_windowMode hχ j i
  have hwc := hasCompactSupport_windowMode hχ j i
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hwf := TiltedIsing.V2.integrable_mul_of_compact hf hfb hw hwc
  have hpf := TiltedIsing.V2.integrable_mul_of_compact hf hfb hψ hψc
  have eq₁ (u : Plane) : f u * pinnedMode s ψ χ j i u =
      a * (w u * f u - I * (ψ u * f u)) := by
    unfold pinnedMode
    change f u * (a * (w u - I * ψ u)) = _
    ring
  have eq₂ (u : Plane) : w u * (f u - c) = w u * f u - c * w u := by ring
  simp_rw [eq₁]
  change (∫ u, a * (w u * f u - I * (ψ u * f u))) = a * ∫ u, w u * (f u - c)
  simp_rw [eq₂]
  rw [integral_const_mul, integral_sub hwf (hpf.const_mul I), integral_const_mul,
    integral_sub hwf (hwi.const_mul c), integral_const_mul, mul_comm c]
  simp only [c, I, mul_comm (ψ _) (f _)]

private theorem exists_affineLocalField
    (ν : StationaryErgodicLozengeLaw) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ u, ψ u = 1)
    {s : ℝ} (hs : 0 ≤ s) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) :
    ∃ Y : ℕ+ → PlaneHoneycombMatching → LocalField s χ,
      (∀ k, Measurable (Y k)) ∧
      ∀ k M j i, (Y k M).coord j i = affinePairingV2_1 ν k (pinnedMode s ψ χ j i) M := by
  let g (k : ℕ+) (M : PlaneHoneycombMatching) := fun u =>
    affineHeight ν k M u - ∫ z, affineHeight ν k M z * ψ z
  have hg k M : Continuous (g k M) := (affineHeight_continuous ν k M).sub continuous_const
  let A k M := windowArraysOfFunction hχ hs (hg k M).measurable
    (continuous_boundedOnCompacts (hg k M))
  let Y k M : LocalField s χ :=
    ⟨A k M, windowArraysOfFunction_mem_closure hχ hs (hg k M).measurable
      (continuous_boundedOnCompacts (hg k M))⟩
  have hY k M j i : (Y k M).coord j i = affinePairingV2_1 ν k (pinnedMode s ψ χ j i) M := by
    change A k M j i = _
    dsimp only [A]
    rw [windowArraysOfFunction_apply, affinePairingV2_1_eq_integral]
    exact (integral_pinnedMode_eq_window (affineHeight_continuous ν k M).measurable
      (continuous_boundedOnCompacts (affineHeight_continuous ν k M)) hψ.continuous hψc hχ s j i).symm
  refine ⟨Y, fun k => ?_, hY⟩
  apply LocalField.measurableEmbedding_coords.measurable_comp_iff.mp
  apply measurable_pi_iff.mpr
  rintro ⟨j, i⟩
  simp only [Function.comp_apply, hY]
  exact affinePairingV2_1_measurable ν k (pinnedMode_test hψ hψc hψ1 hχ s j i).1.continuous

/-- The affine fields are tight for the same pins and local Sobolev orders
as the cell fields, as in Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem affineTightnessPackageV2_1 : AffineTightnessPackageV2_1 := by
  intro ν
  let P := (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))
  change LocalTightnessV2_1 P (testPairing P) → _
  intro hCell ψ hψ hψc hψ1 hψ₀ χ hχ s hs
  obtain ⟨X, hXm, hX, hXt⟩ := hCell ψ hψ hψc hψ1 hψ₀ χ hχ s hs
  obtain ⟨Y, hYm, hY⟩ := exists_affineLocalField ν hψ hψc hψ1 hs.le hχ
  refine ⟨Y, fun k => (hYm k).aemeasurable, fun k j i => ae_of_all _ fun M => hY k M j i, ?_⟩
  classical
  let d (k : ℕ+) (M : PlaneHoneycombMatching) : Plane → ℝ :=
    affineHeight ν k M - cellHeight (hmsosDiagonalHeightLaw ν) k (matchingHeight M)
  have hd (k : ℕ+) (M : PlaneHoneycombMatching) : Measurable (d k M) :=
    (affineHeight_continuous ν k M).measurable.sub (measurable_cellHeight _ _ _)
  have hb (k : ℕ+) (M : PlaneHoneycombMatching) (u : Plane) : ‖d k M u‖ ≤ 32 :=
    affineHeight_cellHeight_bound ν k M u
  have hmap : P = ν.measure.map matchingHeight := hmsosDiagonalHeightLaw_toMeasure ν
  have hm : AEMeasurable (fun M : PlaneHoneycombMatching => matchingHeight M) ν.measure :=
    measurable_matchingHeightField.aemeasurable
  have hXae (k : ℕ+) :
      ∀ᵐ M ∂ν.measure, ∀ j i,
        (X k (matchingHeight M)).coord j i =
          testPairing P k (pinnedMode s ψ χ j i) (matchingHeight M) := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro i
    have h := hX k j i
    rw [hmap] at h
    exact ae_of_ae_map hm h
  have hD (k : ℕ+) (M : PlaneHoneycombMatching) (j : ℕ) (i : Mode) :
      affinePairingV2_1 ν k (pinnedMode s ψ χ j i) M -
          testPairing P k (pinnedMode s ψ χ j i) (matchingHeight M) =
        ∫ u, d k M u * pinnedMode s ψ χ j i u := by
    let f := pinnedMode s ψ χ j i
    obtain ⟨hf, hfc, _⟩ := pinnedMode_test hψ hψc hψ1 hχ s j i
    have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
    rw [affinePairingV2_1_eq_integral, ← integral_cellHeight_test _ _ _ _ hfi hfc]
    simp_rw [d, Pi.sub_apply, sub_mul]
    have hai := TiltedIsing.V2.integrable_mul_of_compact
      (affineHeight_continuous ν k M).measurable
      (continuous_boundedOnCompacts (affineHeight_continuous ν k M)) hf.continuous hfc
    exact (integral_sub (by simpa only [mul_comm, affineHeight] using hai)
      (integrable_cellHeight_test _ _ _ _ hfi hfc)).symm
  choose R hR using fun j =>
    pinned_windowEnergy_of_uniform_bound hψ.continuous hψc hψ1 hψ₀ hχ j (t := 0) le_rfl 32
      (by norm_num)
  let B (j : ℕ) : Set (lp (fun _ : Mode => ℝ) 2) :=
    {z | ∑' i, ENNReal.ofReal ((z i / modeWeight s i.1) ^ 2) ≤ ENNReal.ofReal (R j)}
  have hB (j : ℕ) : IsCompact (B j) := isCompact_weightedBall hs (R j)
  let D := Set.univ.pi B
  have hDc : IsCompact D := isCompact_univ_pi hB
  have hDiff (k : ℕ+) : ∀ᵐ M ∂ν.measure, (Y k M).val - (X k (matchingHeight M)).val ∈ D := by
    filter_upwards [hXae k] with M hM
    intro j _
    have hcoord (i : Mode) :
        (((Y k M).val - (X k (matchingHeight M)).val) j) i / modeWeight s i.1 =
          ∫ u, d k M u * pinnedMode 0 ψ χ j i u := by
      simp only [Pi.sub_apply, lp.coeFn_sub]
      change ((Y k M).coord j i - (X k (matchingHeight M)).coord j i) / modeWeight s i.1 = _
      rw [hY, hM, hD, ← integral_div]
      simp_rw [mul_div_assoc, pinnedMode_div_modeWeight, sub_self]
    change (∑' i, ENNReal.ofReal (((((Y k M).val - (X k (matchingHeight M)).val) j) i /
      modeWeight s i.1) ^ 2)) ≤ ENNReal.ofReal (R j)
    simp_rw [hcoord]
    exact hR j (d k M) (hd k M) (hb k M)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hXt ⊢
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := hXt ε hε
  let S : Set WindowArrays := (fun p : LocalField s χ × WindowArrays => p.1.val + p.2) '' (K ×ˢ D)
  have hS : IsCompact S := (hK.prod hDc).image (by fun_prop)
  let L : Set (LocalField s χ) := Subtype.val ⁻¹' S
  have hL : IsCompact L :=
    IsClosed.isClosedEmbedding_subtypeVal isClosed_closure |>.isCompact_preimage hS
  refine ⟨L, hL, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hcarry : ν.measure ((fun M => X k (matchingHeight M)) ⁻¹' Kᶜ) ≤ ε := by
    have hbound := hKε _ (Set.mem_range_self k)
    have hpre := (hXm k).nullMeasurableSet_preimage hK.isClosed.measurableSet.compl
    rw [hmap] at hpre
    rw [Measure.map_apply_of_aemeasurable (hXm k) hK.isClosed.measurableSet.compl, hmap,
      Measure.map_apply₀ hm hpre] at hbound
    exact hbound
  rw [Measure.map_apply (hYm k) hL.isClosed.measurableSet.compl]
  refine (measure_mono_ae ?_).trans hcarry
  filter_upwards [hDiff k] with M hM hYout
  intro hXin
  apply hYout
  change (Y k M).val ∈ S
  exact ⟨⟨X k (matchingHeight M), (Y k M).val - (X k (matchingHeight M)).val⟩,
    ⟨hXin, hM⟩, by simp⟩

end TiltedIsing.V2

end
