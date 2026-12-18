-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeFubini

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TiltedIsing.Impl.Transfer.PhysicalReconstructionPalmGeometry

/-!
# Global signed-volume change of variables

This module assembles the Jacobian-one chart with the signed-region identity in
§6.1 [`sec:quantitative-coordinate-change`]. The physical integral is represented before vertical
Fubini as the signed indicator integral over the occupied region minus its limiting half-space.
The diagonal integral is the corresponding signed indicator integral over the chart region
between `r=g(t)` and `r=0`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped ContDiff

/-- The three orientation events at the origin partition the matching carrier, so their
probabilities sum to one. -/
theorem lozengeOrientationDensity_sum (L : StationaryErgodicLozengeLaw) :
    lozengeOrientationDensity L 0 + lozengeOrientationDensity L 1 +
      lozengeOrientationDensity L 2 = 1 := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  let E0 : Set PlaneHoneycombMatching := {M | M.val (blackVertex 0) = 0}
  let E1 : Set PlaneHoneycombMatching := {M | M.val (blackVertex 0) = 1}
  let E2 : Set PlaneHoneycombMatching := {M | M.val (blackVertex 0) = 2}
  have hval : ∀ M : PlaneHoneycombMatching,
      M.val (blackVertex 0) = 0 ∨ M.val (blackVertex 0) = 1 ∨
        M.val (blackVertex 0) = 2 := by
    intro M
    generalize hv : M.val (blackVertex 0) = i
    fin_cases i <;> simp_all
  have hwhole : (E0 ∪ E1) ∪ E2 = Set.univ := by
    ext M
    change ((M.val (blackVertex 0) = 0 ∨ M.val (blackVertex 0) = 1) ∨
      M.val (blackVertex 0) = 2) ↔ True
    constructor
    · intro
      trivial
    · intro
      rcases hval M with h0 | h1 | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  have hdisj01 : Disjoint E0 E1 := by
    rw [Set.disjoint_left]
    intro M hM0 hM1
    dsimp [E0, E1] at hM0 hM1
    omega
  have hdisj012 : Disjoint (E0 ∪ E1) E2 := by
    rw [Set.disjoint_left]
    intro M hM01 hM2
    simp only [Set.mem_union] at hM01
    rcases hM01 with hM0 | hM1
    · dsimp [E0, E2] at hM0 hM2
      omega
    · dsimp [E1, E2] at hM1 hM2
      omega
  have hmeas (i : Fin 3) :
      MeasurableSet {M : PlaneHoneycombMatching | M.val (blackVertex 0) = i} := by
    exact (measurableSet_singleton i).preimage
      ((measurable_pi_apply (blackVertex 0)).comp measurable_subtype_coe)
  have hmeas1 : MeasurableSet E1 := by simpa [E1] using hmeas 1
  have hmeas2 : MeasurableSet E2 := by simpa [E2] using hmeas 2
  have h01 : L.measure.real (E0 ∪ E1) =
      lozengeOrientationDensity L 0 + lozengeOrientationDensity L 1 := by
    rw [measureReal_union hdisj01 hmeas1]
    rfl
  have h012 : L.measure.real ((E0 ∪ E1) ∪ E2) =
      lozengeOrientationDensity L 0 + lozengeOrientationDensity L 1 +
        lozengeOrientationDensity L 2 := by
    rw [measureReal_union hdisj012 hmeas2, h01]
    rfl
  have hprob : L.measure.real Set.univ = 1 := by
    simp
  rw [← hwhole, h012] at hprob
  exact hprob

/-- The inverse of the physical/diagonal product chart in §6.1 [`sec:quantitative-coordinate-change`]. -/
def coordinateChangePhysicalProdChartInv (α : DiagonalPoint)
    (p : DiagonalPoint × ℝ) : DiagonalPoint × ℝ :=
  let t := (p.1.1 - p.2, p.1.2 - p.2)
  (t, p.2 + α.1 * t.1 + α.2 * t.2)

/-- The physical chart is a homeomorphism: `t=u-ez`, `r=z+α·t` is its inverse. -/
def coordinateChangePhysicalProdChartHomeomorph (α : DiagonalPoint) :
    (DiagonalPoint × ℝ) ≃ₜ (DiagonalPoint × ℝ) where
  toFun := coordinateChangePhysicalProdChart α
  invFun := coordinateChangePhysicalProdChartInv α
  left_inv := by
    rintro ⟨⟨t₁, t₂⟩, r⟩
    dsimp [coordinateChangePhysicalProdChartInv, coordinateChangePhysicalProdChart]
    apply Prod.ext
    · apply Prod.ext <;> ring
    · ring
  right_inv := by
    rintro ⟨⟨u₁, u₂⟩, z⟩
    dsimp [coordinateChangePhysicalProdChartInv, coordinateChangePhysicalProdChart]
    apply Prod.ext
    · apply Prod.ext <;> ring
    · ring
  continuous_toFun := by
    change Continuous (fun p : DiagonalPoint × ℝ => coordinateChangePhysicalProdChart α p)
    fun_prop [coordinateChangePhysicalProdChart]
  continuous_invFun := by
    change Continuous (fun p : DiagonalPoint × ℝ => coordinateChangePhysicalProdChartInv α p)
    fun_prop [coordinateChangePhysicalProdChartInv]

/-- The actual physical signed-volume density, before applying vertical Fubini. The two
indicators are the occupied stepped region and the limiting half-space, as in §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangePhysicalSignedVolumeDensity
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) (p : DiagonalPoint × ℝ) : ℝ :=
  ((if p.2 < (physicalPalmReferenceHeight M
        (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ) then (1 : ℝ) else 0) -
    (if p.2 + (α.1 / (1 - α.1 - α.2)) * p.1.1 +
        (α.2 / (1 - α.1 - α.2)) * p.1.2 < 0 then 1 else 0)) *
    F (coordinateChangeRescale k p.1)

/-- The chart's signed-region density: the ray below `g(t)` minus the reference ray below zero,
weighted by the test at `At+er` (§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeDiagonalSignedVolumeDensity
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) (p : DiagonalPoint × ℝ) : ℝ :=
  let g := diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2
  ((if p.2 < g then (1 : ℝ) else 0) - (if p.2 < 0 then 1 else 0)) *
    F (coordinateChangeRescale k (coordinateChangePhysicalBase α p.1 p.2))

/-- The chart's reference density, whose vertical signed integral is `X_k(F ∘ A)` in §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangeDiagonalReferenceDensity
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) (p : DiagonalPoint × ℝ) : ℝ :=
  let g := diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2
  ((if p.2 < g then (1 : ℝ) else 0) - (if p.2 < 0 then 1 else 0)) *
    F (coordinateChangeRescale k (coordinateChangeLinearBase α p.1))

/-- The chart's displacement density from §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangeDiagonalDisplacementDensity
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) (p : DiagonalPoint × ℝ) : ℝ :=
  let g := diagonalLiftHeight M p.1 + α.1 * p.1.1 + α.2 * p.1.2
  ((if p.2 < g then (1 : ℝ) else 0) - (if p.2 < 0 then 1 else 0)) *
    (F (coordinateChangeRescale k (coordinateChangePhysicalBase α p.1 p.2)) -
      F (coordinateChangeRescale k (coordinateChangeLinearBase α p.1)))

/-- The physical signed volume `I_k(F)` before integrating its vertical slices; this is the
signed volume between the occupied set and the limiting half-space in §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangePhysicalSignedVolume
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ p, coordinateChangePhysicalSignedVolumeDensity M α F k p

/-- The source's base-plane form of `I_k(F)`, obtained by integrating the vertical signed
indicator difference at each fixed physical base point (§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangePhysicalBaseIntegral
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ u : DiagonalPoint,
    ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
      (α.1 / (1 - α.1 - α.2)) * u.1 +
      (α.2 / (1 - α.1 - α.2)) * u.2) *
      F (coordinateChangeRescale k u)

/-- The source's oriented chart integral on `0..g(t)` (§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeOrientedRegionIntegral
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ t : DiagonalPoint,
    ∫ r in (0 : ℝ)..(diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
      F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r))

/-- The diagonal integral `X_k(F∘A)` from §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangeReferenceIntegral
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ t : DiagonalPoint,
    (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2) *
      F (coordinateChangeRescale k (coordinateChangeLinearBase α t))

/-- The signed integral over the oriented chart region, represented by the difference of its two
lower-ray indicators (§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def coordinateChangeDiagonalSignedVolume
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ p, coordinateChangeDiagonalSignedVolumeDensity M α F k p

/-- The integral of the chart's test-function displacement density in §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangeDiagonalDisplacementIntegral
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) : ℝ :=
  k⁻¹ ^ 2 * ∫ p, coordinateChangeDiagonalDisplacementDensity M α F k p

/-- The physical vertical slice integrates to the source's height-above-plane integrand
`(φᵖᶜ(u)+θ·u)F(u/k)` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangePhysicalSignedVolumeDensity_baseSlice
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) (u : DiagonalPoint) :
    ∫ z, coordinateChangePhysicalSignedVolumeDensity M α F k (u, z) =
      ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
        (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2) *
        F (coordinateChangeRescale k u) := by
  classical
  let a : ℝ := -((α.1 / (1 - α.1 - α.2)) * u.1 +
    (α.2 / (1 - α.1 - α.2)) * u.2)
  let b : ℝ := (physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ)
  let c : ℝ := F (coordinateChangeRescale k u)
  have hthreshold (z : ℝ) :
      z + (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2 < 0 ↔ z < a := by
    dsimp [a]
    constructor <;> intro hz <;> linarith
  have hcutIf (z : ℝ) :
      (if z + (α.1 / (1 - α.1 - α.2)) * u.1 +
          (α.2 / (1 - α.1 - α.2)) * u.2 < 0 then (1 : ℝ) else 0) =
        (if z < a then 1 else 0) := by
    by_cases ho : z + (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2 < 0
    · have ha := (hthreshold z).1 ho
      simp [ho, ha]
    · have ha : ¬ z < a := by
        intro ha
        exact ho ((hthreshold z).2 ha)
      simp [ho, ha]
  have hfun :
      (fun z : ℝ => coordinateChangePhysicalSignedVolumeDensity M α F k (u, z)) =
        fun z => (Set.Iio b).indicator (fun _ : ℝ => c) z -
          (Set.Iio a).indicator (fun _ : ℝ => c) z := by
    funext z
    simp only [coordinateChangePhysicalSignedVolumeDensity]
    rw [hcutIf z]
    simp [Set.indicator, Set.mem_Iio, a, b, c]
    split_ifs <;> ring
  rw [hfun, integral_iio_const_indicator_sub]
  dsimp [a, b, c]
  ring

/-- The vertical integral of the reference chart density is `g(t)F(At/k)`, the source's
`X_k(F∘A)` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeDiagonalReferenceDensity_lineSlice
    (M : PlaneHoneycombMatching) (α : DiagonalPoint)
    (F : DiagonalPoint → ℝ) (k : ℝ) (t : DiagonalPoint) :
    ∫ r, coordinateChangeDiagonalReferenceDensity M α F k (t, r) =
      (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2) *
        F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) := by
  let g := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  let c := F (coordinateChangeRescale k (coordinateChangeLinearBase α t))
  have hfun :
      (fun r : ℝ => coordinateChangeDiagonalReferenceDensity M α F k (t, r)) =
        fun r => (Set.Iio g).indicator (fun _ : ℝ => c) r -
          (Set.Iio (0 : ℝ)).indicator (fun _ : ℝ => c) r := by
    funext r
    simp only [coordinateChangeDiagonalReferenceDensity, Set.indicator,
      Set.mem_Iio, g, c]
    split_ifs <;> ring
  rw [hfun, integral_iio_const_indicator_sub]
  dsimp [g, c]
  ring

/-- On a bounded physical-base box, the piecewise-constant Palm height is bounded because the
box meets only finitely many unit cells. -/
theorem physicalPalmReferenceHeight_abs_bounded_on_box
    (M : PlaneHoneycombMatching) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : DiagonalPoint,
      |u.1| ≤ Q → |u.2| ≤ Q →
        |(physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ)| ≤ B := by
  classical
  let lo : ℤ := ⌊-Q⌋
  let hi : ℤ := ⌈Q⌉
  let cells : Finset ℤ := Finset.Icc lo hi
  let S : Finset (ℤ × ℤ) := cells ×ˢ cells
  have hfiniteBound : ∃ B : ℝ, 0 ≤ B ∧
      ∀ q ∈ S, |(physicalPalmReferenceHeight M q : ℝ)| ≤ B := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, by simp⟩
    | @insert q s hq ih =>
      obtain ⟨B, hB, hbound⟩ := ih
      refine ⟨max B |(physicalPalmReferenceHeight M q : ℝ)|,
        le_trans hB (le_max_left _ _), ?_⟩
      intro q' hq'
      simp only [Finset.mem_insert] at hq'
      rcases hq' with rfl | hq'
      · exact le_max_right _ _
      · exact (hbound q' hq').trans (le_max_left _ _)
  obtain ⟨B, hB, hheight⟩ := hfiniteBound
  refine ⟨B, hB, ?_⟩
  intro u hu₁ hu₂
  have hu₁lo : -Q ≤ u.1 := (abs_le.mp hu₁).1
  have hu₁hi : u.1 ≤ Q := (abs_le.mp hu₁).2
  have hu₂lo : -Q ≤ u.2 := (abs_le.mp hu₂).1
  have hu₂hi : u.2 ≤ Q := (abs_le.mp hu₂).2
  have hlo₁ : lo ≤ ⌊u.1⌋ := by
    dsimp [lo]
    exact Int.floor_mono hu₁lo
  have hhi₁ : ⌊u.1⌋ ≤ hi := by
    dsimp [hi]
    exact (Int.floor_mono hu₁hi).trans (Int.floor_le_ceil Q)
  have hlo₂ : lo ≤ ⌊u.2⌋ := by
    dsimp [lo]
    exact Int.floor_mono hu₂lo
  have hhi₂ : ⌊u.2⌋ ≤ hi := by
    dsimp [hi]
    exact (Int.floor_mono hu₂hi).trans (Int.floor_le_ceil Q)
  have hmem : (⌊u.1⌋, ⌊u.2⌋) ∈ S := by
    change (⌊u.1⌋, ⌊u.2⌋) ∈ cells ×ˢ cells
    rw [Finset.mem_product]
    simp only [cells, Finset.mem_Icc]
    exact ⟨⟨hlo₁, hhi₁⟩, ⟨hlo₂, hhi₂⟩⟩
  exact hheight _ hmem

/-- The physical signed-volume density has bounded support: compact test support restricts the
base to a bounded set, and only finitely many physical height cells meet it. -/
theorem coordinateChangePhysicalSignedVolumeDensity_support_bound
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (F : DiagonalPoint → ℝ)
    (k : ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    ∃ R : ℝ, ∀ p : DiagonalPoint × ℝ,
      coordinateChangePhysicalSignedVolumeDensity M α F k p ≠ 0 → ‖p‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hcompact.isBounded.subset_closedBall (0 : DiagonalPoint)
  let Rf : ℝ := max 0 R₀
  have hRf : 0 ≤ Rf := le_max_left _ _
  obtain ⟨B, hB, hheight⟩ :=
    physicalPalmReferenceHeight_abs_bounded_on_box M (k * Rf)
      (mul_nonneg hk.le hRf)
  let θ₁ : ℝ := α.1 / (1 - α.1 - α.2)
  let θ₂ : ℝ := α.2 / (1 - α.1 - α.2)
  let D : ℝ := B + (|θ₁| + |θ₂|) * (k * Rf)
  let R : ℝ := max (k * Rf) D
  refine ⟨R, ?_⟩
  intro p hp
  have htest : F (coordinateChangeRescale k p.1) ≠ 0 := by
    intro hz
    apply hp
    simp [coordinateChangePhysicalSignedVolumeDensity, hz]
  have hts : coordinateChangeRescale k p.1 ∈ tsupport F := by
    exact subset_tsupport F (by simpa [Function.mem_support] using htest)
  have hball := hR₀ hts
  have hnormF : ‖coordinateChangeRescale k p.1‖ ≤ Rf := by
    have hnorm : ‖coordinateChangeRescale k p.1‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    exact hnorm.trans (le_max_right _ _)
  have hdiv₁ : |p.1.1| / k ≤ Rf := by
    have hproj := (norm_fst_le (coordinateChangeRescale k p.1)).trans hnormF
    simpa [Real.norm_eq_abs, coordinateChangeRescale, abs_of_pos hk] using hproj
  have hdiv₂ : |p.1.2| / k ≤ Rf := by
    have hproj := (norm_snd_le (coordinateChangeRescale k p.1)).trans hnormF
    simpa [Real.norm_eq_abs, coordinateChangeRescale, abs_of_pos hk] using hproj
  have hu₁ : |p.1.1| ≤ k * Rf := by
    have h := (div_le_iff₀ hk).mp hdiv₁
    nlinarith [h]
  have hu₂ : |p.1.2| ≤ k * Rf := by
    have h := (div_le_iff₀ hk).mp hdiv₂
    nlinarith [h]
  have hb : |(physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)| ≤ B :=
    hheight p.1 hu₁ hu₂
  let a : ℝ := -(θ₁ * p.1.1 + θ₂ * p.1.2)
  have ha : |a| ≤ (|θ₁| + |θ₂|) * (k * Rf) := by
    dsimp [a]
    calc
      |-(θ₁ * p.1.1 + θ₂ * p.1.2)| =
          |θ₁ * p.1.1 + θ₂ * p.1.2| := abs_neg _
      _ ≤ |θ₁ * p.1.1| + |θ₂ * p.1.2| := abs_add_le _ _
      _ = |θ₁| * |p.1.1| + |θ₂| * |p.1.2| := by rw [abs_mul, abs_mul]
      _ ≤ |θ₁| * (k * Rf) + |θ₂| * (k * Rf) := by
        gcongr
      _ = (|θ₁| + |θ₂|) * (k * Rf) := by ring
  have hthreshold :
      p.2 + θ₁ * p.1.1 + θ₂ * p.1.2 < 0 ↔ p.2 < a := by
    dsimp [a]
    constructor <;> intro hz <;> linarith
  have hbetween : (a ≤ p.2 ∧ p.2 ≤
        (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)) ∨
      ((physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ) ≤ p.2 ∧ p.2 ≤ a) := by
    by_cases hheight' : p.2 <
        (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)
    · have hplane' : ¬ p.2 < a := by
        intro hpa
        have hplane : p.2 + θ₁ * p.1.1 + θ₂ * p.1.2 < 0 := hthreshold.2 hpa
        apply hp
        simp [coordinateChangePhysicalSignedVolumeDensity, hheight', hplane,
          θ₁, θ₂]
      exact Or.inl ⟨le_of_not_gt hplane', le_of_lt hheight'⟩
    · have hplane' : p.2 < a := by
        by_contra hpa
        have hplane : ¬ p.2 + θ₁ * p.1.1 + θ₂ * p.1.2 < 0 := by
          intro hz
          exact hpa (hthreshold.1 hz)
        apply hp
        simp [coordinateChangePhysicalSignedVolumeDensity, hheight', hplane,
          θ₁, θ₂]
      exact Or.inr ⟨le_of_not_gt hheight', le_of_lt hplane'⟩
  have hPnonneg : 0 ≤ (|θ₁| + |θ₂|) * (k * Rf) := by positivity
  have hDa : |a| ≤ D := by
    dsimp [D]
    exact ha.trans (le_add_of_nonneg_left hB)
  have hDb : |(physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)| ≤ D := by
    dsimp [D]
    exact hb.trans (le_add_of_nonneg_right hPnonneg)
  have hz : |p.2| ≤ D := by
    rcases hbetween with ⟨ha₀, hb₀⟩ | ⟨hb₀, ha₀⟩
    · rw [abs_le]
      constructor
      · exact ((abs_le.mp hDa).1).trans ha₀
      · calc
          p.2 ≤ (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ) := hb₀
          _ ≤ |(physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)| := le_abs_self _
          _ ≤ D := hDb
    · rw [abs_le]
      constructor
      · exact ((abs_le.mp hDb).1).trans hb₀
      · calc
          p.2 ≤ a := ha₀
          _ ≤ |a| := le_abs_self _
          _ ≤ D := hDa
  calc
    ‖p‖ = max (max |p.1.1| |p.1.2|) |p.2| := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
    _ ≤ max (k * Rf) D := max_le_max (max_le hu₁ hu₂) hz
    _ = R := rfl

/-- Compact support and the finite-cell height bound make the physical signed-volume density
integrable on the full product space. -/
theorem coordinateChangePhysicalSignedVolumeDensity_integrable
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (F : DiagonalPoint → ℝ)
    (k : ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    Integrable (coordinateChangePhysicalSignedVolumeDensity M α F k) := by
  obtain ⟨R, hR⟩ := coordinateChangePhysicalSignedVolumeDensity_support_bound
    M α F k hF hcompact hk
  let s : Set (DiagonalPoint × ℝ) := Metric.closedBall 0 (R + 1)
  have hsupport : Function.support (coordinateChangePhysicalSignedVolumeDensity M α F k) ⊆ s := by
    intro p hp
    have hne : coordinateChangePhysicalSignedVolumeDensity M α F k p ≠ 0 := by
      simpa [Function.mem_support] using hp
    have hpbound := hR p hne
    change dist p 0 ≤ R + 1
    have hRle : R ≤ R + 1 := le_add_of_nonneg_right (by norm_num)
    simpa [dist_eq_norm] using hpbound.trans hRle
  have hcompactSet : IsCompact s := by
    simpa [s] using isCompact_closedBall (0 : DiagonalPoint × ℝ) (R + 1)
  have hmeasure : volume s ≠ (⊤ : ENNReal) := hcompactSet.measure_lt_top.ne
  have hmheight : Measurable (fun p : DiagonalPoint × ℝ =>
      (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)) := by
    have hfloor : Measurable (fun p : DiagonalPoint × ℝ =>
        (⌊p.1.1⌋, ⌊p.1.2⌋)) := by fun_prop
    exact (measurable_of_countable fun q : ℤ × ℤ =>
      (physicalPalmReferenceHeight M q : ℝ)).comp hfloor
  have hm : Measurable (coordinateChangePhysicalSignedVolumeDensity M α F k) := by
    have hmtest : Measurable (fun p : DiagonalPoint × ℝ =>
        F (coordinateChangeRescale k p.1)) := by
      have hrescale : Measurable (fun p : DiagonalPoint × ℝ =>
          coordinateChangeRescale k p.1) := by
        simp only [coordinateChangeRescale]
        fun_prop
      exact hF.measurable.comp hrescale
    let plane : DiagonalPoint × ℝ → ℝ := fun p =>
      p.2 + (α.1 / (1 - α.1 - α.2)) * p.1.1 +
        (α.2 / (1 - α.1 - α.2)) * p.1.2
    have hplane : Measurable plane := by
      fun_prop
    have hoccSet : MeasurableSet {p : DiagonalPoint × ℝ |
        p.2 < physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋)} := by
      exact measurableSet_lt measurable_snd hmheight
    have hplaneSet : MeasurableSet {p : DiagonalPoint × ℝ | plane p < 0} :=
      measurableSet_lt hplane measurable_const
    have hocc : Measurable (fun p : DiagonalPoint × ℝ =>
        if p.2 < (physicalPalmReferenceHeight M (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ)
          then (1 : ℝ) else 0) :=
      Measurable.ite hoccSet measurable_const measurable_const
    have href : Measurable (fun p : DiagonalPoint × ℝ =>
        if plane p < 0 then (1 : ℝ) else 0) :=
      Measurable.ite hplaneSet measurable_const measurable_const
    unfold coordinateChangePhysicalSignedVolumeDensity
    exact (hocc.sub href).mul hmtest
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hcompact
  have hbound : ∀ p, ‖coordinateChangePhysicalSignedVolumeDensity M α F k p‖ ≤ C := by
    intro p
    simp only [coordinateChangePhysicalSignedVolumeDensity, norm_mul]
    have hcoeff : ‖(if p.2 < (physicalPalmReferenceHeight M
        (⌊p.1.1⌋, ⌊p.1.2⌋) : ℝ) then (1 : ℝ) else 0) -
        (if p.2 + (α.1 / (1 - α.1 - α.2)) * p.1.1 +
          (α.2 / (1 - α.1 - α.2)) * p.1.2 < 0 then 1 else 0)‖ ≤ 1 := by
      split_ifs <;> norm_num
    have htest := hC (coordinateChangeRescale k p.1)
    calc
      _ ≤ 1 * ‖F (coordinateChangeRescale k p.1)‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ ≤ 1 * C := mul_le_mul_of_nonneg_left htest (by norm_num)
      _ = C := one_mul _
  have hbounded : ∀ᵐ p ∂(volume.restrict s),
      ‖coordinateChangePhysicalSignedVolumeDensity M α F k p‖ ≤ C :=
    Filter.Eventually.of_forall hbound
  have hOn : IntegrableOn (coordinateChangePhysicalSignedVolumeDensity M α F k) s volume :=
    volume.integrableOn_of_bounded hmeasure hm.aestronglyMeasurable hbounded
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hOn

/-- Restricting a compactly supported test to any chart line still gives compact support: the
first physical coordinate on the line is `A₁t+r`, so its preimage of a compact set is bounded. -/
theorem coordinateChangeLineTest_hasCompactSupport
    (α t : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hcompact : HasCompactSupport F) (hk : 0 < k) :
    HasCompactSupport (fun r : ℝ => F (coordinateChangeRescale k
      (coordinateChangePhysicalBase α t r))) := by
  obtain ⟨R₀, hR₀⟩ := hcompact.isBounded.subset_closedBall (0 : DiagonalPoint)
  let Rf : ℝ := max 0 R₀
  have hRf : 0 ≤ Rf := le_max_left _ _
  let a₁ : ℝ := (coordinateChangeLinearBase α t).1
  let R : ℝ := k * Rf + |a₁|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let f : ℝ → ℝ := fun r => F (coordinateChangeRescale k
    (coordinateChangePhysicalBase α t r))
  have hsupport : Function.support f ⊆ Set.Icc (-R) R := by
    intro r hr
    have hne : f r ≠ 0 := by simpa [Function.mem_support, f] using hr
    have hts : coordinateChangeRescale k
        (coordinateChangePhysicalBase α t r) ∈ tsupport F := by
      exact subset_tsupport F (by simpa [Function.mem_support] using hne)
    have hball := hR₀ hts
    have hnorm : ‖coordinateChangeRescale k
        (coordinateChangePhysicalBase α t r)‖ ≤ Rf := by
      have hnorm' : ‖coordinateChangeRescale k
          (coordinateChangePhysicalBase α t r)‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      exact hnorm'.trans (le_max_right _ _)
    have hscaled : |a₁ + r| / k ≤ Rf := by
      have hproj := (norm_fst_le (coordinateChangeRescale k
        (coordinateChangePhysicalBase α t r))).trans hnorm
      simpa [Real.norm_eq_abs, coordinateChangeRescale,
        coordinateChangePhysicalBase, coordinateChangeLinearBase, a₁,
        abs_of_pos hk] using hproj
    have hdiv : |a₁ + r| / k ≤ Rf := hscaled
    have hbase : |a₁ + r| ≤ k * Rf := by
      have h := (div_le_iff₀ hk).mp hdiv
      nlinarith [h]
    have hrbound : |r| ≤ R := by
      dsimp [R, f] at *
      calc
        |r| = |(a₁ + r) + (-a₁)| := by congr 1 <;> ring
        _ ≤ |a₁ + r| + |-a₁| := abs_add_le _ _
        _ ≤ k * Rf + |a₁| := by
          rw [abs_neg]
          nlinarith [hbase]
    exact abs_le.mp hrbound
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-R) R))
  intro r hr
  by_contra hne
  have hs : r ∈ Function.support f := by simpa [Function.mem_support] using hne
  exact hr (hsupport hs)

/-- The chart's signed density integrates on each vertical line to the oriented `0..g(t)` test
integral (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeDiagonalSignedVolumeDensity_lineIntegral
    (M : PlaneHoneycombMatching) (α t : DiagonalPoint) (F : DiagonalPoint → ℝ)
    (k : ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    ∫ r, coordinateChangeDiagonalSignedVolumeDensity M α F k (t, r) =
      ∫ r in (0 : ℝ)..(diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
        F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
  let g := diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2
  let f : ℝ → ℝ := fun r => F (coordinateChangeRescale k
    (coordinateChangePhysicalBase α t r))
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_coordinateChangeLineTest α t F hF k
  have hcompactLine : HasCompactSupport f := by
    dsimp [f]
    exact coordinateChangeLineTest_hasCompactSupport α t F k hcompact hk
  have hfun : (fun r : ℝ => coordinateChangeDiagonalSignedVolumeDensity M α F k (t, r)) =
      fun r => (Set.Iio g).indicator f r - (Set.Iio (0 : ℝ)).indicator f r := by
    funext r
    simp [coordinateChangeDiagonalSignedVolumeDensity, Set.indicator, Set.mem_Iio,
      f, g]
    split_ifs <;> ring
  calc
    _ = ∫ r, (Set.Iio g).indicator f r - (Set.Iio (0 : ℝ)).indicator f r := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun r => congrFun hfun r)
    _ = ∫ r in (0 : ℝ)..g, f r :=
      integral_iio_indicator_sub_eq_interval f hf hcompactLine 0 g

/-- The charted physical density agrees almost everywhere with the signed region between `g(t)`
and zero. This combines the existing cell-boundary-null geometry with the chart formulas. -/
theorem coordinateChangePhysicalSignedVolumeDensity_pullback_ae
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hρ : 0 < 1 - α.1 - α.2) :
    (fun p => coordinateChangePhysicalSignedVolumeDensity M α F k
      (coordinateChangePhysicalProdChart α p)) =ᵐ[(volume : Measure DiagonalPoint).prod volume]
    fun p => coordinateChangeDiagonalSignedVolumeDensity M α F k p := by
  classical
  have hregion := coordinateChangePhysicalChart_signedRegion_pullback_ae M hgraph α hρ
  filter_upwards [hregion] with p hp
  rcases p with ⟨t, r⟩
  have hprodchart : coordinateChangePhysicalProdChart α (t, r) =
      (((coordinateChangePhysicalChart α t r).1,
        (coordinateChangePhysicalChart α t r).2.1),
        (coordinateChangePhysicalChart α t r).2.2) := by
    rfl
  have hcoeff :
      (if (coordinateChangePhysicalProdChart α (t, r)).2 <
            (physicalPalmReferenceHeight M
              (⌊(coordinateChangePhysicalProdChart α (t, r)).1.1⌋,
                ⌊(coordinateChangePhysicalProdChart α (t, r)).1.2⌋) : ℝ)
          then (1 : ℝ) else 0) -
        (if (coordinateChangePhysicalProdChart α (t, r)).2 +
            (α.1 / (1 - α.1 - α.2)) *
              (coordinateChangePhysicalProdChart α (t, r)).1.1 +
            (α.2 / (1 - α.1 - α.2)) *
              (coordinateChangePhysicalProdChart α (t, r)).1.2 < 0 then (1 : ℝ) else 0) =
        (if r < diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2 then (1 : ℝ) else 0) -
          (if r < 0 then (1 : ℝ) else 0) := by
    rw [hprodchart]
    exact hp
  have hbase : coordinateChangePhysicalBase α t r =
      (coordinateChangePhysicalProdChart α (t, r)).1 := by
    ext <;> simp [coordinateChangePhysicalProdChart, coordinateChangePhysicalBase,
      coordinateChangeLinearBase] <;> ring
  simp only [coordinateChangePhysicalSignedVolumeDensity,
    coordinateChangeDiagonalSignedVolumeDensity]
  rw [hcoeff]
  rw [hbase]

/-- The proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. The physical signed-volume integral
equals the signed integral over the oriented chart region. Its chart density decomposes exactly
into the reference density and the displacement of the test-function argument. -/
theorem coordinateChangeSignedVolume_chart
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F)
    (hk : 0 < k)
    (hρ : 0 < 1 - α.1 - α.2) :
    coordinateChangePhysicalSignedVolume M α F k =
      coordinateChangeDiagonalSignedVolume M α F k ∧
    (∀ p : DiagonalPoint × ℝ,
      coordinateChangeDiagonalSignedVolumeDensity M α F k p =
        coordinateChangeDiagonalReferenceDensity M α F k p +
          coordinateChangeDiagonalDisplacementDensity M α F k p) := by
  have hmp := coordinateChangePhysicalProdChart_measurePreserving α
  have hemb : MeasurableEmbedding (coordinateChangePhysicalProdChart α) := by
    change MeasurableEmbedding (coordinateChangePhysicalProdChartHomeomorph α)
    exact (coordinateChangePhysicalProdChartHomeomorph α).measurableEmbedding
  have hchange := hmp.integral_comp hemb
    (coordinateChangePhysicalSignedVolumeDensity M α F k)
  have hpull := coordinateChangePhysicalSignedVolumeDensity_pullback_ae
    M hgraph α F k hρ
  have hchart : (∫ p, coordinateChangePhysicalSignedVolumeDensity M α F k
        (coordinateChangePhysicalProdChart α p)) =
      ∫ p, coordinateChangeDiagonalSignedVolumeDensity M α F k p := by
    exact integral_congr_ae hpull
  constructor
  · unfold coordinateChangePhysicalSignedVolume coordinateChangeDiagonalSignedVolume
    exact (congrArg (fun z : ℝ => k⁻¹ ^ 2 * z) hchange.symm).trans
      (congrArg (fun z : ℝ => k⁻¹ ^ 2 * z) hchart)
  · intro p
    simp only [coordinateChangeDiagonalSignedVolumeDensity,
      coordinateChangeDiagonalReferenceDensity,
      coordinateChangeDiagonalDisplacementDensity]
    ring

/-- Fubini in the physical vertical coordinate turns the full signed-region integral into the
source's base-plane definition of `I_k(F)` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangePhysicalSignedVolume_eq_baseIntegral
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (F : DiagonalPoint → ℝ)
    (k : ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    coordinateChangePhysicalSignedVolume M α F k =
      coordinateChangePhysicalBaseIntegral M α F k := by
  have hphysical := coordinateChangePhysicalSignedVolumeDensity_integrable
    M α F k hF hcompact hk
  have hprod := integral_prod
    (coordinateChangePhysicalSignedVolumeDensity M α F k) hphysical
  have hslice :
      ∫ u : DiagonalPoint, ∫ z : ℝ,
        coordinateChangePhysicalSignedVolumeDensity M α F k (u, z) =
      ∫ u : DiagonalPoint,
        ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
          (α.1 / (1 - α.1 - α.2)) * u.1 +
          (α.2 / (1 - α.1 - α.2)) * u.2) *
          F (coordinateChangeRescale k u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact coordinateChangePhysicalSignedVolumeDensity_baseSlice M α F k u
  have hprod' := hprod
  rw [← Measure.volume_eq_prod DiagonalPoint ℝ] at hprod'
  unfold coordinateChangePhysicalSignedVolume coordinateChangePhysicalBaseIntegral
  rw [hprod', hslice]

/-- Product Fubini in the chart coordinates identifies the pulled-back signed-region integral
with the source's oriented double integral (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeDiagonalSignedVolume_eq_orientedRegionIntegral
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (α : DiagonalPoint) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k)
    (hρ : 0 < 1 - α.1 - α.2) :
    coordinateChangeDiagonalSignedVolume M α F k =
      coordinateChangeOrientedRegionIntegral M α F k := by
  have hphysical := coordinateChangePhysicalSignedVolumeDensity_integrable
    M α F k hF hcompact hk
  let hmp := coordinateChangePhysicalProdChart_measurePreserving α
  have hchart : Integrable (fun p : DiagonalPoint × ℝ =>
      coordinateChangePhysicalSignedVolumeDensity M α F k
        (coordinateChangePhysicalProdChart α p)) := by
    exact hmp.integrable_comp_of_integrable hphysical
  have hpull := coordinateChangePhysicalSignedVolumeDensity_pullback_ae
    M hgraph α F k hρ
  have hdiag : Integrable (coordinateChangeDiagonalSignedVolumeDensity M α F k) :=
    hchart.congr hpull
  have hprod := integral_prod
    (coordinateChangeDiagonalSignedVolumeDensity M α F k) hdiag
  have houter :
      ∫ t : DiagonalPoint, ∫ r : ℝ,
        coordinateChangeDiagonalSignedVolumeDensity M α F k (t, r) =
      ∫ t : DiagonalPoint, ∫ r in (0 : ℝ)..
        (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
          F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact coordinateChangeDiagonalSignedVolumeDensity_lineIntegral
      M α t F k hF hcompact hk
  have hprod' := hprod
  rw [← Measure.volume_eq_prod DiagonalPoint ℝ] at hprod'
  unfold coordinateChangeDiagonalSignedVolume coordinateChangeOrientedRegionIntegral
  rw [hprod', houter]

/-- The proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. For a proper Palm lift, use the
actual density coordinates of its stationary lozenge law. The physical base integral `I_k(F)`
equals its oriented chart integral. The two additional clauses identify the `X_k(F ∘ A)` slice
and the displacement in the test-function argument (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem st_cc_volume
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F)
    (hzero : ∫ x, F x = 0) (hk : 0 < k) :
    coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k =
      coordinateChangeOrientedRegionIntegral M (coordinateChangeAlpha L) F k ∧
    (∀ t : DiagonalPoint,
      ∫ r, coordinateChangeDiagonalReferenceDensity M (coordinateChangeAlpha L)
          F k (t, r) =
        (diagonalLiftHeight M t + (coordinateChangeAlpha L).1 * t.1 +
          (coordinateChangeAlpha L).2 * t.2) *
          F (coordinateChangeRescale k
            (coordinateChangeLinearBase (coordinateChangeAlpha L) t) ) ∧
      ∀ p : DiagonalPoint × ℝ,
        coordinateChangeDiagonalSignedVolumeDensity M (coordinateChangeAlpha L) F k p =
          coordinateChangeDiagonalReferenceDensity M (coordinateChangeAlpha L) F k p +
            coordinateChangeDiagonalDisplacementDensity M (coordinateChangeAlpha L) F k p) := by
  have hρsum := lozengeOrientationDensity_sum L
  have hρ : 0 < 1 - (coordinateChangeAlpha L).1 - (coordinateChangeAlpha L).2 := by
    change 0 < 1 - lozengeOrientationDensity L 0 - lozengeOrientationDensity L 1
    rw [← hρsum]
    have hpos : 0 < lozengeOrientationDensity L 2 := by
      simpa [lozengeOrientationDensity] using L.density_positive 2
    nlinarith [hpos]
  have hphysical := coordinateChangePhysicalSignedVolume_eq_baseIntegral
    M (coordinateChangeAlpha L) F k hF.continuous hcompact hk
  have hchart := coordinateChangeSignedVolume_chart M hM.1
    (coordinateChangeAlpha L) F k hF.continuous hcompact hk hρ
  have hdiagonal := coordinateChangeDiagonalSignedVolume_eq_orientedRegionIntegral
    M hM.1 (coordinateChangeAlpha L) F k hF.continuous hcompact hk hρ
  refine ⟨hphysical.symm.trans (hchart.1.trans hdiagonal), ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · exact coordinateChangeDiagonalReferenceDensity_lineSlice
      M (coordinateChangeAlpha L) F k t
  · intro p
    exact hchart.2 p

/-- Continuous-test form of the signed-volume identity. Compactly supported Lipschitz tests are
continuous, so this version lets the fixed sine modes enter the coordinate-error estimate
without a scale-dependent smoothing argument. -/
theorem st_cc_volume_of_continuous
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F)
    (hzero : ∫ x, F x = 0) (hk : 0 < k) :
    coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k =
      coordinateChangeOrientedRegionIntegral M (coordinateChangeAlpha L) F k ∧
    (∀ t : DiagonalPoint,
      ∫ r, coordinateChangeDiagonalReferenceDensity M (coordinateChangeAlpha L)
          F k (t, r) =
        (diagonalLiftHeight M t + (coordinateChangeAlpha L).1 * t.1 +
          (coordinateChangeAlpha L).2 * t.2) *
          F (coordinateChangeRescale k
            (coordinateChangeLinearBase (coordinateChangeAlpha L) t) ) ∧
      ∀ p : DiagonalPoint × ℝ,
        coordinateChangeDiagonalSignedVolumeDensity M (coordinateChangeAlpha L) F k p =
          coordinateChangeDiagonalReferenceDensity M (coordinateChangeAlpha L) F k p +
            coordinateChangeDiagonalDisplacementDensity M (coordinateChangeAlpha L) F k p) := by
  have hρsum := lozengeOrientationDensity_sum L
  have hρ : 0 < 1 - (coordinateChangeAlpha L).1 - (coordinateChangeAlpha L).2 := by
    change 0 < 1 - lozengeOrientationDensity L 0 - lozengeOrientationDensity L 1
    rw [← hρsum]
    have hpos : 0 < lozengeOrientationDensity L 2 := by
      simpa [lozengeOrientationDensity] using L.density_positive 2
    nlinarith [hpos]
  have hphysical := coordinateChangePhysicalSignedVolume_eq_baseIntegral
    M (coordinateChangeAlpha L) F k hF hcompact hk
  have hchart := coordinateChangeSignedVolume_chart M hM.1
    (coordinateChangeAlpha L) F k hF hcompact hk hρ
  have hdiagonal := coordinateChangeDiagonalSignedVolume_eq_orientedRegionIntegral
    M hM.1 (coordinateChangeAlpha L) F k hF hcompact hk hρ
  refine ⟨hphysical.symm.trans (hchart.1.trans hdiagonal), ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · exact coordinateChangeDiagonalReferenceDensity_lineSlice
      M (coordinateChangeAlpha L) F k t
  · intro p
    exact hchart.2 p

/-! ### Statement — the proof of Proposition 6.6 [`prop:physical-height-transfer`]

Lean node declaration, verbatim:

```lean
theorem st_cc_volume
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F)
    (hzero : ∫ x, F x = 0) (hk : 0 < k) :
    coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k =
      coordinateChangeOrientedRegionIntegral M (coordinateChangeAlpha L) F k ∧
    (∀ t : DiagonalPoint,
      ∫ r, coordinateChangeDiagonalReferenceDensity M (coordinateChangeAlpha L)
          F k (t, r) =
        (diagonalLiftHeight M t + (coordinateChangeAlpha L).1 * t.1 +
          (coordinateChangeAlpha L).2 * t.2) *
          F (coordinateChangeRescale k
            (coordinateChangeLinearBase (coordinateChangeAlpha L) t)) ∧
      ∀ p : DiagonalPoint × ℝ,
        coordinateChangeDiagonalSignedVolumeDensity M (coordinateChangeAlpha L) F k p =
          coordinateChangeDiagonalReferenceDensity M (coordinateChangeAlpha L) F k p +
            coordinateChangeDiagonalDisplacementDensity M (coordinateChangeAlpha L) F k p)
```

- The source's stationary law and fixed physical surface are `L` and `M`; `hM : M ∈ physicalPalmSection` supplies the source's proper graph lift and horizontal root event.
- The source test class, zero-integral clause and scale are `hF`, `hcompact`, `hzero`, and `k`.
- The source's `I_k(F)` base-plane formula is `coordinateChangePhysicalBaseIntegral`; the target equality's right side is the oriented `0..g(t)` integral `coordinateChangeOrientedRegionIntegral`.
- The first extra clause identifies each reference-height vertical slice with `g(t)F(At/k)`, hence with the source's `X_k(F∘A)` integrand.
- The second extra clause splits the chart density pointwise into this reference contribution and the test-argument displacement. The chart-region pullback and measure-preserving change of variables prove the base-to-oriented identity.
- The test hypotheses and scale are `hF`, `hcompact`, `hzero`, and `hk`; integrability is established internally from compact support and the finite-height bounds.
- Source hypotheses: the stationary law and fixed physical surface are `L` and `M`, with `hM` supplying the source's proper graph lift and horizontal root event.
- Source quantifier: every smooth compactly supported test `F` of integral zero and every scale `k` (the proof of
  Proposition 6.6 [`prop:physical-height-transfer`]) are represented by `F`, `hF`, `hcompact`, `hzero`, and `k`.
- Source conclusion clause `I_k(F)=...` is the first conjunct; the `X_k(F∘A)` slice and displacement clause is the second conjunct.
-/

end TiltedIsing.Impl.Transfer

end
