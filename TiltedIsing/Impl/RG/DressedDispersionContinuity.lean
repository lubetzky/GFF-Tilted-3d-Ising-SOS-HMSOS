-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceWitness
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fixed spatial matrix elements for a moving dressed dispersion

This module formalizes the fixed-spatial continuity step in
`lem:dressed-dispersion-family` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). The parameter carrier is the closed ball
`|y| ≤ b⋆ s₀`; at each parameter it contains the corresponding `PhysicalDispersionSetup`.
The common parameter regularity and multiplier bound are the uniform moving-chart hypotheses
used by the source's Fourier dominated-convergence argument.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped Topology
open scoped ContDiff

private theorem physicalTorusChartDifference_sameDisplacement
    (a b c d : ℝ × ℝ) (h : a - b = c - d) :
    physicalTorusChartDifference a b = physicalTorusChartDifference c d := by
  have h₁ : a.1 - b.1 = c.1 - d.1 := by simpa using congrArg Prod.fst h
  have h₂ : a.2 - b.2 = c.2 - d.2 := by simpa using congrArg Prod.snd h
  unfold physicalTorusChartDifference
  apply Prod.ext
  · rw [h₁]
  · rw [h₂]

private theorem physicalTorusChartDifference_addPeriod_local
    (k p : ℝ × ℝ) (m n : ℤ) :
    physicalTorusChartDifference
      (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) p =
      physicalTorusChartDifference k p := by
  have hden : 2 * Real.pi ≠ 0 := by positivity
  have hfirst :
      (k.1 + 2 * Real.pi * (m : ℝ) - p.1 + Real.pi) / (2 * Real.pi) =
        (k.1 - p.1 + Real.pi) / (2 * Real.pi) + (m : ℝ) := by
    field_simp
    ring
  have hsecond :
      (k.2 + 2 * Real.pi * (n : ℝ) - p.2 + Real.pi) / (2 * Real.pi) =
        (k.2 - p.2 + Real.pi) / (2 * Real.pi) + (n : ℝ) := by
    field_simp
    ring
  apply Prod.ext
  · simp only [physicalTorusChartDifference, Prod.fst_add]
    rw [hfirst, Int.floor_add_intCast]
    simp only [Int.cast_add]
    ring
  · simp only [physicalTorusChartDifference, Prod.snd_add]
    rw [hsecond, Int.floor_add_intCast]
    simp only [Int.cast_add]
    ring

private theorem physicalTorusChartDifference_neg_of_interior
    (k p : ℝ × ℝ)
    (h₁ : -Real.pi < (physicalTorusChartDifference k p).1)
    (h₁' : (physicalTorusChartDifference k p).1 < Real.pi)
    (h₂ : -Real.pi < (physicalTorusChartDifference k p).2)
    (h₂' : (physicalTorusChartDifference k p).2 < Real.pi) :
    physicalTorusChartDifference (-k) (-p) =
      -physicalTorusChartDifference k p := by
  let q := physicalTorusChartDifference k p
  let m : ℤ := ⌊(k.1 - p.1 + Real.pi) / (2 * Real.pi)⌋
  let n : ℤ := ⌊(k.2 - p.2 + Real.pi) / (2 * Real.pi)⌋
  have hdiff1 : k.1 - p.1 = q.1 + 2 * Real.pi * (m : ℝ) := by
    dsimp [q, m, physicalTorusChartDifference]
    ring
  have hdiff2 : k.2 - p.2 = q.2 + 2 * Real.pi * (n : ℝ) := by
    dsimp [q, n, physicalTorusChartDifference]
    ring
  have hneg : (-k) - (-p) = (-q) + dressedDispersionFamilyPeriod (-m) (-n) := by
    apply Prod.ext
    · change -k.1 - -p.1 = _
      rw [show -k.1 - -p.1 = -(k.1 - p.1) by ring, hdiff1]
      simp [dressedDispersionFamilyPeriod]
      ring
    · change -k.2 - -p.2 = _
      rw [show -k.2 - -p.2 = -(k.2 - p.2) by ring, hdiff2]
      simp [dressedDispersionFamilyPeriod]
      ring
  have hcenterSub : ((-q) + dressedDispersionFamilyPeriod (-m) (-n)) - (0, 0) =
      (-q) + dressedDispersionFamilyPeriod (-m) (-n) := by
    ext <;> simp
  have hchart := physicalTorusChartDifference_sameDisplacement
    (-k) (-p) ((-q) + dressedDispersionFamilyPeriod (-m) (-n)) (0, 0)
      (hneg.trans hcenterSub.symm)
  have hperiod := physicalTorusChartDifference_addPeriod_local (-q) (0, 0) (-m) (-n)
  have hchart' := hchart
  simp only [dressedDispersionFamilyPeriod] at hchart'
  have hq₁ : -Real.pi < q.1 ∧ q.1 < Real.pi := by
    simpa [q] using And.intro h₁ h₁'
  have hq₂ : -Real.pi < q.2 ∧ q.2 < Real.pi := by
    simpa [q] using And.intro h₂ h₂'
  have hden : 0 < 2 * Real.pi := by positivity
  have hfloor₁ : ⌊(-q.1 + Real.pi) / (2 * Real.pi)⌋ = (0 : ℤ) := by
    apply Int.floor_eq_zero_iff.mpr
    constructor
    · apply div_nonneg
      · linarith [hq₁.2]
      · linarith
    · apply (div_lt_one hden).2
      linarith [hq₁.1]
  have hfloor₂ : ⌊(-q.2 + Real.pi) / (2 * Real.pi)⌋ = (0 : ℤ) := by
    apply Int.floor_eq_zero_iff.mpr
    constructor
    · apply div_nonneg
      · linarith [hq₂.2]
      · linarith
    · apply (div_lt_one hden).2
      linarith [hq₂.1]
  rw [hchart', hperiod]
  change physicalTorusChartDifference (-q) (0, 0) = -q
  ext
  · simp [physicalTorusChartDifference, hfloor₁]
  · simp [physicalTorusChartDifference, hfloor₂]

private theorem momentumNorm_firstCoord_abs_le (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q := by
  calc
    |q.1| = ‖q.1‖ := by simp
    _ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    _ ≤ momentumNorm q := momentumProductNorm_le q

private theorem momentumNorm_secondCoord_abs_le (q : ℝ × ℝ) :
    |q.2| ≤ momentumNorm q := by
  calc
    |q.2| = ‖q.2‖ := by simp
    _ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    _ ≤ momentumNorm q := momentumProductNorm_le q

private theorem physicalTorusChartDifference_reconstruct (k p : ℝ × ℝ) :
    ∃ m n : ℤ,
      k = p + physicalTorusChartDifference k p + dressedDispersionFamilyPeriod m n := by
  let q := physicalTorusChartDifference k p
  let m : ℤ := ⌊(k.1 - p.1 + Real.pi) / (2 * Real.pi)⌋
  let n : ℤ := ⌊(k.2 - p.2 + Real.pi) / (2 * Real.pi)⌋
  refine ⟨m, n, ?_⟩
  ext <;> dsimp [q, m, n, physicalTorusChartDifference,
    dressedDispersionFamilyPeriod] <;> ring

private theorem dressedDispersionFamilyFixedTorusChart_addPeriod_iff
    (B : DressedDispersionFamilyChartData) (flavor : Fin 2) (ρ : ℝ)
    (k : ℝ × ℝ) (m n : ℤ) :
    k + dressedDispersionFamilyPeriod m n ∈
        dressedDispersionFamilyFixedTorusChart B flavor ρ ↔
      k ∈ dressedDispersionFamilyFixedTorusChart B flavor ρ := by
  simp only [dressedDispersionFamilyFixedTorusChart, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - m, b - n, ?_⟩
    have hvec :
        k + dressedDispersionFamilyPeriod m n - Complex.equivRealProd (B.p flavor) -
            dressedDispersionFamilyPeriod a b =
          k - Complex.equivRealProd (B.p flavor) -
            dressedDispersionFamilyPeriod (a - m) (b - n) := by
      ext <;> simp [dressedDispersionFamilyPeriod] <;> ring
    rw [hvec] at h
    exact h
  · rintro ⟨a, b, h⟩
    refine ⟨a + m, b + n, ?_⟩
    have hvec :
        k + dressedDispersionFamilyPeriod m n - Complex.equivRealProd (B.p flavor) -
            dressedDispersionFamilyPeriod (a + m) (b + n) =
          k - Complex.equivRealProd (B.p flavor) - dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod] <;> ring
    rw [hvec]
    exact h

/-- The parameterized source family. Its only family fields are the bare source data and the
small scales from eq. (5.20) [`eq:physical-parameter-chart`]; the setups at each `y` are derived using the chart theorem above.
No continuity or covariance-envelope conclusions are stored in this carrier. -/
structure DressedDispersionSourceFamily where
  source : DressedSourceWitnessedData
  s₀ : {x : ℝ // 0 < x}
  bStar : ℝ
  bStar_pos : 0 < bStar
  s₀_small : s₀.1 ≤ dressedSourceContinuityEpsilon source
  bStar_small : bStar ≤ dressedSourceContinuityEpsilon source

/-- The moving physical setup at a parameter in the source family ball. -/
noncomputable def dressedDispersionSourceFamilySetup (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : PhysicalDispersionSetup :=
  dressedSourceSetupAt F.source F.s₀ y.1
    ((dressedSourceChartEpsilon_spec F.source).2 F.s₀.1 F.s₀.property
      (F.s₀_small.trans (dressedSourceContinuityEpsilon_spec F.source).2.1)
      F.bStar F.bStar_pos
      (F.bStar_small.trans (dressedSourceContinuityEpsilon_spec F.source).2.1)
      y.1 y.2)

/-- The physical adapted cutoff agrees with the chart theorem's local cutoff at every source
parameter. -/
theorem dressedDispersionSourceFamilySetup_cutoff_eq
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    physicalDispersionAdaptedCutoff (dressedDispersionSourceFamilySetup F y) q =
      dressedDispersionFamilyAdaptedCutoff F.source.chart ⟨F.s₀.1, F.s₀.property⟩ y.1 q := by
  have hcoord : physicalDispersionCoordinateMap
      (dressedDispersionSourceFamilySetup F y) q =
      dressedChartMatrixApply
        (dressedDispersionFamilyCoordinateMatrix F.source.chart
          ⟨F.s₀.1, F.s₀.property⟩ y.1) q := by
    ext <;> simp [dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      physicalDispersionCoordinateMap, physicalDispersionLinearPlus,
      physicalDispersionLinearCoefficient, dressedDispersionFamilyCoordinateMatrix,
      dressedDispersionFamilyChartCoefficient, dressedChartCoordinateMatrix,
      dressedChartMatrixApply] <;> ring
  change F.source.chart.chi
      ((physicalDispersionCoordinateMap (dressedDispersionSourceFamilySetup F y) q).1 /
        F.s₀.1,
        (physicalDispersionCoordinateMap (dressedDispersionSourceFamilySetup F y) q).2 /
          F.s₀.1) =
    F.source.chart.chi
      ((dressedChartMatrixApply
          (dressedDispersionFamilyCoordinateMatrix F.source.chart
            ⟨F.s₀.1, F.s₀.property⟩ y.1) q).1 / F.s₀.1,
        (dressedChartMatrixApply
          (dressedDispersionFamilyCoordinateMatrix F.source.chart
            ⟨F.s₀.1, F.s₀.property⟩ y.1) q).2 / F.s₀.1)
  rw [hcoord]

private theorem dressedDispersionFamilyMinusAdaptedCutoff_eq_plus
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) :
    dressedDispersionFamilyMinusAdaptedCutoff B s₀ y q =
      dressedDispersionFamilyAdaptedCutoff B s₀ y q := by
  let ell := dressedDispersionFamilyChartCoefficient B s₀ y
  let plus := dressedChartMatrixApply (dressedChartCoordinateMatrix ell) q
  let minus := dressedChartMatrixApply
    (dressedChartCoordinateMatrix (-star ell.1, -star ell.2)) q
  have hminus : minus = (-plus.1, plus.2) := by
    ext <;> simp [minus, plus, dressedChartMatrixApply, dressedChartCoordinateMatrix,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hnorm : momentumNorm (minus.1 / s₀.1, minus.2 / s₀.1) =
      momentumNorm (plus.1 / s₀.1, plus.2 / s₀.1) := by
    rw [hminus]
    unfold momentumNorm
    congr 1 <;> ring
  unfold dressedDispersionFamilyMinusAdaptedCutoff dressedDispersionFamilyAdaptedCutoff
  simpa [ell, plus, minus, dressedDispersionFamilyCoordinateMatrix,
    dressedDispersionFamilyChartCoefficient, dressedChartCoordinateMatrix] using B.chi_radial
      (minus.1 / s₀.1, minus.2 / s₀.1)
      (plus.1 / s₀.1, plus.2 / s₀.1) hnorm

private theorem physicalTorusChartDifference_self (k : ℝ × ℝ) :
    physicalTorusChartDifference k k = (0, 0) := by
  have hfloor : ⌊Real.pi / (2 * Real.pi)⌋ = (0 : ℤ) := by
    have hratio : Real.pi / (2 * Real.pi) = (1 : ℝ) / 2 := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hratio]
    norm_num
  ext <;> simp [physicalTorusChartDifference, hfloor]

/-- The setup's bare symbol retains the reality symmetry assumed of the bare dispersion. -/
theorem dressedDispersionSourceFamilySetup_mu_conjugation
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (k : ℝ × ℝ) :
    (dressedDispersionSourceFamilySetup F y).mu (-k) =
      star ((dressedDispersionSourceFamilySetup F y).mu k) := by
  exact dressedSourceSetupAt_mu_conjugation F.source F.s₀ y.1
    ((dressedSourceChartControl F.source).chartValid F.s₀.1 F.s₀.property
      (F.s₀_small.trans (dressedSourceContinuityEpsilon_spec F.source).2.1)
      F.bStar F.bStar_pos
      (F.bStar_small.trans (dressedSourceContinuityEpsilon_spec F.source).2.1)
      y.1 y.2) k

private theorem dressedDispersionSourceFamilySetup_cutoffSupport_lt_pi
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hcut : physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F y) q ≠ 0) :
    momentumNorm q < Real.pi := by
  let B := dressedSourceChartControl F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ B.scaleBound := F.s₀_small.trans hε.2.1
  have hbChart : F.bStar ≤ B.scaleBound := F.bStar_small.trans hε.2.1
  have hchartCut : dressedDispersionFamilyAdaptedCutoff F.source.chart
      ⟨F.s₀.1, F.s₀.property⟩ y.1 q ≠ 0 := by
    rw [← dressedDispersionSourceFamilySetup_cutoff_eq F y q]
    exact hcut
  have hsupport := B.plusSupport F.s₀.1 F.s₀.property hs₀Chart
    F.bStar F.bStar_pos hbChart y.1 y.2 q hchartCut
  have hscale := dressedSourceContinuityEpsilon_support_scale F.source
  have hs₀Support : F.s₀.1 ≤ Real.pi / (B.matrixBound + 1) :=
    F.s₀_small.trans (by simpa [B] using hscale)
  have hbound : B.matrixBound * F.s₀.1 ≤
      B.matrixBound * (Real.pi / (B.matrixBound + 1)) :=
    mul_le_mul_of_nonneg_left hs₀Support (le_of_lt B.matrixBound_pos)
  have hstrict : B.matrixBound * (Real.pi / (B.matrixBound + 1)) < Real.pi := by
    have hratio : B.matrixBound / (B.matrixBound + 1) < 1 := by
      apply (div_lt_one₀ (by linarith [B.matrixBound_pos])).2
      linarith
    calc
      B.matrixBound * (Real.pi / (B.matrixBound + 1)) =
          Real.pi * (B.matrixBound / (B.matrixBound + 1)) := by ring
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hratio Real.pi_pos
      _ = Real.pi := by ring
  exact lt_of_le_of_lt (le_trans hsupport hbound) hstrict

private theorem physicalDispersionAdaptedCutoff_neg (P : PhysicalDispersionSetup)
    (q : ℝ × ℝ) :
    physicalDispersionAdaptedCutoff P (-q) = physicalDispersionAdaptedCutoff P q := by
  have hlinear : physicalDispersionLinearPlus P (-q) =
      -physicalDispersionLinearPlus P q := by
    simp [physicalDispersionLinearPlus]
    ring
  have hcoord : physicalDispersionCoordinateMap P (-q) =
      -physicalDispersionCoordinateMap P q := by
    unfold physicalDispersionCoordinateMap
    rw [hlinear]
    simp
  change P.chi ((physicalDispersionCoordinateMap P (-q)).1 / P.s0.1,
      (physicalDispersionCoordinateMap P (-q)).2 / P.s0.1) =
    P.chi ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
      (physicalDispersionCoordinateMap P q).2 / P.s0.1)
  rw [hcoord]
  change P.chi (-(physicalDispersionCoordinateMap P q).1 / P.s0.1,
      -(physicalDispersionCoordinateMap P q).2 / P.s0.1) =
    P.chi ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
      (physicalDispersionCoordinateMap P q).2 / P.s0.1)
  have hscale :
      ((-(physicalDispersionCoordinateMap P q).1) / P.s0.1,
        (-(physicalDispersionCoordinateMap P q).2) / P.s0.1) =
      -((physicalDispersionCoordinateMap P q).1 / P.s0.1,
        (physicalDispersionCoordinateMap P q).2 / P.s0.1) := by
    ext <;> simp <;> ring
  rw [hscale]
  exact P.chiEven _

/-- The real momentum coordinates of the moving plus chart center (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionPlusCenter (P : PhysicalDispersionSetup) : ℝ × ℝ :=
  (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))

/-- The real momentum coordinates of the paired minus chart center (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionMinusCenter (P : PhysicalDispersionSetup) : ℝ × ℝ :=
  (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))

private theorem dressedDispersionSourceFamilySetup_centers_eq
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    physicalDispersionPlusCenter (dressedDispersionSourceFamilySetup F y) =
        Complex.equivRealProd
          (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) ∧
      physicalDispersionMinusCenter (dressedDispersionSourceFamilySetup F y) =
        Complex.equivRealProd
          (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) := by
  constructor <;> simp [physicalDispersionPlusCenter, physicalDispersionMinusCenter,
    physicalDispersionPoint, physicalDispersionPlusPoint,
    dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
    dressedDispersionFamilyChartPoint, Complex.equivRealProd]

private noncomputable def physicalDispersionPlusTerm (P : PhysicalDispersionSetup) (k : ℝ × ℝ) : ℂ :=
  (physicalDispersionAdaptedCutoff P
    (physicalTorusChartDifference k (physicalDispersionPlusCenter P)) : ℂ) *
    physicalDispersionJetPlus P
      (physicalTorusChartDifference k (physicalDispersionPlusCenter P))

private noncomputable def physicalDispersionMinusTerm (P : PhysicalDispersionSetup) (k : ℝ × ℝ) : ℂ :=
  (physicalDispersionAdaptedCutoff P
    (physicalTorusChartDifference k (physicalDispersionMinusCenter P)) : ℂ) *
    physicalDispersionJetMinus P
      (physicalTorusChartDifference k (physicalDispersionMinusCenter P))

private theorem physicalDispersionMinusCenter_eq_neg_plus
    (P : PhysicalDispersionSetup) :
    physicalDispersionMinusCenter P = -physicalDispersionPlusCenter P := by
  ext <;> simp [physicalDispersionMinusCenter, physicalDispersionPlusCenter,
    physicalDispersionPoint, physicalDispersionPlusPoint]

private theorem physicalDispersionMinusTerm_eq_star_plus_at_neg
    (P : PhysicalDispersionSetup)
    (hSupport : ∀ q, physicalDispersionAdaptedCutoff P q ≠ 0 →
      momentumNorm q < Real.pi) (k : ℝ × ℝ) :
    physicalDispersionMinusTerm P k = star (physicalDispersionPlusTerm P (-k)) := by
  let qPlus := physicalTorusChartDifference (-k) (physicalDispersionPlusCenter P)
  let qMinus := physicalTorusChartDifference k (physicalDispersionMinusCenter P)
  have hcent := physicalDispersionMinusCenter_eq_neg_plus P
  have hqIfPlus :
      physicalDispersionAdaptedCutoff P qPlus ≠ 0 → qMinus = -qPlus := by
    intro hq
    have hnorm := hSupport qPlus hq
    have hq₁ := momentumNorm_firstCoord_abs_le qPlus
    have hq₂ := momentumNorm_secondCoord_abs_le qPlus
    have h₁low : -Real.pi < qPlus.1 :=
      lt_of_lt_of_le (neg_lt_neg (hq₁.trans_lt hnorm)) (neg_abs_le qPlus.1)
    have h₁high : qPlus.1 < Real.pi :=
      lt_of_le_of_lt (le_abs_self qPlus.1) (hq₁.trans_lt hnorm)
    have h₂low : -Real.pi < qPlus.2 :=
      lt_of_lt_of_le (neg_lt_neg (hq₂.trans_lt hnorm)) (neg_abs_le qPlus.2)
    have h₂high : qPlus.2 < Real.pi :=
      lt_of_le_of_lt (le_abs_self qPlus.2) (hq₂.trans_lt hnorm)
    have hreflection := physicalTorusChartDifference_neg_of_interior
      (-k) (physicalDispersionPlusCenter P) h₁low h₁high h₂low h₂high
    simpa [qPlus, qMinus, hcent] using hreflection
  have hqIfMinus :
      physicalDispersionAdaptedCutoff P qMinus ≠ 0 → qPlus = -qMinus := by
    intro hq
    have hnorm := hSupport qMinus hq
    have hq₁ := momentumNorm_firstCoord_abs_le qMinus
    have hq₂ := momentumNorm_secondCoord_abs_le qMinus
    have h₁low : -Real.pi < qMinus.1 :=
      lt_of_lt_of_le (neg_lt_neg (hq₁.trans_lt hnorm)) (neg_abs_le qMinus.1)
    have h₁high : qMinus.1 < Real.pi :=
      lt_of_le_of_lt (le_abs_self qMinus.1) (hq₁.trans_lt hnorm)
    have h₂low : -Real.pi < qMinus.2 :=
      lt_of_lt_of_le (neg_lt_neg (hq₂.trans_lt hnorm)) (neg_abs_le qMinus.2)
    have h₂high : qMinus.2 < Real.pi :=
      lt_of_le_of_lt (le_abs_self qMinus.2) (hq₂.trans_lt hnorm)
    have hreflection := physicalTorusChartDifference_neg_of_interior
      k (physicalDispersionMinusCenter P) h₁low h₁high h₂low h₂high
    simpa [qPlus, qMinus, hcent] using hreflection
  change (physicalDispersionAdaptedCutoff P qMinus : ℂ) *
      physicalDispersionJetMinus P qMinus =
    star ((physicalDispersionAdaptedCutoff P qPlus : ℂ) *
      physicalDispersionJetPlus P qPlus)
  by_cases hplus : physicalDispersionAdaptedCutoff P qPlus ≠ 0
  · have hq := hqIfPlus hplus
    have hcut : physicalDispersionAdaptedCutoff P qMinus =
        physicalDispersionAdaptedCutoff P qPlus := by
      rw [hq]
      exact physicalDispersionAdaptedCutoff_neg P qPlus
    have hjet : physicalDispersionJetMinus P qMinus =
        star (physicalDispersionJetPlus P qPlus) := by
      rw [hq]
      simp [physicalDispersionJetMinus]
    rw [hcut, hjet]
    simp
  · have hplusZero : physicalDispersionAdaptedCutoff P qPlus = 0 := by
      by_contra h
      exact hplus h
    have hminusZero : physicalDispersionAdaptedCutoff P qMinus = 0 := by
      by_contra hnonzero
      have hq := hqIfMinus hnonzero
      have heven := physicalDispersionAdaptedCutoff_neg P qMinus
      have heq : physicalDispersionAdaptedCutoff P qPlus =
          physicalDispersionAdaptedCutoff P qMinus := by
        rw [hq]
        exact heven
      rw [hplusZero] at heq
      exact hnonzero heq.symm
    simp [hplusZero, hminusZero]

/-- Reflection of the dressed dispersion follows from the paired charts, real bare symbol and
cutoff support inside the centered torus representatives. -/
theorem physicalDressedDispersion_conjugation_of_chartSupport
    (P : PhysicalDispersionSetup)
    (hμ : ∀ k, P.mu (-k) = star (P.mu k))
    (hSupport : ∀ q, physicalDispersionAdaptedCutoff P q ≠ 0 →
      momentumNorm q < Real.pi) (k : ℝ × ℝ) :
    physicalDressedDispersion P (-k) = star (physicalDressedDispersion P k) := by
  have hminus := physicalDispersionMinusTerm_eq_star_plus_at_neg P hSupport k
  have hminus' := physicalDispersionMinusTerm_eq_star_plus_at_neg P hSupport (-k)
  have hplus : physicalDispersionPlusTerm P (-k) =
      star (physicalDispersionMinusTerm P k) := by
    have h := congrArg star hminus
    simpa using h.symm
  change P.mu (-k) - physicalDispersionPlusTerm P (-k) -
      physicalDispersionMinusTerm P (-k) =
    star (P.mu k - physicalDispersionPlusTerm P k -
      physicalDispersionMinusTerm P k)
  rw [hμ, hplus, hminus']
  simp
  ring

/-- The bare source reality hypothesis and the common small chart scale imply the global
conjugation identity for every dressed dispersion in the family (§5.4.1 [`sec:infrared-scales`]; eq. (5.21) [`eq:physical-dispersion`]). -/
theorem dressedDispersionSourceFamily_dressedConjugation
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (k : ℝ × ℝ) :
    physicalDressedDispersion (dressedDispersionSourceFamilySetup F y) (-k) =
      star (physicalDressedDispersion (dressedDispersionSourceFamilySetup F y) k) := by
  apply physicalDressedDispersion_conjugation_of_chartSupport
    (dressedDispersionSourceFamilySetup F y)
  · exact dressedDispersionSourceFamilySetup_mu_conjugation F y
  · intro q hq
    exact dressedDispersionSourceFamilySetup_cutoffSupport_lt_pi F y q hq

/-- The physical chart equation gives the plus zero, while the paired chart supports keep the
other subtraction away from that point (§5.4.3 [`sec:physical-matching`]). -/
theorem dressedDispersionSourceFamily_plusZero
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    physicalDressedDispersion (dressedDispersionSourceFamilySetup F y)
      (physicalDispersionPlusCenter (dressedDispersionSourceFamilySetup F y)) = 0 := by
  let P := dressedDispersionSourceFamilySetup F y
  let B := dressedSourceChartControl F.source
  let cPlus := physicalDispersionPlusCenter P
  let cMinus := physicalDispersionMinusCenter P
  let qMinus := physicalTorusChartDifference cPlus cMinus
  have hcenters := dressedDispersionSourceFamilySetup_centers_eq F y
  have hs₀Chart : F.s₀.1 ≤ B.scaleBound :=
    F.s₀_small.trans (dressedSourceContinuityEpsilon_spec F.source).2.1
  have hbChart : F.bStar ≤ B.scaleBound :=
    F.bStar_small.trans (dressedSourceContinuityEpsilon_spec F.source).2.1
  have hmatrixZero :
      dressedChartMatrixApply
        (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) (0, 0) = (0, 0) := by
    ext <;> simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  have hchartCutZero : dressedDispersionFamilyAdaptedCutoff
      F.source.chart F.s₀ y.1 (0, 0) = 1 := by
    have hnorm : momentumNorm (0, 0) ≤ 1 := by simp [momentumNorm]
    simpa [dressedDispersionFamilyAdaptedCutoff, hmatrixZero] using
      F.source.chart.chi_one (0, 0) hnorm
  have hcutZero : physicalDispersionAdaptedCutoff P (0, 0) = 1 := by
    rw [dressedDispersionSourceFamilySetup_cutoff_eq F y (0, 0)]
    exact hchartCutZero
  have hplusFixed : cPlus ∈ dressedDispersionFamilyFixedTorusChart
      F.source.chart 0 B.fixedChartRadius := by
    have h := B.plusSupportInFixedChart F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 (0, 0) (by rw [hchartCutZero]; norm_num)
    simpa [cPlus, P, hcenters.1] using h
  have hminusCutZero : physicalDispersionAdaptedCutoff P qMinus = 0 := by
    by_contra hnonzero
    have hchartPlus : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1
        qMinus ≠ 0 := by
      rw [← dressedDispersionSourceFamilySetup_cutoff_eq F y qMinus]
      exact hnonzero
    have hchartMinus : dressedDispersionFamilyMinusAdaptedCutoff F.source.chart F.s₀ y.1
        qMinus ≠ 0 := by
      rw [dressedDispersionFamilyMinusAdaptedCutoff_eq_plus]
      exact hchartPlus
    have hminusChart := B.minusSupportInFixedChart F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 qMinus hchartMinus
    have hminusBase : cMinus + qMinus ∈
        dressedDispersionFamilyFixedTorusChart F.source.chart 1 B.fixedChartRadius := by
      simpa [cMinus, P, hcenters.2] using hminusChart
    obtain ⟨m, n, hrec⟩ :=
      physicalTorusChartDifference_reconstruct cPlus cMinus
    have hrec' : cPlus = cMinus + qMinus + dressedDispersionFamilyPeriod m n := by
      simpa [qMinus] using hrec
    have hplusInMinus : cPlus ∈
        dressedDispersionFamilyFixedTorusChart F.source.chart 1 B.fixedChartRadius := by
      rw [hrec']
      exact (dressedDispersionFamilyFixedTorusChart_addPeriod_iff F.source.chart 1
        B.fixedChartRadius (cMinus + qMinus) m n).2 hminusBase
    exact (Set.disjoint_left.mp B.fixedChartsDisjoint) hplusFixed hplusInMinus
  have hplusTau : physicalTorusChartDifference cPlus cPlus = (0, 0) :=
    physicalTorusChartDifference_self cPlus
  let I := physicalParameterLocalInverseData P.D P.p0 P.hp0
  have hV : (P.s0.1 : ℂ) * P.y.1 ∈ I.V := P.yInChart
  have hmu : P.mu cPlus = (P.s0.1 : ℂ) * P.y.1 := by
    rw [P.mu_eq]
    have hcoordinate : physicalPlaneToComplex cPlus = physicalDispersionPlusPoint P := by
      simp [cPlus, P, physicalDispersionPlusCenter, physicalDispersionPoint,
        physicalDispersionPlusPoint, physicalPlaneToComplex, Complex.equivRealProd]
    rw [hcoordinate]
    exact I.rightInverse _ hV
  change P.mu cPlus -
      (physicalDispersionAdaptedCutoff P (physicalTorusChartDifference cPlus cPlus) : ℂ) *
        physicalDispersionJetPlus P (physicalTorusChartDifference cPlus cPlus) -
      (physicalDispersionAdaptedCutoff P qMinus : ℂ) *
        physicalDispersionJetMinus P qMinus = 0
  rw [hplusTau, hcutZero, hminusCutZero]
  simp [physicalDispersionJetPlus, hmu]

/-- Once the defining plus-zero identity is established, the conjugation relation gives the
paired minus zero immediately (§5.4.3 [`sec:physical-matching`]). -/
theorem dressedDispersionSourceFamily_minusZero_of_plusZero
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar)
    (hplus : physicalDressedDispersion (dressedDispersionSourceFamilySetup F y)
      (physicalDispersionPlusCenter (dressedDispersionSourceFamilySetup F y)) = 0) :
    physicalDressedDispersion (dressedDispersionSourceFamilySetup F y)
      (physicalDispersionMinusCenter (dressedDispersionSourceFamilySetup F y)) = 0 := by
  let P := dressedDispersionSourceFamilySetup F y
  have hconj := dressedDispersionSourceFamily_dressedConjugation F y
    (physicalDispersionPlusCenter P)
  rw [hplus] at hconj
  simpa [P, physicalDispersionMinusCenter_eq_neg_plus] using hconj

/-- The dressed minus Fermi point is a zero of the dressed dispersion, as follows from the
plus-zero identity and conjugation (§5.4.3 [`sec:physical-matching`]). -/
theorem dressedDispersionSourceFamily_minusZero
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    physicalDressedDispersion (dressedDispersionSourceFamilySetup F y)
      (physicalDispersionMinusCenter (dressedDispersionSourceFamilySetup F y)) = 0 := by
  exact dressedDispersionSourceFamily_minusZero_of_plusZero F y
    (dressedDispersionSourceFamily_plusZero F y)

private theorem physicalChartParameterNorm_first_le (y : PhysicalChartParameter) :
    ‖y.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hsum : ‖y.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.1‖ = Real.sqrt (‖y.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hsum

/-- The moving plus Fermi point is continuous on the source parameter ball. The small-scale
threshold ensures that `s₀ y₀` stays in the common neighborhood on which the selected inverse
is the smooth local branch (eq. (5.20) [`eq:physical-parameter-chart`]). -/
theorem dressedDispersionSourceFamily_plusPoint_continuous
    (F : DressedDispersionSourceFamily) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionPlusPoint (dressedDispersionSourceFamilySetup F y) := by
  let D := F.source.chart.D
  let p₀ := F.source.chart.p 0
  let hp₀ := F.source.chart.simpleZero 0
  let δ := dressedSourceBranchRadius F.source
  let ε := dressedSourceContinuityEpsilon F.source
  have hbranch := dressedSourceBranchRadius_spec F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hargContinuous : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (F.s₀.1 : ℂ) * y.1.1 := by fun_prop
  have hargMem : ∀ y : DressedSourceParameter F.s₀.1 F.bStar,
      (F.s₀.1 : ℂ) * y.1.1 ∈ Metric.ball (0 : ℂ) δ := by
    intro y
    have hscale : ‖(F.s₀.1 : ℂ) * y.1.1‖ ≤ F.s₀.1 * physicalChartParameterNorm y.1 := by
      calc
        ‖(F.s₀.1 : ℂ) * y.1.1‖ = F.s₀.1 * ‖y.1.1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt F.s₀.property)]
        _ ≤ F.s₀.1 * physicalChartParameterNorm y.1 :=
          mul_le_mul_of_nonneg_left (physicalChartParameterNorm_first_le y.1)
            (le_of_lt F.s₀.property)
    have hparam : physicalChartParameterNorm y.1 ≤ F.bStar * F.s₀.1 := y.2
    have hprod : F.s₀.1 * physicalChartParameterNorm y.1 ≤ ε ^ 3 := by
      calc
        F.s₀.1 * physicalChartParameterNorm y.1 ≤ F.s₀.1 * (F.bStar * F.s₀.1) :=
          mul_le_mul_of_nonneg_left hparam (le_of_lt F.s₀.property)
        _ ≤ ε * (ε * ε) := by
          apply mul_le_mul
          · exact F.s₀_small
          · exact mul_le_mul F.bStar_small F.s₀_small (le_of_lt F.s₀.property)
              (le_of_lt hε.1)
          · exact mul_nonneg (le_of_lt F.bStar_pos) (le_of_lt F.s₀.property)
          · exact le_of_lt hε.1
        _ = ε ^ 3 := by ring
    have hεsq : ε ^ 2 ≤ ε := by
      nlinarith [mul_nonneg (le_of_lt hε.1) (by linarith [hε.2.2.1] : 0 ≤ 1 - ε)]
    have hcube : ε ^ 3 ≤ ε := by
      calc
        ε ^ 3 = ε * ε ^ 2 := by ring
        _ ≤ ε * ε := mul_le_mul_of_nonneg_left hεsq (le_of_lt hε.1)
        _ = ε ^ 2 := by ring
        _ ≤ ε := hεsq
    have hnormle : ‖(F.s₀.1 : ℂ) * y.1.1‖ ≤ ε :=
      (hscale.trans hprod).trans hcube
    have hlt : ‖(F.s₀.1 : ℂ) * y.1.1‖ < δ :=
      hnormle.trans_lt (by simpa [δ, ε] using hε.2.2.2)
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact hlt
  change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    (physicalParameterLocalInverseData D p₀ hp₀).π ((F.s₀.1 : ℂ) * y.1.1)
  exact hbranch.2.comp_continuous hargContinuous hargMem

private theorem bareGradientCoordinates_contDiff_forFamily (D : BareDispersion) :
    ContDiff ℝ ∞ (bareGradientCoordinates D) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ D.μ) := by
    apply D.smooth.fderiv_right
    simp
  have h1 : ContDiff ℝ ∞ (fun p : ℂ => fderiv ℝ D.μ p (1 : ℂ)) :=
    hF.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p : ℂ => fderiv ℝ D.μ p Complex.I) :=
    hF.clm_apply contDiff_const
  exact h1.prodMk h2

/-- The moving linear coefficient is continuous, by smoothness of the bare differential and
continuity of the moving inverse-chart point (eq. (5.20) [`eq:physical-parameter-chart`]). -/
theorem dressedDispersionSourceFamily_linearCoefficient_continuous
    (F : DressedDispersionSourceFamily) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionLinearCoefficient (dressedDispersionSourceFamilySetup F y) := by
  have hp := dressedDispersionSourceFamily_plusPoint_continuous F
  have hgrad : Continuous (bareGradientCoordinates F.source.chart.D) :=
    (bareGradientCoordinates_contDiff_forFamily F.source.chart.D).continuous
  have hcomp := hgrad.comp hp
  have hsnd : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar => y.1.2 := by
    fun_prop
  change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    bareGradientCoordinates F.source.chart.D
      (physicalDispersionPlusPoint (dressedDispersionSourceFamilySetup F y)) - y.1.2
  exact hcomp.sub hsnd

/-- The moving adapted cutoff at a fixed local displacement is continuous in the source
parameter. Its only moving input is the chart differential (§5.4.3 [`sec:physical-matching`]). -/
theorem dressedDispersionSourceFamily_adaptedCutoff_continuous
    (F : DressedDispersionSourceFamily) (q : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionAdaptedCutoff (dressedDispersionSourceFamilySetup F y) q := by
  let P := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionSourceFamilySetup F y
  have hell : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionLinearCoefficient (P y) :=
    dressedDispersionSourceFamily_linearCoefficient_continuous F
  have hlinear : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionLinearPlus (P y) q := by
    unfold physicalDispersionLinearPlus
    exact ((continuous_fst.comp hell).mul continuous_const).add
      ((continuous_snd.comp hell).mul continuous_const)
  have hcoord : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionCoordinateMap (P y) q := by
    unfold physicalDispersionCoordinateMap
    exact (Complex.continuous_re.comp hlinear).prodMk
      (Complex.continuous_im.comp hlinear)
  have hscaled : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      ((physicalDispersionCoordinateMap (P y) q).1 / F.s₀.1,
        (physicalDispersionCoordinateMap (P y) q).2 / F.s₀.1) := by
    have hfirst : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (physicalDispersionCoordinateMap (P y) q).1 * F.s₀.1⁻¹ :=
      (continuous_fst.comp hcoord).mul continuous_const
    have hsecond : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (physicalDispersionCoordinateMap (P y) q).2 * F.s₀.1⁻¹ :=
      (continuous_snd.comp hcoord).mul continuous_const
    simpa [div_eq_mul_inv] using hfirst.prodMk hsecond
  have hchi : Continuous F.source.chart.chi := F.source.cutoffGevreyTwo.1.continuous
  change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    F.source.chart.chi
      ((physicalDispersionCoordinateMap (P y) q).1 / F.s₀.1,
        (physicalDispersionCoordinateMap (P y) q).2 / F.s₀.1)
  exact hchi.comp hscaled

/-- The local plus-chart form of the dressed dispersion. The second torus chart is absent
inside the plus chart, as in the disjoint adapted charts of §5.4.3 [`sec:physical-matching`]. -/
noncomputable def dressedDispersionSourceFamilyLocalPlusDispersion
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) : ℂ :=
  let P := dressedDispersionSourceFamilySetup F y
  P.mu (Complex.equivRealProd (physicalDispersionPlusPoint P) + q) -
    physicalDispersionAdaptedCutoff P q * physicalDispersionJetPlus P q

/-- At each fixed local displacement, the local dressed dispersion depends continuously on
the moving parameter. -/
theorem dressedDispersionSourceFamily_localPlusDispersion_continuous
    (F : DressedDispersionSourceFamily) (q : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      dressedDispersionSourceFamilyLocalPlusDispersion F y q := by
  let P := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionSourceFamilySetup F y
  have hp := dressedDispersionSourceFamily_plusPoint_continuous F
  have hcut := dressedDispersionSourceFamily_adaptedCutoff_continuous F q
  have hjet : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionJetPlus (P y) q := by
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (F.s₀.1 : ℂ) * y.1.1 + y.1.2.1 * (q.1 : ℂ) + y.1.2.2 * (q.2 : ℂ)
    fun_prop
  have hcoords : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      Complex.equivRealProd (physicalDispersionPlusPoint (P y)) + q :=
    (Complex.lipschitz_equivRealProd.continuous.comp hp).add continuous_const
  have hplane : Continuous physicalPlaneToComplex := by
    unfold physicalPlaneToComplex
    fun_prop
  have hmomentum : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalPlaneToComplex (Complex.equivRealProd (physicalDispersionPlusPoint (P y)) + q) := by
    exact hplane.comp hcoords
  have hmu : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      F.source.chart.D.μ
        (physicalPlaneToComplex (Complex.equivRealProd (physicalDispersionPlusPoint (P y)) + q)) :=
    F.source.chart.D.smooth.continuous.comp hmomentum
  change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    F.source.chart.D.μ
      (physicalPlaneToComplex (Complex.equivRealProd (physicalDispersionPlusPoint (P y)) + q)) -
        physicalDispersionAdaptedCutoff (P y) q * physicalDispersionJetPlus (P y) q
  have hcutC : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (physicalDispersionAdaptedCutoff (P y) q : ℂ) :=
    Complex.ofRealCLM.continuous.comp hcut
  exact hmu.sub (hcutC.mul hjet)

/-! The source parameter-ball family now has the two-zero chart carrier and stores only the
bare assumptions and small scale choices. The graph node `#fixed-spatial-continuity` still
requires deriving, rather than supplying, its multiplier and envelope estimates. -/

/-- The physical chart parameters in the source's small ball `|y| ≤ b⋆ s₀`. -/
abbrev DressedDispersionParameter (s₀ bStar : ℝ) :=
  {y : PhysicalChartParameter // physicalChartParameterNorm y ≤ bStar * s₀}

/-- Change only the chart parameter of a physical dispersion setup, retaining its common
dispersion, cutoff, scale, and periodic bare symbol. -/
noncomputable def physicalDispersionSetupAt (P : PhysicalDispersionSetup)
    (y : PhysicalChartParameter)
    (hy : y ∈ physicalParameterChartDomain P.D P.p0 P.hp0 P.s0) :
    PhysicalDispersionSetup :=
  { P with y := y, yInChart := hy }

/-- Analytic input for the dominated-convergence calculation after multiplier regularity and
envelopes have been established. This is only a conditional helper carrier: its continuity and
envelope fields are outputs of `lem:dressed-dispersion-family` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]), so it is not
the graph-node source family. That source family is represented by `DressedDispersionSourceData`
above. -/
structure DressedDispersionFixedSpatialDCTData where
  base : PhysicalDispersionSetup
  base_at_zero : base.y = (0, 0, 0)
  bStar : ℝ
  bStar_pos : 0 < bStar
  chartValid : ∀ y : DressedDispersionParameter base.s0.1 bStar,
    y.1 ∈ physicalParameterChartDomain base.D base.p0 base.hp0 base.s0
  fastParameterContinuous : ∀ k,
    Continuous (fun y : DressedDispersionParameter base.s0.1 bStar =>
      movingFastCovarianceSymbol
        (physicalDispersionSetupAt base y.1 (chartValid y)) k)
  fastMomentumContinuous : ∀ y : DressedDispersionParameter base.s0.1 bStar,
    Continuous (fun k => movingFastCovarianceSymbol
      (physicalDispersionSetupAt base y.1 (chartValid y)) k)
  fastUniformBound : ℝ
  fastUniformBound_nonneg : 0 ≤ fastUniformBound
  fastUniformBound_spec : ∀ y : DressedDispersionParameter base.s0.1 bStar, ∀ k,
    ‖movingFastCovarianceSymbol
      (physicalDispersionSetupAt base y.1 (chartValid y)) k‖ ≤ fastUniformBound
  shellData : DressedDispersionParameter base.s0.1 bStar → InfraredShellData
  shellDispersion_eq : ∀ y k,
    (shellData y).D k = physicalDressedDispersion
      (physicalDispersionSetupAt base y.1 (chartValid y)) k
  shellPoint_eq : ∀ y flavor,
    (shellData y).p flavor =
      (Complex.re (physicalDispersionPoint
        (physicalDispersionSetupAt base y.1 (chartValid y)) flavor),
        Complex.im (physicalDispersionPoint
          (physicalDispersionSetupAt base y.1 (chartValid y)) flavor))
  shellDifferential_eq : ∀ y flavor,
    (shellData y).differential flavor =
      fderiv ℝ
        (physicalDressedDispersion
          (physicalDispersionSetupAt base y.1 (chartValid y)))
        ((Complex.re (physicalDispersionPoint
          (physicalDispersionSetupAt base y.1 (chartValid y)) flavor),
          Complex.im (physicalDispersionPoint
            (physicalDispersionSetupAt base y.1 (chartValid y)) flavor)))
  shellParameterContinuous : ∀ j flavor k,
    Continuous (fun y => shellMultiplier (shellData y) j flavor k)
  shellMomentumContinuous : ∀ y j flavor,
    Continuous (fun k => shellMultiplier (shellData y) j flavor k)
  shellEnvelope : ℕ → Fin 2 → (ℝ × ℝ → ℝ)
  shellEnvelope_nonneg : ∀ j flavor k, 0 ≤ shellEnvelope j flavor k
  shellEnvelope_integrable : ∀ j flavor,
    Integrable (shellEnvelope j flavor) (volume.prod volume)
  shellEnvelope_spec : ∀ y j flavor k,
    ‖shellMultiplier (shellData y) j flavor k‖ ≤ shellEnvelope j flavor k

/-- The source setup at a point of the moving chart, retaining all base data. -/
noncomputable def dressedDispersionFamilySetup (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar) : PhysicalDispersionSetup :=
  physicalDispersionSetupAt F.base y.1 (F.chartValid y)

/-- A fundamental square for the `2π`-periodic momentum variables (eq. (5.22) [`eq:moving-fast-covariance`]). -/
def physicalMomentumFundamentalSquare : Set (ℝ × ℝ) :=
  Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

/-- The Fourier character at a lattice displacement. -/
noncomputable def physicalMomentumCharacter (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I *
    (((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ)))

/-- A fixed-shell Fourier integrand for the moving two-zero dispersion family. -/
noncomputable def dressedShellCoefficientIntegrand
    (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ :=
  shellMultiplier (F.shellData y) j flavor k * physicalMomentumCharacter x k

/-- The normalized fixed-spatial coefficient of an adapted infrared shell covariance. -/
noncomputable def dressedShellSpatialMatrixElement
    (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    ∫ k : ℝ × ℝ, dressedShellCoefficientIntegrand F y j flavor x k
      ∂(volume.prod volume)

/-- This is exactly the source shell covariance of the moving shell data. -/
theorem dressedShellSpatialMatrixElement_eq_shellCovariance
    (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    dressedShellSpatialMatrixElement F y j flavor x =
      shellCovariance (F.shellData y) j flavor x := by
  simp [dressedShellSpatialMatrixElement, dressedShellCoefficientIntegrand,
    physicalMomentumCharacter, shellCovariance, shellInverseFourier]

/-- The truncated Fourier integrand defining a fixed spatial coefficient of the fast
covariance multiplier. -/
noncomputable def physicalFastCoefficientIntegrand
    (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar) (x : ℤ × ℤ)
    (k : ℝ × ℝ) : ℂ :=
  (physicalMomentumFundamentalSquare.indicator fun q =>
    physicalMomentumCharacter x q * movingFastCovarianceSymbol
      (dressedDispersionFamilySetup F y) q) k

/-- The fixed spatial Fourier coefficient of the moving fast covariance, with inverse Fourier
normalization `(2π)⁻²` (eq. (5.22) [`eq:moving-fast-covariance`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
noncomputable def physicalFastSpatialMatrixElement
    (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar) (x : ℤ × ℤ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
    ∫ k : ℝ × ℝ, physicalFastCoefficientIntegrand F y x k

private theorem physicalMomentumFundamentalSquare_measurable :
    MeasurableSet physicalMomentumFundamentalSquare := by
  exact measurableSet_Icc.prod measurableSet_Icc

private theorem physicalMomentumFundamentalSquare_finiteMeasure :
    volume physicalMomentumFundamentalSquare < ⊤ := by
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private theorem physicalMomentumCharacter_continuous (x : ℤ × ℤ) :
    Continuous (physicalMomentumCharacter x) := by
  unfold physicalMomentumCharacter
  fun_prop

private theorem physicalMomentumCharacter_norm (x : ℤ × ℤ) (k : ℝ × ℝ) :
    ‖physicalMomentumCharacter x k‖ = 1 := by
  unfold physicalMomentumCharacter
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem physicalFastCoefficientIntegrand_measurable
    (F : DressedDispersionFixedSpatialDCTData)
    (y : DressedDispersionParameter F.base.s0.1 F.bStar) (x : ℤ × ℤ) :
    Measurable (physicalFastCoefficientIntegrand F y x) := by
  have hprod : Measurable fun k : ℝ × ℝ =>
      physicalMomentumCharacter x k * movingFastCovarianceSymbol
        (dressedDispersionFamilySetup F y) k :=
    (physicalMomentumCharacter_continuous x).measurable.mul
      (F.fastMomentumContinuous y).measurable
  unfold physicalFastCoefficientIntegrand
  exact hprod.indicator physicalMomentumFundamentalSquare_measurable

private theorem physicalFastCoefficient_bound_integrable
    (F : DressedDispersionFixedSpatialDCTData) :
    Integrable (physicalMomentumFundamentalSquare.indicator
      fun _ : ℝ × ℝ => F.fastUniformBound) := by
  have hOn : IntegrableOn (fun _ : ℝ × ℝ => F.fastUniformBound)
      physicalMomentumFundamentalSquare volume :=
    integrableOn_const physicalMomentumFundamentalSquare_finiteMeasure.ne
  exact hOn.integrable_indicator physicalMomentumFundamentalSquare_measurable

/-- For every fixed lattice displacement, the moving fast covariance's Fourier coefficient is
continuous throughout the physical chart ball. This is the dominated-convergence step
`lem:dressed-dispersion-family#fixed-spatial-continuity` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_fastFixedSpatialContinuity
    (F : DressedDispersionFixedSpatialDCTData) (x : ℤ × ℤ) :
    Continuous (fun y => physicalFastSpatialMatrixElement F y x) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hDCT : Filter.Tendsto
      (fun y : DressedDispersionParameter F.base.s0.1 F.bStar =>
        ∫ k : ℝ × ℝ, physicalFastCoefficientIntegrand F y x k)
      (𝓝 y₀)
      (𝓝 (∫ k : ℝ × ℝ, physicalFastCoefficientIntegrand F y₀ x k)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := physicalMomentumFundamentalSquare.indicator
        fun _ : ℝ × ℝ => F.fastUniformBound)
    · filter_upwards with y
      exact (physicalFastCoefficientIntegrand_measurable F y x).aestronglyMeasurable
    · filter_upwards with y
      filter_upwards with k
      by_cases hk : k ∈ physicalMomentumFundamentalSquare
      · simpa [physicalFastCoefficientIntegrand, hk,
          dressedDispersionFamilySetup, physicalMomentumCharacter_norm] using
            F.fastUniformBound_spec y k
      · simp [physicalFastCoefficientIntegrand, hk]
    · exact physicalFastCoefficient_bound_integrable F
    · filter_upwards with k
      have hcont : Continuous fun y : DressedDispersionParameter F.base.s0.1 F.bStar =>
          physicalFastCoefficientIntegrand F y x k := by
        by_cases hk : k ∈ physicalMomentumFundamentalSquare
        · simp [physicalFastCoefficientIntegrand, dressedDispersionFamilySetup, hk]
          exact continuous_const.mul (F.fastParameterContinuous k)
        · simp [physicalFastCoefficientIntegrand, hk]
          exact continuous_const
      exact hcont.continuousAt.tendsto
  have hscale : Continuous fun z : ℂ =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * z := continuous_const.mul continuous_id
  change Filter.Tendsto
    (fun y : DressedDispersionParameter F.base.s0.1 F.bStar =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ k : ℝ × ℝ, physicalFastCoefficientIntegrand F y x k)
    (𝓝 y₀)
    (𝓝 ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
      ∫ k : ℝ × ℝ, physicalFastCoefficientIntegrand F y₀ x k))
  exact (hscale.tendsto _).comp hDCT

/-- Every fixed spatial matrix element of every infrared shell is continuous in the moving
parameter. This is the shell part of `lem:dressed-dispersion-family#fixed-spatial-continuity`
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_fixedShellSpatialContinuity
    (F : DressedDispersionFixedSpatialDCTData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    Continuous (fun y => dressedShellSpatialMatrixElement F y j flavor x) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hDCT : Filter.Tendsto
      (fun y : DressedDispersionParameter F.base.s0.1 F.bStar =>
        ∫ k : ℝ × ℝ, dressedShellCoefficientIntegrand F y j flavor x k
          ∂(volume.prod volume))
      (𝓝 y₀)
      (𝓝 (∫ k : ℝ × ℝ, dressedShellCoefficientIntegrand F y₀ j flavor x k
        ∂(volume.prod volume))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := F.shellEnvelope j flavor) (μ := volume.prod volume)
    · filter_upwards with y
      have hmeas : Measurable fun k : ℝ × ℝ =>
          dressedShellCoefficientIntegrand F y j flavor x k := by
        unfold dressedShellCoefficientIntegrand
        exact (F.shellMomentumContinuous y j flavor).measurable.mul
          (physicalMomentumCharacter_continuous x).measurable
      exact hmeas.aestronglyMeasurable
    · filter_upwards with y
      filter_upwards with k
      calc
        ‖dressedShellCoefficientIntegrand F y j flavor x k‖ =
            ‖shellMultiplier (F.shellData y) j flavor k‖ := by
              simp [dressedShellCoefficientIntegrand, physicalMomentumCharacter_norm]
        _ ≤ F.shellEnvelope j flavor k := F.shellEnvelope_spec y j flavor k
    · exact F.shellEnvelope_integrable j flavor
    · filter_upwards with k
      have hcont : Continuous fun y : DressedDispersionParameter F.base.s0.1 F.bStar =>
          dressedShellCoefficientIntegrand F y j flavor x k := by
        unfold dressedShellCoefficientIntegrand
        exact (F.shellParameterContinuous j flavor k).mul continuous_const
      exact hcont.continuousAt.tendsto
  change Filter.Tendsto
    (fun y : DressedDispersionParameter F.base.s0.1 F.bStar =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k : ℝ × ℝ, dressedShellCoefficientIntegrand F y j flavor x k
          ∂(volume.prod volume))
    (𝓝 y₀)
    (𝓝 ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ k : ℝ × ℝ, dressedShellCoefficientIntegrand F y₀ j flavor x k
        ∂(volume.prod volume)))
  exact hDCT.const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

/-- Conditional DCT helper: once the source envelopes and pointwise multiplier continuity have
been proved, every fixed spatial coefficient is continuous. This is not the graph-node theorem,
because those hypotheses are themselves conclusions of the source lemma. -/
theorem dressedDispersionFixedSpatialContinuity_ofDCTData
    (F : DressedDispersionFixedSpatialDCTData) (x : ℤ × ℤ) :
    Continuous (fun y => physicalFastSpatialMatrixElement F y x) ∧
      ∀ j flavor, Continuous (fun y => dressedShellSpatialMatrixElement F y j flavor x) := by
  refine ⟨dressedDispersionFamily_fastFixedSpatialContinuity F x, ?_⟩
  intro j flavor
  exact dressedDispersionFamily_fixedShellSpatialContinuity F j flavor x

end TiltedIsing.Impl.RG

/-!
## Conditional DCT helper

Verbatim Lean statement:

```lean
theorem dressedDispersionFixedSpatialContinuity_ofDCTData
    (F : DressedDispersionFixedSpatialDCTData) (x : ℤ × ℤ) :
    Continuous (fun y => physicalFastSpatialMatrixElement F y x) ∧
      ∀ j flavor, Continuous (fun y => dressedShellSpatialMatrixElement F y j flavor x)
```

* Conditional fixed-spatial DCT data: `F : DressedDispersionFixedSpatialDCTData`; each setup is generated by
  `dressedDispersionFamilySetup` from the common `base` setup by changing only `y`, and
  `chartValid` certifies the local chart at each parameter.
* Common smooth moving-fast multiplier and bound: `F.fastParameterContinuous`,
  `F.fastMomentumContinuous`, `F.fastUniformBound_spec`.
* Paired Fermi points and their adapted shell data: `F.shellData` and the compatibility fields
  `shellDispersion_eq`, `shellPoint_eq`, `shellDifferential_eq`.
* Common shell regularity/envelope for each fixed scale and flavor: `F.shellParameterContinuous`,
  `F.shellMomentumContinuous`, `F.shellEnvelope_integrable`, and `F.shellEnvelope_spec`.
* Every fixed spatial matrix element: `x : ℤ × ℤ`.
* Moving fast covariance coefficient: the first conjunct
  `Continuous (fun y => physicalFastSpatialMatrixElement F y x)`.
* Each fixed infrared shell `j` and flavor `ω`: `∀ j flavor` and
  `dressedShellSpatialMatrixElement F y j flavor x`.
* Continuity in the moving parameter: both `Continuous` conclusions.

The fast part uses dominated convergence on the momentum fundamental square with bound
`1_Q·F.fastUniformBound`. The shell part uses the common integrable majorant
`F.shellEnvelope j flavor` on `ℝ²`. These fields formalize the uniform moving-chart and shell
controls used in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`].
-/

