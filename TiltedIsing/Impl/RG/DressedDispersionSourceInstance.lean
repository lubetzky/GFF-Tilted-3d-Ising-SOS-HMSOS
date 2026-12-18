-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
public import TiltedIsing.Impl.RG.HoneycombDispersionSetupInstance
public import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-! # A nonvacuous source family for the dressed-dispersion theorem

This module instantiates the source-only carrier and its fixed-spatial continuity theorem with
the equal-weight honeycomb symbol. The off-zero bound is proved on a compact fundamental square
and extended to the universal cover using integer periodicity (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

private noncomputable def sourcePeriod (m n : ℤ) : ℝ × ℝ :=
  (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))

private theorem momentumTorusDistance_period_left (q p : ℝ × ℝ) (m n : ℤ) :
    momentumTorusDistance (q + sourcePeriod m n) p = momentumTorusDistance q p := by
  unfold momentumTorusDistance
  congr 1
  ext r
  change (∃ a b : ℤ, r = momentumNorm
      ((q + sourcePeriod m n).1 - p.1 - 2 * Real.pi * (a : ℝ),
       (q + sourcePeriod m n).2 - p.2 - 2 * Real.pi * (b : ℝ))) ↔
    (∃ a b : ℤ, r = momentumNorm
      (q.1 - p.1 - 2 * Real.pi * (a : ℝ),
       q.2 - p.2 - 2 * Real.pi * (b : ℝ)))
  constructor
  · rintro ⟨a, b, hr⟩
    refine ⟨a - m, b - n, ?_⟩
    rw [hr]
    have hcoord :
        ((q + sourcePeriod m n).1 - p.1 - 2 * Real.pi * (a : ℝ),
          (q + sourcePeriod m n).2 - p.2 - 2 * Real.pi * (b : ℝ)) =
        (q.1 - p.1 - 2 * Real.pi * ((a - m : ℤ) : ℝ),
          q.2 - p.2 - 2 * Real.pi * ((b - n : ℤ) : ℝ)) := by
      ext <;> simp [sourcePeriod, Int.cast_sub] <;> ring
    exact congrArg momentumNorm hcoord
  · rintro ⟨a, b, hr⟩
    refine ⟨a + m, b + n, ?_⟩
    rw [hr]
    have hcoord :
        (q.1 - p.1 - 2 * Real.pi * (a : ℝ),
          q.2 - p.2 - 2 * Real.pi * (b : ℝ)) =
        ((q + sourcePeriod m n).1 - p.1 - 2 * Real.pi * ((a + m : ℤ) : ℝ),
          (q + sourcePeriod m n).2 - p.2 - 2 * Real.pi * ((b + n : ℤ) : ℝ)) := by
      ext <;> simp [sourcePeriod, Int.cast_add] <;> ring
    exact congrArg momentumNorm hcoord

private theorem centeredCoordinate_bounds (x : ℝ) :
    -Real.pi ≤ x - 2 * Real.pi * (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) ∧
      x - 2 * Real.pi * (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) ≤ Real.pi := by
  let u : ℝ := (x + Real.pi) / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hfloor : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hnext : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  have hlow : 2 * Real.pi * (⌊u⌋ : ℝ) ≤ x + Real.pi := by
    calc
      2 * Real.pi * (⌊u⌋ : ℝ) ≤ 2 * Real.pi * u :=
        mul_le_mul_of_nonneg_left hfloor (le_of_lt hp)
      _ = x + Real.pi := by dsimp [u]; field_simp
  have hup : x + Real.pi < 2 * Real.pi * ((⌊u⌋ : ℝ) + 1) := by
    calc
      x + Real.pi = 2 * Real.pi * u := by dsimp [u]; field_simp
      _ < 2 * Real.pi * ((⌊u⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left hnext hp
  constructor
  · push_cast at hlow ⊢
    nlinarith
  · push_cast at hup ⊢
    nlinarith

private theorem physicalCenteredPoint_mem_momentumSquare (k : ℝ × ℝ) :
    physicalTorusChartDifference k (0, 0) ∈ momentumSquare := by
  change (-Real.pi ≤ (physicalTorusChartDifference k (0, 0)).1 ∧
      (physicalTorusChartDifference k (0, 0)).1 ≤ Real.pi) ∧
    (-Real.pi ≤ (physicalTorusChartDifference k (0, 0)).2 ∧
      (physicalTorusChartDifference k (0, 0)).2 ≤ Real.pi)
  constructor
  · simpa [physicalTorusChartDifference] using centeredCoordinate_bounds k.1
  · simpa [physicalTorusChartDifference] using centeredCoordinate_bounds k.2

private theorem honeycombShellSymbol_eq_kasteleyn (k : ℝ × ℝ) :
    honeycombShellSymbol k = kasteleynSymbol honeycombUnitWeights k := by
  simp [honeycombShellSymbol, kasteleynSymbol, honeycombUnitWeights]

private theorem honeycombUnitRoots :
    honeycombShellPoint 0 = liquidRootPlus honeycombUnitWeights ∧
      honeycombShellPoint 1 = liquidRootMinus honeycombUnitWeights := by
  have hzero0 : kasteleynSymbol honeycombUnitWeights (honeycombShellPoint 0) = 0 := by
    rw [← honeycombShellSymbol_eq_kasteleyn]
    exact honeycombShellSymbol_zero 0
  have hzero1 : kasteleynSymbol honeycombUnitWeights (honeycombShellPoint 1) = 0 := by
    rw [← honeycombShellSymbol_eq_kasteleyn]
    exact honeycombShellSymbol_zero 1
  have hsq0 : honeycombShellPoint 0 ∈ momentumSquare := by
    simp [momentumSquare, honeycombShellPoint]
    constructor <;> constructor <;> nlinarith [Real.pi_pos]
  have hsq1 : honeycombShellPoint 1 ∈ momentumSquare := by
    simp [momentumSquare, honeycombShellPoint]
    constructor <;> constructor <;> nlinarith [Real.pi_pos]
  have hr0 := (kasteleynSymbol_zero_iff_liquidRoots honeycombUnitWeights
    (honeycombShellPoint 0) hsq0).mp hzero0
  have hr1 := (kasteleynSymbol_zero_iff_liquidRoots honeycombUnitWeights
    (honeycombShellPoint 1) hsq1).mp hzero1
  have hangle := liquidRootAngles_mem_Ioo honeycombUnitWeights
  constructor
  · rcases hr0 with h | h
    · exact h
    · exfalso
      have hfirst := congrArg Prod.fst h
      simp [honeycombShellPoint, liquidRootMinus] at hfirst
      linarith [hangle.1.1, Real.pi_pos]
  · rcases hr1 with h | h
    · exfalso
      have hfirst := congrArg Prod.fst h
      simp [honeycombShellPoint, liquidRootPlus] at hfirst
      linarith [hangle.1.1, Real.pi_pos]
    · exact h

private theorem momentumTorusDistance_le_ordinary (q p : ℝ × ℝ) :
    momentumTorusDistance q p ≤ momentumNorm (q - p) := by
  unfold momentumTorusDistance
  apply csInf_le
  · exact ⟨0, by rintro r ⟨m, n, rfl⟩; exact momentumNorm_nonneg _⟩
  · refine ⟨0, 0, ?_⟩
    congr 1
    ext <;> simp

private theorem honeycombCompactAwayBound (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ momentumSquare,
      ρ ≤ momentumTorusDistance k (honeycombShellPoint 0) →
      ρ ≤ momentumTorusDistance k (honeycombShellPoint 1) →
      c ≤ ‖honeycombShellSymbol k‖ := by
  let A : Set (ℝ × ℝ) := momentumSquare ∩ {k |
    ρ ≤ momentumNorm (k - honeycombShellPoint 0) ∧
      ρ ≤ momentumNorm (k - honeycombShellPoint 1)}
  have hsq : IsCompact momentumSquare := by
    dsimp [momentumSquare]
    exact isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed {k : ℝ × ℝ |
      ρ ≤ momentumNorm (k - honeycombShellPoint 0) ∧
        ρ ≤ momentumNorm (k - honeycombShellPoint 1)} := by
    have hcont : Continuous (fun k : ℝ × ℝ =>
        momentumNorm (k - honeycombShellPoint 0)) := by fun_prop [momentumNorm]
    have hcont' : Continuous (fun k : ℝ × ℝ =>
        momentumNorm (k - honeycombShellPoint 1)) := by fun_prop [momentumNorm]
    exact (isClosed_Ici.preimage hcont).inter (isClosed_Ici.preimage hcont')
  have hA : IsCompact A := by
    dsimp [A]
    exact hsq.inter_right hclosed
  have hnorm : Continuous (fun k : ℝ × ℝ => ‖honeycombShellSymbol k‖) := by
    fun_prop [honeycombShellSymbol]
  have hpos : ∀ k : ℝ × ℝ, k ∈ A → 0 < ‖honeycombShellSymbol k‖ := by
    intro k hk
    have hk' : k ∈ momentumSquare ∧
        (ρ ≤ momentumNorm (k - honeycombShellPoint 0) ∧
          ρ ≤ momentumNorm (k - honeycombShellPoint 1)) := by
      simpa [A] using hk
    have hzero : honeycombShellSymbol k ≠ 0 := by
      intro hzero
      have hroot := (kasteleynSymbol_zero_iff_liquidRoots honeycombUnitWeights k hk'.1).mp
        (by rw [← honeycombShellSymbol_eq_kasteleyn]; exact hzero)
      rcases hroot with hroot | hroot
      · have hkp : k = honeycombShellPoint 0 := by
          calc
            k = liquidRootPlus honeycombUnitWeights := hroot
            _ = honeycombShellPoint 0 := honeycombUnitRoots.1.symm
        have hnorm0 : momentumNorm (k - honeycombShellPoint 0) = 0 := by
          simp [hkp, momentumNorm]
        have hρle : ρ ≤ 0 := by simpa [hnorm0] using hk'.2.1
        exact (not_le_of_gt hρ) hρle
      · have hkp : k = honeycombShellPoint 1 := by
          calc
            k = liquidRootMinus honeycombUnitWeights := hroot
            _ = honeycombShellPoint 1 := honeycombUnitRoots.2.symm
        have hnorm0 : momentumNorm (k - honeycombShellPoint 1) = 0 := by
          simp [hkp, momentumNorm]
        have hρle : ρ ≤ 0 := by simpa [hnorm0] using hk'.2.2
        exact (not_le_of_gt hρ) hρle
    exact norm_pos_iff.mpr hzero
  obtain ⟨c, hc, hbound⟩ := hA.exists_forall_le' hnorm.continuousOn hpos
  refine ⟨c, hc, ?_⟩
  intro k hk h0 h1
  have h0' : ρ ≤ momentumNorm (k - honeycombShellPoint 0) :=
    le_trans h0 (momentumTorusDistance_le_ordinary k (honeycombShellPoint 0))
  have h1' : ρ ≤ momentumNorm (k - honeycombShellPoint 1) :=
    le_trans h1 (momentumTorusDistance_le_ordinary k (honeycombShellPoint 1))
  exact hbound k ⟨hk, h0', h1'⟩

private theorem honeycombShellSymbol_zero_iff_periodic_roots (k : ℝ × ℝ) :
    honeycombShellSymbol k = 0 ↔
      (∃ m n : ℤ, k = honeycombShellPoint 0 + sourcePeriod m n) ∨
      (∃ m n : ℤ, k = honeycombShellPoint 1 + sourcePeriod m n) := by
  let q := physicalTorusChartDifference k (0, 0)
  obtain ⟨m, n, hrec⟩ := physicalTorusChartDifference_reconstruct_shell k (0, 0)
  have hrec0 : k = physicalTorusChartDifference k (0, 0) +
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    calc
      k = (0, 0) + physicalTorusChartDifference k (0, 0) +
          (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := hrec
      _ = physicalTorusChartDifference k (0, 0) +
          (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
        ext <;> simp
  have hrec' : k = q + sourcePeriod m n := by
    simpa [q, sourcePeriod] using hrec0
  have hperiod : honeycombShellSymbol (q + sourcePeriod m n) = honeycombShellSymbol q :=
    honeycombShellSymbol_periodic q m n
  constructor
  · intro hk
    have hqzero : honeycombShellSymbol q = 0 := by
      rw [hrec'] at hk
      rw [hperiod] at hk
      exact hk
    have hroot := (kasteleynSymbol_zero_iff_liquidRoots honeycombUnitWeights q
      (physicalCenteredPoint_mem_momentumSquare k)).mp
        (by rw [← honeycombShellSymbol_eq_kasteleyn]; exact hqzero)
    rcases hroot with hroot | hroot
    · left
      exact ⟨m, n, by rw [hrec', hroot, honeycombUnitRoots.1.symm]⟩
    · right
      exact ⟨m, n, by rw [hrec', hroot, honeycombUnitRoots.2.symm]⟩
  · rintro (⟨a, b, hk⟩ | ⟨a, b, hk⟩)
    · rw [hk]
      exact (honeycombShellSymbol_periodic (honeycombShellPoint 0) a b).trans
        (honeycombShellSymbol_zero 0)
    · rw [hk]
      exact (honeycombShellSymbol_periodic (honeycombShellPoint 1) a b).trans
        (honeycombShellSymbol_zero 1)

/-- The equal-weight honeycomb symbol and its radial cutoff satisfy the bare source-family
hypotheses. Its zero exclusion is a genuine lower bound for every positive torus neighborhood
radius, as required by the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]. -/
noncomputable def honeycombDressedDispersionSourceData : DressedDispersionSourceData where
  chart := hcFamily
  bareMomentumPeriodicity := by
    intro k m n
    have hper : honeycombShellSymbol
        (k.1 + 2 * Real.pi * (m : ℝ), k.2 + 2 * Real.pi * (n : ℝ)) =
          honeycombShellSymbol k := by
      have hpair : k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) =
          (k.1 + 2 * Real.pi * (m : ℝ), k.2 + 2 * Real.pi * (n : ℝ)) := by
        ext <;> rfl
      rw [← hpair]
      exact honeycombShellSymbol_periodic k m n
    simpa [hcFamily, hcMu, physicalPlaneToComplex] using hper
  bareMomentumConjugation := by
    intro k
    change hcMu.μ (physicalPlaneToComplex (-k)) = star (hcMu.μ (physicalPlaneToComplex k))
    have hExp (x : ℝ) : Complex.exp (-(Complex.I * (x : ℂ))) =
        star (Complex.exp (Complex.I * (x : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    simp [hcFamily, hcMu, physicalPlaneToComplex, honeycombShellSymbol, hExp]
  bareMomentumGevreyTwo := by
    simpa [hcFamily, hcMu, physicalPlaneToComplex] using honeycombShellSymbol_gevreyTwo
  bareMomentumZeros := by
    intro k
    simpa [hcFamily, hcMu, physicalPlaneToComplex, hcPt, Complex.equivRealProd,
      sourcePeriod] using honeycombShellSymbol_zero_iff_periodic_roots k
  bareMomentumOffZeroLowerBound := by
    intro ρ hρ
    obtain ⟨c, hc, hbound⟩ := honeycombCompactAwayBound ρ hρ
    refine ⟨c, hc, ?_⟩
    intro k h0 h1
    let q := physicalTorusChartDifference k (0, 0)
    obtain ⟨m, n, hrec⟩ := physicalTorusChartDifference_reconstruct_shell k (0, 0)
    have hrec0 : k = physicalTorusChartDifference k (0, 0) +
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
      calc
        k = (0, 0) + physicalTorusChartDifference k (0, 0) +
            (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := hrec
        _ = physicalTorusChartDifference k (0, 0) +
            (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
          ext <;> simp
    have hrec' : k = q + sourcePeriod m n := by
      simpa [q, sourcePeriod] using hrec0
    have h0' : ρ ≤ momentumTorusDistance k (honeycombShellPoint 0) := by
      simpa [hcFamily, hcPt, Complex.equivRealProd] using h0
    have h1' : ρ ≤ momentumTorusDistance k (honeycombShellPoint 1) := by
      simpa [hcFamily, hcPt, Complex.equivRealProd] using h1
    have hq0 : ρ ≤ momentumTorusDistance q (honeycombShellPoint 0) := by
      rw [hrec'] at h0'
      rw [momentumTorusDistance_period_left q _ m n] at h0'
      exact h0'
    have hq1 : ρ ≤ momentumTorusDistance q (honeycombShellPoint 1) := by
      rw [hrec'] at h1'
      rw [momentumTorusDistance_period_left q _ m n] at h1'
      exact h1'
    have hqbound := hbound q (physicalCenteredPoint_mem_momentumSquare k) hq0 hq1
    have hsymbol : honeycombShellSymbol k = honeycombShellSymbol q := by
      rw [hrec']
      exact honeycombShellSymbol_periodic q m n
    have hboundK : c ≤ ‖honeycombShellSymbol k‖ := by
      rw [hsymbol]
      exact hqbound
    simpa [hcFamily, hcMu, physicalPlaneToComplex] using hboundK
  cutoffGevreyTwo := by
    simpa [hcFamily] using honeycombShellCutoff_gevreyTwo
  cutoffEven := by
    intro q
    exact honeycombShellCutoff_even q
  cutoffAntitone := by
    intro q r h
    exact honeycombShellCutoff_antitone q r h

/-- The concrete honeycomb source with its default admissible witness. -/
noncomputable def honeycombDressedDispersionSource : DressedSourceWitnessedData :=
  honeycombDressedDispersionSourceData.withDefaultWitness

/-- A fast-scale parameter family over the concrete honeycomb source. -/
noncomputable def honeycombDressedDispersionFastFamily : DressedDispersionSourceFastFamily where
  source := honeycombDressedDispersionSource
  s₀ := ⟨dressedSourceFastScale honeycombDressedDispersionSource,
    (dressedSourceFastScale_spec honeycombDressedDispersionSource).1⟩
  bStar := dressedSourceFastScale honeycombDressedDispersionSource
  bStar_pos := (dressedSourceFastScale_spec honeycombDressedDispersionSource).1
  s₀_small := le_rfl
  bStar_small := le_rfl

/-- The selected physical parameter ball is nonempty; its center is the zero parameter. -/
theorem honeycombDressedDispersionParameter_nonempty :
    Nonempty (DressedSourceParameter
      honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar) := by
  refine ⟨⟨(0, (0, 0)), ?_⟩⟩
  simp [physicalChartParameterNorm]
  have hb : 0 < honeycombDressedDispersionFastFamily.toSmall.bStar := by
    change 0 < honeycombDressedDispersionFastFamily.bStar
    exact honeycombDressedDispersionFastFamily.bStar_pos
  have hs : 0 < honeycombDressedDispersionFastFamily.toSmall.s₀.1 := by
    change 0 < honeycombDressedDispersionFastFamily.s₀.1
    exact honeycombDressedDispersionFastFamily.s₀.property
  exact le_of_lt (mul_pos hb hs)

/-- The source-only fixed-spatial continuity result holds for an actual honeycomb symbol and
its adapted shell covariances. -/
theorem honeycombDressedDispersion_fixedSpatialContinuity (x : ℤ × ℤ) :
    Continuous (fun y : DressedSourceParameter
        honeycombDressedDispersionFastFamily.toSmall.s₀.1
        honeycombDressedDispersionFastFamily.toSmall.bStar =>
      dressedSourceFastSpatialMatrixElement honeycombDressedDispersionFastFamily y x) ∧
      ∀ j flavor, Continuous (fun y : DressedSourceParameter
          honeycombDressedDispersionFastFamily.toSmall.s₀.1
          honeycombDressedDispersionFastFamily.toSmall.bStar =>
        dressedSourceAdaptedShellSpatialCoefficient
          honeycombDressedDispersionFastFamily.toSmall y j flavor x) := by
  exact dressedDispersionFamily_fixedSpatialContinuity honeycombDressedDispersionFastFamily x

/-!
## Concrete honeycomb instance of
`lem:dressed-dispersion-family#fixed-spatial-continuity`

Verbatim Lean statement:

```lean
theorem honeycombDressedDispersion_fixedSpatialContinuity (x : ℤ × ℤ) :
    Continuous (fun y : DressedSourceParameter
        honeycombDressedDispersionFastFamily.toSmall.s₀.1
        honeycombDressedDispersionFastFamily.toSmall.bStar =>
      dressedSourceFastSpatialMatrixElement honeycombDressedDispersionFastFamily y x) ∧
      ∀ j flavor, Continuous (fun y : DressedSourceParameter
          honeycombDressedDispersionFastFamily.toSmall.s₀.1
          honeycombDressedDispersionFastFamily.toSmall.bStar =>
        dressedSourceAdaptedShellSpatialCoefficient
          honeycombDressedDispersionFastFamily.toSmall y j flavor x)
```

* Fixed lattice displacement: `x : ℤ × ℤ`.
* Moving parameter over the selected chart ball: each `y` quantifier uses the subtype in both
  continuity conclusions; the ball is nonempty by
  `honeycombDressedDispersionParameter_nonempty`.
* Fast covariance coefficient and continuity: the first conjunct, inherited from the proved
  source-only node.
* Every shell scale and flavor: `∀ j flavor` in the second conjunct.
* Adapted shell covariance coefficient: `dressedSourceAdaptedShellSpatialCoefficient`, built
  from the cutoff `χ(A_y q/s_j)` in `adaptedShellData`.
* Source hypotheses: the equal-weight honeycomb symbol, its integer periodicity, exact paired
  zero set, real reflection, global Gevrey-two bound, and radial Gevrey cutoff are fields of
  `honeycombDressedDispersionSource`; its off-zero bound is proved for every positive torus
  neighborhood radius.
-/

end TiltedIsing.Impl.RG
