-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleyn
public import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
public import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-! # The moving source carrier for arbitrary liquid Kasteleyn weights

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The source family is built over the original
operator; the equal-weight non-vacuity example is not used as a substitute.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- Complex momentum coordinates of the original paired roots. -/
noncomputable def kasteleynFamilyPoint (w : LiquidHoneycombWeights) (i : Fin 2) : ℂ :=
  physicalPlaneToComplex (if i = 0 then liquidRootPlus w else liquidRootMinus w)

/-- The bare liquid roots remain separated from every period translate. -/
theorem kasteleynFamilyPoint_separation (w : LiquidHoneycombWeights) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℤ,
      δ ≤ momentumNorm (Complex.equivRealProd
        (kasteleynFamilyPoint w 0-kasteleynFamilyPoint w 1) -
          (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) := by
  let θ := liquidRootAngle₁ w
  have ht := (liquidRootAngles_mem_Ioo w).1
  refine ⟨min (2*θ) (2*(Real.pi-θ)), lt_min (by dsimp [θ]; linarith [ht.1, ht.2]) (by dsimp [θ]; linarith [ht.1, ht.2]), ?_⟩
  intro m n
  have hcoord : |2*θ-2*Real.pi*(m:ℝ)| ≤ momentumNorm
      (Complex.equivRealProd (kasteleynFamilyPoint w 0-kasteleynFamilyPoint w 1) -
        (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) := by
    apply le_trans _ (momentumProductNorm_le _)
    rw [Prod.norm_def]
    apply le_max_of_le_left
    simp [kasteleynFamilyPoint, physicalPlaneToComplex, liquidRootPlus,
      liquidRootMinus, Complex.equivRealProd, θ, two_mul, Real.norm_eq_abs]
  apply le_trans _ hcoord
  rcases le_or_gt m 0 with hm | hm
  · have hm' : (m:ℝ) ≤ 0 := by exact_mod_cast hm
    have ha := le_abs_self (2*θ-2*Real.pi*(m:ℝ))
    have hh := min_le_left (2*θ) (2*(Real.pi-θ))
    nlinarith [Real.pi_pos]
  · have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have ha := neg_le_abs (2*θ-2*Real.pi*(m:ℝ))
    have hh := min_le_right (2*θ) (2*(Real.pi-θ))
    nlinarith [Real.pi_pos]

/-- Paired chart data with the standard radial Gevrey cutoff. -/
noncomputable def kasteleynFamilyChart (w : LiquidHoneycombWeights) :
    DressedDispersionFamilyChartData where
  D := kasteleynBareDispersion w
  p := kasteleynFamilyPoint w
  simpleZero := by
    intro i
    apply kasteleynBareDispersion_simpleZero
    fin_cases i <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
  minus_eq_neg_plus := by
    apply Complex.ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex,
      liquidRootPlus, liquidRootMinus]
  separation := kasteleynFamilyPoint_separation w
  chi := honeycombShellCutoff
  chi_radial := honeycombShellCutoff_radial
  chi_one := honeycombShellCutoff_one
  chi_zero := honeycombShellCutoff_zero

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

private theorem momentumTorusDistance_le_ordinary (q p : ℝ × ℝ) :
    momentumTorusDistance q p ≤ momentumNorm (q - p) := by
  unfold momentumTorusDistance
  apply csInf_le
  · exact ⟨0, by rintro r ⟨m, n, rfl⟩; exact momentumNorm_nonneg _⟩
  · refine ⟨0, 0, ?_⟩
    congr 1
    ext <;> simp

private theorem kasteleynCompactAwayBound (w : LiquidHoneycombWeights) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ momentumSquare,
      ρ ≤ momentumTorusDistance k (liquidRootPlus w) →
      ρ ≤ momentumTorusDistance k (liquidRootMinus w) →
      c ≤ ‖kasteleynSymbol w k‖ := by
  let A : Set (ℝ × ℝ) := momentumSquare ∩ {k |
    ρ ≤ momentumNorm (k - liquidRootPlus w) ∧
      ρ ≤ momentumNorm (k - liquidRootMinus w)}
  have hsq : IsCompact momentumSquare := by
    dsimp [momentumSquare]
    exact isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed {k : ℝ × ℝ |
      ρ ≤ momentumNorm (k - liquidRootPlus w) ∧
        ρ ≤ momentumNorm (k - liquidRootMinus w)} := by
    have hcont : Continuous (fun k : ℝ × ℝ =>
        momentumNorm (k - liquidRootPlus w)) := by fun_prop [momentumNorm]
    have hcont' : Continuous (fun k : ℝ × ℝ =>
        momentumNorm (k - liquidRootMinus w)) := by fun_prop [momentumNorm]
    exact (isClosed_Ici.preimage hcont).inter (isClosed_Ici.preimage hcont')
  have hA : IsCompact A := by
    dsimp [A]
    exact hsq.inter_right hclosed
  have hnorm : Continuous (fun k : ℝ × ℝ => ‖kasteleynSymbol w k‖) := by
    exact (kasteleynSymbol_isGevreyTwo w).1.continuous.norm
  have hpos : ∀ k : ℝ × ℝ, k ∈ A → 0 < ‖kasteleynSymbol w k‖ := by
    intro k hk
    have hk' : k ∈ momentumSquare ∧
        (ρ ≤ momentumNorm (k - liquidRootPlus w) ∧
          ρ ≤ momentumNorm (k - liquidRootMinus w)) := by
      simpa [A] using hk
    have hzero : kasteleynSymbol w k ≠ 0 := by
      intro hzero
      have hroot := (kasteleynSymbol_zero_iff_liquidRoots w k hk'.1).mp
        hzero
      rcases hroot with hroot | hroot
      · have hkp : k = liquidRootPlus w := hroot
        have hnorm0 : momentumNorm (k - liquidRootPlus w) = 0 := by
          simp [hkp, momentumNorm]
        have hρle : ρ ≤ 0 := by simpa [hnorm0] using hk'.2.1
        exact (not_le_of_gt hρ) hρle
      · have hkp : k = liquidRootMinus w := hroot
        have hnorm0 : momentumNorm (k - liquidRootMinus w) = 0 := by
          simp [hkp, momentumNorm]
        have hρle : ρ ≤ 0 := by simpa [hnorm0] using hk'.2.2
        exact (not_le_of_gt hρ) hρle
    exact norm_pos_iff.mpr hzero
  obtain ⟨c, hc, hbound⟩ := hA.exists_forall_le' hnorm.continuousOn hpos
  refine ⟨c, hc, ?_⟩
  intro k hk h0 h1
  have h0' : ρ ≤ momentumNorm (k - liquidRootPlus w) :=
    le_trans h0 (momentumTorusDistance_le_ordinary k (liquidRootPlus w))
  have h1' : ρ ≤ momentumNorm (k - liquidRootMinus w) :=
    le_trans h1 (momentumTorusDistance_le_ordinary k (liquidRootMinus w))
  exact hbound k ⟨hk, h0', h1'⟩

private theorem kasteleynSymbol_zero_iff_periodic_roots (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    kasteleynSymbol w k = 0 ↔
      (∃ m n : ℤ, k = liquidRootPlus w + sourcePeriod m n) ∨
      (∃ m n : ℤ, k = liquidRootMinus w + sourcePeriod m n) := by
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
  have hperiod : kasteleynSymbol w (q + sourcePeriod m n) = kasteleynSymbol w q :=
    kasteleynBareDispersion_periodic w q m n
  constructor
  · intro hk
    have hqzero : kasteleynSymbol w q = 0 := by
      rw [hrec'] at hk
      rw [hperiod] at hk
      exact hk
    have hroot := (kasteleynSymbol_zero_iff_liquidRoots w q
      (physicalCenteredPoint_mem_momentumSquare k)).mp
        hqzero
    rcases hroot with hroot | hroot
    · left
      exact ⟨m, n, by rw [hrec', hroot]⟩
    · right
      exact ⟨m, n, by rw [hrec', hroot]⟩
  · rintro (⟨a, b, hk⟩ | ⟨a, b, hk⟩)
    · rw [hk]
      exact (kasteleynBareDispersion_periodic w (liquidRootPlus w) a b).trans
        (kasteleynSymbol_liquidRootPlus_zero w)
    · rw [hk]
      exact (kasteleynBareDispersion_periodic w (liquidRootMinus w) a b).trans
        (kasteleynSymbol_liquidRootMinus_zero w)

/-- All bare source hypotheses for the original liquid operator. -/
noncomputable def kasteleynDressedDispersionSourceData (w : LiquidHoneycombWeights) :
    DressedDispersionSourceData where
  chart := kasteleynFamilyChart w
  bareMomentumPeriodicity := by
    intro k m n
    simpa [kasteleynFamilyChart, kasteleynBareDispersion, physicalPlaneToComplex, kasteleynSymbol]
      using kasteleynBareDispersion_periodic w k m n
  bareMomentumConjugation := by
    intro k
    have hExp (x : ℝ) : Complex.exp (-(Complex.I * (x : ℂ))) =
        star (Complex.exp (Complex.I * (x : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    simp [kasteleynFamilyChart, kasteleynBareDispersion, physicalPlaneToComplex,
      kasteleynSymbol, hExp]
  bareMomentumGevreyTwo := by
    simpa [kasteleynFamilyChart, kasteleynBareDispersion, physicalPlaneToComplex]
      using kasteleynSymbol_isGevreyTwo w
  bareMomentumZeros := by
    intro k
    simpa [kasteleynFamilyChart, kasteleynFamilyPoint, kasteleynBareDispersion,
      physicalPlaneToComplex, Complex.equivRealProd, sourcePeriod]
      using kasteleynSymbol_zero_iff_periodic_roots w k
  bareMomentumOffZeroLowerBound := by
    intro ρ hρ
    obtain ⟨c, hc, hbound⟩ := kasteleynCompactAwayBound w ρ hρ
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
    have h0' : ρ ≤ momentumTorusDistance k (liquidRootPlus w) := by
      simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd] using h0
    have h1' : ρ ≤ momentumTorusDistance k (liquidRootMinus w) := by
      simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd] using h1
    have hq0 : ρ ≤ momentumTorusDistance q (liquidRootPlus w) := by
      rw [hrec'] at h0'
      rw [momentumTorusDistance_period_left q _ m n] at h0'
      exact h0'
    have hq1 : ρ ≤ momentumTorusDistance q (liquidRootMinus w) := by
      rw [hrec'] at h1'
      rw [momentumTorusDistance_period_left q _ m n] at h1'
      exact h1'
    have hqbound := hbound q (physicalCenteredPoint_mem_momentumSquare k) hq0 hq1
    have hsymbol : kasteleynSymbol w k = kasteleynSymbol w q := by
      rw [hrec']
      exact kasteleynBareDispersion_periodic w q m n
    have hboundK : c ≤ ‖kasteleynSymbol w k‖ := by
      rw [hsymbol]
      exact hqbound
    simpa [kasteleynFamilyChart, kasteleynBareDispersion, physicalPlaneToComplex] using hboundK
  cutoffGevreyTwo := honeycombShellCutoff_gevreyTwo
  cutoffEven := honeycombShellCutoff_even
  cutoffAntitone := honeycombShellCutoff_antitone

/-- The original liquid operator's source data with its default admissible witness. Statements
uniform in the weights quantify over witnesses of `kasteleynDressedDispersionSourceData w`
instead. -/
noncomputable def kasteleynDressedDispersionSource (w : LiquidHoneycombWeights) :
    DressedSourceWitnessedData :=
  (kasteleynDressedDispersionSourceData w).withDefaultWitness

/-- The witnessed Kasteleyn source with an arbitrary admissible witness. -/
noncomputable def kasteleynDressedDispersionSourceWith (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w)) :
    DressedSourceWitnessedData :=
  { toDressedDispersionSourceData := kasteleynDressedDispersionSourceData w, witness := W }

@[simp] theorem kasteleynDressedDispersionSource_toData (w : LiquidHoneycombWeights) :
    (kasteleynDressedDispersionSource w).toDressedDispersionSourceData =
      kasteleynDressedDispersionSourceData w := rfl

@[simp] theorem kasteleynDressedDispersionSourceWith_toData (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w)) :
    (kasteleynDressedDispersionSourceWith w W).toDressedDispersionSourceData =
      kasteleynDressedDispersionSourceData w := rfl

end TiltedIsing.Impl.RG
