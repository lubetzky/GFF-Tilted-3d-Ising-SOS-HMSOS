-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgReconstructionWitness
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitComponentWitness
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedTail
import TiltedIsing.Impl.Hmsos.ConditionalLocalityPlanarKernelIdentification
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods

/-! # Interacting witness tails in the physical reference sector

Eq. (5.64) [`eq:interacting-witness-exponential`]; §6.3.1 [`sec:hmsos-reconstruction`]. The RG tail applies to the
physical bad-reconstruction event by the exact-sector comparison.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Hmsos
open scoped Classical ENNReal
noncomputable section

local instance hmsosPhysicalWitnessTailReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤

/-- Exponential reconstruction-witness estimate on the physical HMSOS
reference sector, uniformly on compact positive slope sets. -/
def HmsosPhysicalReferenceWitnessTail : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β, ∃ N : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+),
        N ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
          hmsosPhysicalReferenceWitnessProbability β hR x s ≤
            C * Real.exp (-c * max (s : ℝ) (historyBudget β))

/-- The source interacting-witness estimate bounds the physical
bad-reconstruction witness probability at every triangle. The period
threshold absorbs the compact-slope systole bound. -/
theorem hmsosPhysicalReferenceWitnessTail_of_interactingWitnessTail
    (htail : InteractingWitnessTailStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β, ∃ N : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+),
        N ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
          hmsosPhysicalReferenceWitnessProbability β hR x s ≤
            C * Real.exp (-c * max (s : ℝ) (historyBudget β)) := by
  obtain ⟨C,c,hC,hc,ht⟩ := hmsosInteractingWitnessTail_of_statement htail K hK
  obtain ⟨cW,hcW,hw⟩ := hmsosPhysicalReconstructionWitnessProbability_le_coefficientRg K hK
  obtain ⟨d,hd,hsys⟩ := hmsosConditionalLocality_systoleLowerBound K hK
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [ht,hw] with β ⟨hβ,N,hN⟩ ⟨hR,hW⟩
  refine ⟨hR, max (max N 1000) ⌈historyRadius β / (cW * d)⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn hsl x s hs
  have hn₀ := (le_max_left (max N 1000) _).trans hn
  have hn₁ : N ≤ (n : ℕ) := (le_max_left _ _).trans hn₀
  have hn₂ : 1000 ≤ (n : ℕ) := (le_max_right _ _).trans hn₀
  have hr : historyRadius β / (cW * d) ≤ (n : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right (max N 1000) _).trans hn
  have hsyst : historyRadius β ≤ cW * flatTorusSystole n Θ₁ Θ₂ := by
    calc
      historyRadius β ≤ (n : ℝ) * (cW*d) := (div_le_iff₀ (mul_pos hcW hd)).mp hr
      _ = cW * (d * (n : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsys n Θ₁ Θ₂ hsl) hcW.le
  obtain ⟨T,hT,hscale,hL⟩ := hmsosRgTori_contains_diagonal K (n,Θ₁,Θ₂) ⟨hn₂,hsl⟩
  let p := hmsosRgShapePeriods T hT
  have hp : p = (n, Θ₁, Θ₂) :=
    hmsosRgShapePeriods_eq_of_scale_lattice K T hT n Θ₁ Θ₂ hscale hL
  have hphys : ∀ y : QuotientHexVertex (diagonalLattice p.1 p.2.1 p.2.2),
      hmsosPhysicalReferenceWitnessProbability β hR y s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) := by
    intro y
    let e := rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT)
    have hsyst' : historyRadius β ≤ cW * flatTorusSystole p.1 p.2.1 p.2.2 := by
      rw [hp]
      exact hsyst
    have hcompare := hW hβ T hT (e.symm y) s hsyst'
    change hmsosPhysicalReferenceWitnessProbability β hR (e (e.symm y)) s ≤
      interactingWitnessSectorProbability
        ((hmsosRgAdmissible K hK).torusCoefficient β () T hT)
        (physicalTorusOrientationCounts p.1 p.2.1 p.2.2)
        (hmsosRgSixClassWitnessFamily K hK β T hT) (e.symm y) s at hcompare
    have hcounts :=
      congrArg (fun t : ℕ+ × ℕ+ × ℕ+ => physicalTorusOrientationCounts t.1 t.2.1 t.2.2) hp
    rw [e.apply_symm_apply, hcounts] at hcompare
    exact hcompare.trans (hN n Θ₁ Θ₂ hn₁ hsl T hT hscale hL (e.symm y) s hs)
  have hphys' := congrArg (fun q : ℕ+ × ℕ+ × ℕ+ =>
    ∀ y : QuotientHexVertex (diagonalLattice q.1 q.2.1 q.2.2),
      hmsosPhysicalReferenceWitnessProbability β hR y s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β))) hp
  exact (hphys' ▸ hphys) x

/-- The physical reference marginal, with the canonical matching lift and
the normalized complete-fiber weights, §6.2.3 [`sec:hmsos-rooting`]. -/
def hmsosPhysicalFootprintReferenceMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (PeriodicFootprintReference n Θ₁ Θ₂) :=
  Measure.sum fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
    ENNReal.ofReal (physicalHmsosSectorMass β M) •
      Measure.dirac (physicalHmsosMatchingReference M)

/-- Summing the complete-fiber partitions normalizes the reference marginal. -/
theorem hmsosPhysicalFootprintReferenceMeasure_probability
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂) := by
  obtain ⟨hs,hZ⟩ := physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂
  have hpos := physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂
  constructor
  rw [hmsosPhysicalFootprintReferenceMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    physicalHmsosSectorMass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun M => div_nonneg
    (physicalHmsosCompleteFiberPartition_pos β hβ M).le hpos.le) (hs.div_const _),
    tsum_div_const, hZ, div_self hpos.ne', ENNReal.ofReal_one]

/-- The physical marginal has precisely the reference-only witness
probability obtained by exact-sector reindexing. -/
theorem hmsosPhysicalFootprintReferenceMeasure_apply_witness
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) (hR : 2 ≤ historyRadius β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂
      (hmsosReconstructionWitnessEvent β hR x s)).toReal =
      hmsosPhysicalReferenceWitnessProbability β hR x s := by
  let E := hmsosReconstructionWitnessEvent β hR x s
  have hE : MeasurableSet E := trivial
  let w (M : RootingVolumeTorusTiling n Θ₁ Θ₂) := physicalHmsosSectorMass β M
  let u (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    w M * interactingWitnessIndicator (physicalHmsosMatchingReference M ∈ E)
  have hw : Summable w :=
    (physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂).1.div_const _
  have hw₀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : 0 ≤ w M :=
    div_nonneg (physicalHmsosCompleteFiberPartition_pos β hβ M).le
      (physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂).le
  have hu₀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : 0 ≤ u M := by
    by_cases h : physicalHmsosMatchingReference M ∈ E <;>
      simp [u, interactingWitnessIndicator, h, hw₀]
  have hu : Summable u := hw.of_nonneg_of_le hu₀ (fun M => by
    by_cases h : physicalHmsosMatchingReference M ∈ E <;>
      simp [u, interactingWitnessIndicator, h, hw₀])
  rw [hmsosPhysicalFootprintReferenceMeasure, Measure.sum_apply _ hE]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
  have hterm (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      ENNReal.ofReal (w M) * E.indicator 1 (physicalHmsosMatchingReference M) =
        ENNReal.ofReal (u M) := by
    by_cases h : physicalHmsosMatchingReference M ∈ E <;>
      simp [u, Set.indicator, interactingWitnessIndicator, h]
  change (∑' M, ENNReal.ofReal (w M) * E.indicator 1 (physicalHmsosMatchingReference M)).toReal = _
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hu₀ hu, ENNReal.toReal_ofReal (tsum_nonneg hu₀)]
  rfl

/-- The physical triangle average has an exponential tail at real
thresholds. At thresholds at least two, rounding the witness size down
costs at most a factor two in the decay rate, §6.3.1 [`sec:hmsos-reconstruction`]. -/
theorem hmsosPhysicalWitnessAlpha_of_referenceWitnessTail
    (htail : HmsosPhysicalReferenceWitnessTail)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β, ∃ N : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+),
        N ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ s : ℝ, 2 ≤ s →
          hmsosWitnessAlpha β hR (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂) s ≤
            C * Real.exp (-c * s) := by
  obtain ⟨C,c,hC,hc,h⟩ := htail K hK
  refine ⟨C,c/2,hC,by positivity,?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with β ⟨hR,N,hN⟩ hβ
  refine ⟨hR,N,fun n Θ₁ Θ₂ hn hsl s hs => ?_⟩
  let m := ⌊s⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ s by linarith))
  have hms : (m : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hsm : s / 2 ≤ (m : ℝ) := by
    have h := Nat.lt_floor_add_one s
    change s < (m : ℝ) + 1 at h
    linarith
  haveI := hmsosPhysicalFootprintReferenceMeasure_probability β hβ n Θ₁ Θ₂
  apply hmsosWitnessAlpha_le_of_triangle_bound
  intro x
  calc
    _ ≤ (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂
        (hmsosReconstructionWitnessEvent β hR x m)).toReal :=
      ENNReal.toReal_mono
        (measure_ne_top _ _)
        (measure_mono (hmsosReconstructionWitnessEvent_antitone β hR x hms))
    _ = _ := hmsosPhysicalFootprintReferenceMeasure_apply_witness β hβ n Θ₁ Θ₂ hR x m
    _ ≤ C * Real.exp (-c * max (m : ℝ) (historyBudget β)) := hN n Θ₁ Θ₂ hn hsl x m hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hmax := hsm.trans (le_max_left (m : ℝ) (historyBudget β))
      nlinarith [mul_le_mul_of_nonneg_left hmax hc.le])) hC.le

end
end TiltedIsing.Impl.Transfer
end
