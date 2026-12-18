-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosSampling
public import TiltedIsing.Impl.Lozenge.TorusBounds
import TiltedIsing.Impl.Models.Basic

/-! # Exact physically rooted HMSOS law
Proposition 6.10 [`prop:history-rooting`], §6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter Topology MeasureTheory
noncomputable section
open scoped Classical BigOperators

/-- The physical partition is strictly positive, as well as summable,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosAtomPartition_pos (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    0 < physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
  obtain ⟨H,hH⟩ := TiltedIsing.hmsosHeights_nonempty n Θ₁ Θ₂
  have hh : H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂ := by
    rw [physicalHmsosRootedHeights_eq_frozen]
    exact hH
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2.le_tsum ⟨H,hh⟩
      (fun _ _ => (Real.exp_pos _).le))

/-- Every compatible matching has a nonempty complete fiber: its chosen
monotone reference is itself an exact preimage (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosCompleteFiberPartition_pos (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    0 < physicalHmsosCompleteFiberPartition β M := by
  let H : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2,by
      simpa only [physicalHmsosRootingClass_eq_periods] using
        (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1⟩
  exact (physicalHmsos_sectorFiber_mass β hβ (⟨M,⟨H,rfl⟩⟩ :
    RootingVolumeExactPreimageSum n Θ₁ Θ₂)).2.1

/-- The sector and conditional complete-fiber weights really are probability
laws, including every matching in the prescribed sector (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosSampling_normalized (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosSectorMass β M) = 1 ∧
    ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
        H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
        physicalHmsosCompleteFiberMass β ⟨M,H⟩) = 1 := by
  have hd : physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ ≠ 0 := by
    intro hz
    have hp := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.2
    have hpos := physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂
    rw [hz,mul_zero] at hp
    rw [hp] at hpos
    exact (lt_irrefl 0) hpos
  constructor
  · unfold physicalHmsosSectorMass
    rw [tsum_div_const,(physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂).2,
      div_self hd]
  · intro M
    unfold physicalHmsosCompleteFiberMass
    simp only [Sigma.fst,Sigma.snd]
    rw [tsum_div_const]
    exact div_self (physicalHmsosCompleteFiberPartition_pos β hβ M).ne'

/-- All clauses of the exact physical law, §6.2.3 [`sec:hmsos-rooting`]. The complete
fiber carriers use the unique volume-selected lift; `liftInvariant` proves
that changing that lift has no effect on any sampling observable. -/
structure PhysicalHmsosLawConclusion (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Prop where
  partitionSummable : Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂)
  partitionPositive : 0 < physicalHmsosAtomPartition β n Θ₁ Θ₂
  fiberPartitionsSummable : Summable
    (physicalHmsosCompleteFiberPartition β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
  partitionRatio : physicalHmsosAtomPartition β n Θ₁ Θ₂ =
    ((physicalHmsosVerticalVolumePeriod n : ℝ) /
      (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ)) *
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosCompleteFiberPartition β M
  samplingNormalized :
    (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosSectorMass β M) = 1 ∧
    ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
        H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
        physicalHmsosCompleteFiberMass β ⟨M,H⟩) = 1
  sectorFiber : ∀ p : RootingVolumeExactPreimageSum n Θ₁ Θ₂,
    physicalHmsosSectorMass β p.1 * physicalHmsosCompleteFiberMass β p =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 /
        physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂
  sampling : ∀ f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ,
    (∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) →
    physicalHmsosDiagonalRootExpectation β f = physicalHmsosExpectation β f
  liftInvariant : ∀ (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
    physicalHmsosRootAverage f (physicalHmsosRootOfHeight
      ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) =
    physicalHmsosRootAverage f (physicalHmsosRootOfHeight H)
  stationary : ∀ (z : ℤ × ℤ) (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ),
    physicalHmsosExpectation β (fun H => f (physicalHmsosReroot z H)) =
      physicalHmsosExpectation β f
  cutoff : ∀ C : PhysicalHmsosHeightCutoffs n Θ₁ Θ₂,
    Monotone (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) ∧
    Tendsto (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop
      (𝓝 (physicalHmsosAtomPartition β n Θ₁ Θ₂)) ∧
    (∀ k, physicalHmsosTV β n Θ₁ Θ₂ (C.sets k) =
      physicalHmsosOmittedMass β n Θ₁ Θ₂ (C.sets k)) ∧
    Tendsto (fun k => physicalHmsosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0)

/-- Proposition 6.10 [`prop:history-rooting`]: the exact physical Gibbs law, its rooting
multiplicity, complete-fiber sampling, lift independence, stationarity, and
exhausting-cutoff total-variation limit (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosLaw_node (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosLawConclusion β n Θ₁ Θ₂ := by
  obtain ⟨hLift,hSample,hStat⟩ := physicalHmsos_root_average β hβ n Θ₁ Θ₂
  obtain ⟨hSum,hFiber⟩ := physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂
  refine ⟨(physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2,
    physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂,hSum,?_,
    physicalHmsosSampling_normalized β hβ n Θ₁ Θ₂,
    fun p => (physicalHmsos_sectorFiber_mass β hβ p).2.2,
    fun f hf => (hSample f hf).2,hLift,hStat,
    physicalHmsos_cutoff_tv β hβ n Θ₁ Θ₂⟩
  rw [hFiber]
  exact (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.2

/-- `thm:history-rg-input#physical-law`, §6.2.3 [`sec:hmsos-rooting`], with the
compact-slope, inverse-temperature and volume quantifiers of §4 [`sec:model-grassmann`]. -/
theorem hmsosRgInput_physicalLaw
    (K : Set (ℝ × ℝ)) (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      N ≤ (n : ℕ) →
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      PhysicalHmsosLawConclusion β n Θ₁ Θ₂ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact ⟨1,fun n Θ₁ Θ₂ _ _ => physicalHmsosLaw_node β hβ n Θ₁ Θ₂⟩

/-! ## Statements — physical HMSOS law and RG physical-law clause

Lean statements and conclusion, verbatim:
```lean
structure PhysicalHmsosLawConclusion (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Prop where
  partitionSummable : Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂)
  partitionPositive : 0 < physicalHmsosAtomPartition β n Θ₁ Θ₂
  fiberPartitionsSummable : Summable
    (physicalHmsosCompleteFiberPartition β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
  partitionRatio : physicalHmsosAtomPartition β n Θ₁ Θ₂ =
    ((physicalHmsosVerticalVolumePeriod n : ℝ) /
      (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ)) *
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosCompleteFiberPartition β M
  samplingNormalized :
    (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosSectorMass β M) = 1 ∧
    ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
        H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
        physicalHmsosCompleteFiberMass β ⟨M,H⟩) = 1
  sectorFiber : ∀ p : RootingVolumeExactPreimageSum n Θ₁ Θ₂,
    physicalHmsosSectorMass β p.1 * physicalHmsosCompleteFiberMass β p =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 /
        physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂
  sampling : ∀ f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ,
    (∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) →
    physicalHmsosDiagonalRootExpectation β f = physicalHmsosExpectation β f
  liftInvariant : ∀ (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
    physicalHmsosRootAverage f (physicalHmsosRootOfHeight
      ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) =
    physicalHmsosRootAverage f (physicalHmsosRootOfHeight H)
  stationary : ∀ (z : ℤ × ℤ) (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ),
    physicalHmsosExpectation β (fun H => f (physicalHmsosReroot z H)) =
      physicalHmsosExpectation β f
  cutoff : ∀ C : PhysicalHmsosHeightCutoffs n Θ₁ Θ₂,
    Monotone (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) ∧
    Tendsto (fun k => physicalHmsosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop
      (𝓝 (physicalHmsosAtomPartition β n Θ₁ Θ₂)) ∧
    (∀ k, physicalHmsosTV β n Θ₁ Θ₂ (C.sets k) =
      physicalHmsosOmittedMass β n Θ₁ Θ₂ (C.sets k)) ∧
    Tendsto (fun k => physicalHmsosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0)

theorem physicalHmsosLaw_node (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosLawConclusion β n Θ₁ Θ₂

theorem hmsosRgInput_physicalLaw
    (K : Set (ℝ × ℝ)) (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      N ≤ (n : ℕ) →
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      PhysicalHmsosLawConclusion β n Θ₁ Θ₂
```
- Source Proposition 6.10 [`prop:history-rooting`], §6.2.3 [`sec:hmsos-rooting`]: `physicalHmsosLaw_node`.
- Source `thm:history-rg-input#physical-law`, §6.2.3 [`sec:hmsos-rooting`]: `hmsosRgInput_physicalLaw`, with compact positive slopes, sufficiently large β, then a volume threshold, then admissible periods. The underlying physical law holds for all positive β.
- Every β > 0: `β`, `hβ`; every integer winding sector: `n Θ₁ Θ₂`.
- Finite, nonzero physical partition: `partitionSummable`, `partitionPositive`.
- Finite sum of complete fibers and the exact n²/N₀ ratio: `fiberPartitionsSummable`, `partitionRatio`; the two periods unfold to `n²` and `n(n+Θ₁+Θ₂)`.
- Both sampling laws have total mass one: `samplingNormalized`; each matching has a strictly positive full-fiber normalizer.
- Choose matching with law ν, then its complete fiber with law π: `sectorFiber`, with the masses defined in `PhysicalHmsosSampling` from actual exact T₁-preimages.
- Independent uniform physical square, output H(x+Z)−H(Z): `sampling` via `physicalHmsosDiagonalRootExpectation` and `physicalHmsosRootAverage`.
- Independence of the reference lift: `liftInvariant` includes all diagonal translations (and in fact all common translations).
- Stationarity under all base translations: `stationary`.
- Every increasing finite exhausting height cutoff: `∀ C` in `cutoff`; its final clause is total-variation convergence to zero.
- No additional rationality, large-β, or large-volume hypothesis is used.
-/

end
end TiltedIsing.Impl.Transfer
