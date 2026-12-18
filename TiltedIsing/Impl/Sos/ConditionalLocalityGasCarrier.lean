-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.DecoratedOverlapFamily
public import TiltedIsing.Impl.Sos.PeriodicHistoryDecoratedCollections
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness
public import TiltedIsing.Impl.Sos.OverlapGasLaws
public import TiltedIsing.Impl.Sos.RestrictedHistoryKernel

/-! # Complete SOS components on the overlap-switching carrier
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The full types are complete connected histories,
and their weights are their physical Boltzmann weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance localityGasTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The unrestricted periodic surface carrier is countable: it is the
union of its finite height-slab carriers, with no repeated counting. -/
theorem sosLocality_periodicSurface_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PeriodicTorusSurface n Θ₁ Θ₂) := by
  have hh : (⋃ M : ℕ, TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M).Countable :=
    Set.countable_iUnion fun M => (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).countable
  have he : (⋃ M : ℕ, TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) =
      {σ | ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M} := by ext σ; simp
  rw [he] at hh
  exact hh.to_subtype

/-- A complete two-stage history is determined by its final surface,
so the actual full-type space, including all cutoffs removed, is countable. -/
theorem sosLocality_history_countable {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    Countable (twoStepHistory n Θ₁ Θ₂ φ hφ) := by
  letI := sosLocality_periodicSurface_countable n Θ₁ Θ₂
  let f := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ =>
    (⟨h.finalSurface,h.finalPeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
  apply Function.Injective.countable (f := f)
  intro h k he
  have hs : h.finalSurface = k.finalSurface := congrArg Subtype.val he
  have hH : h.intermediate = k.intermediate := by
    rw [← h.innerTetris,← k.innerTetris,hs]
  exact sosSmallLocality_history_eq_of_surfaces_eq h k hH hs

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

/-- The actual complete connected histories carried by each enlarged pattern. -/
abbrev SosOverlapComponentAt (P : Finset (PeriodicTile n Θ₁ Θ₂)) :=
  SosPeriodicContributingHistory B φ hφ P

/-- Full component types keep all outer and inner defects, both stage
references and the exact enlarged pattern. -/
abbrev SosOverlapComponent := DecoratedOverlapType (SosOverlapComponentAt B φ hφ)

def sosOverlapGasCarrier : Overlap.GasTypeCarrier :=
  decoratedOverlapCarrier (SosOverlapComponentAt B φ hφ)

/-- Every type in the gas has an actual nonempty pattern. -/
theorem sosOverlapComponent_pattern_nonempty (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (h : SosOverlapComponentAt B φ hφ P) : P.Nonempty := by
  have hc := sosEnlargedSummand_pattern_connected B h.1 P h.2
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨v⟩ := hc.nonempty
  have hv := v.property
  simp [he,periodicPatternSupport] at hv

/-- Exact full-history / overlap-gas equivalence, before normalization.
This uses the actual complete-history insertion and deletion equivalence. -/
def sosHistory_overlapGasEquiv : twoStepHistory n Θ₁ Θ₂ φ hφ ≃
    Overlap.TypeGas.Family (sosOverlapGasCarrier B φ hφ) :=
  (sosHistory_decoratedCollectionEquiv B).trans
    (decoratedOverlapFamilyEquiv (SosOverlapComponentAt B φ hφ)
      (sosOverlapComponent_pattern_nonempty B φ hφ))

/-- Physical activity of one full component, with all decorations retained. -/
def sosOverlapGasActivity (d : SosOverlapComponent B φ hφ) : NNReal :=
  ⟨Real.exp (-β * d.2.1.excess),Real.exp_nonneg _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Complete physical Boltzmann weights become precisely the full-type
product activities, before thin/fat labels or internal histories are summed. -/
theorem sosHistory_overlapGasEquiv_weight (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ENNReal.ofReal (Real.exp (-β * h.excess)) =
      Overlap.TypeGas.familyWeight (sosOverlapGasCarrier B φ hφ)
        (sosOverlapGasActivity B φ hφ) (sosHistory_overlapGasEquiv B φ hφ h) := by
  rw [sosHistory_decoratedCollectionEquiv_weight B h]
  unfold sosHistory_overlapGasEquiv
  change _ = ∏ d ∈ (decoratedOverlapFamily (SosOverlapComponentAt B φ hφ)
    (sosHistory_decoratedCollectionEquiv B h)).1, (sosOverlapGasActivity B φ hφ d : ENNReal)
  rw [decoratedOverlapFamily_weight]
  apply Finset.prod_congr rfl
  intro P hP
  simp only [sosOverlapGasActivity,ENNReal.ofReal,Real.toNNReal_of_nonneg (Real.exp_nonneg _)]
  rfl

/-- The unrestricted allowed-family carrier adds only a trivial predicate. -/
def sosOverlapFullAllowedEquiv :
    Overlap.TypeGas.Family (sosOverlapGasCarrier B φ hφ) ≃
      Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ where
  toFun F := ⟨F,by simp⟩
  invFun F := F.1
  left_inv F := rfl
  right_inv F := by rfl

/-- Exact identification with the complete allowed gas, before normalization. -/
def sosHistory_overlapFullEquiv : twoStepHistory n Θ₁ Θ₂ φ hφ ≃
    Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ :=
  (sosHistory_overlapGasEquiv B φ hφ).trans (sosOverlapFullAllowedEquiv B φ hφ)

/-- The gas normalizer is the complete physical history partition, not
an assumed or independently assigned scalar normalizer. -/
theorem sosOverlapGas_partition_eq :
    Overlap.TypeGas.partition (G := sosOverlapGasCarrier B φ hφ)
      (sosOverlapGasActivity B φ hφ) Set.univ =
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess)) := by
  unfold Overlap.TypeGas.partition
  rw [← (sosHistory_overlapFullEquiv B φ hφ).tsum_eq]
  apply tsum_congr
  intro h
  exact (sosHistory_overlapGasEquiv_weight B φ hφ h).symm

/-- The full physical SOS overlap gas is normalizable in the proved
pressure regime; no finiteness premise is added to the source law. -/
theorem sosOverlapFullLaw (hβ : sosKernelTemperatureThreshold ≤ β) :
    Overlap.TypeGas.Law (G := sosOverlapGasCarrier B φ hφ)
      (sosOverlapGasActivity B φ hφ) Set.univ := by
  refine ⟨?_⟩
  rw [sosOverlapGas_partition_eq]
  letI : Fintype (PeriodicTile n Θ₁ Θ₂) := Fintype.ofFinite _
  have hh := (sosWindowHistoryWeight_normalizable (φ := φ) (hφ := hφ) hβ B Finset.univ).2
  simpa only [sosWindowHistoryWeight,SosHistoryInWindow,Finset.coe_univ,
    Set.subset_univ,if_pos] using hh

/-- Every restriction of the allowed full types is normalizable, with
the same component activities and no additional analytical hypothesis. -/
theorem sosOverlapRestrictedLaw (hβ : sosKernelTemperatureThreshold ≤ β)
    (L : Set (SosOverlapComponent B φ hφ)) :
    Overlap.TypeGas.Law (G := sosOverlapGasCarrier B φ hφ)
      (sosOverlapGasActivity B φ hφ) L := by
  let f : Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) L →
      Overlap.TypeGas.GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) Set.univ :=
    fun F => ⟨F.1,by simp⟩
  have hi : Function.Injective f := by
    intro F H he
    exact Subtype.ext (congrArg (fun X : Overlap.TypeGas.GasAllowedFamily
      (G := sosOverlapGasCarrier B φ hφ) Set.univ => X.1) he)
  have hle := ENNReal.tsum_comp_le_tsum_of_injective hi
    (fun F => Overlap.TypeGas.familyWeight (sosOverlapGasCarrier B φ hφ)
      (sosOverlapGasActivity B φ hφ) F.1)
  exact ⟨ne_of_lt (hle.trans_lt (lt_top_iff_ne_top.mpr (sosOverlapFullLaw B φ hφ hβ).partition_ne_top))⟩

end
end TiltedIsing.Impl.Sos
end
