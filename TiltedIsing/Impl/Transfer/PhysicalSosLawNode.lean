-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosSampling
public import TiltedIsing.Impl.Transfer.PhysicalSosPalmWeights
public import TiltedIsing.Impl.Transfer.PhysicalSosJointStationarity
public import TiltedIsing.Impl.Transfer.PhysicalSosCutoffTV

/-! # The physical SOS law and its diagonal root
Proposition 6.10 [`prop:history-rooting`].
All laws use actual excess Boltzmann weights on the unrestricted SOS carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter Topology MeasureTheory
noncomputable section
open scoped Classical BigOperators

/-- The four rooting ingredients hold for every unrestricted periodic SOS height. The matching partition ratio, root sampling, and Palm transfer
are independently proved in the imported modules. -/
theorem physicalSos_rootingTransfer (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalSosAtomWeight β n Θ₁ Θ₂) ∧
    (∀ (S : PhysicalSosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
      physicalHmsosTranslate v S.1 ∈ fGamma n Θ₁ Θ₂ ∧
      physicalSosT2Height (physicalHmsosTranslate v S.1) =
        physicalHmsosTranslate v (physicalSosT2Height S.1) ∧
      physicalSosFinalHeight (physicalHmsosTranslate v S.1) =
        physicalHmsosTranslate v (physicalSosFinalHeight S.1)) ∧
    (∀ S : PhysicalSosHeightClass n Θ₁ Θ₂,
      rootingVolume n S.1 = rootingVolume n (physicalSosT2Height S.1) ∧
      rootingVolume n (physicalSosT2Height S.1) = rootingVolume n (physicalSosFinalHeight S.1)) := by
  refine ⟨physicalSos_partition_summable β hβ n Θ₁ Θ₂, ?_, ?_⟩
  · intro S v
    exact ⟨physicalSosTranslate_mem n Θ₁ Θ₂ S.1 S.2 v,
      physicalSosSorting_translate n Θ₁ Θ₂ S.1 S.2 v⟩
  · intro S
    exact physicalSosSorting_volume n Θ₁ Θ₂ S.1 S.2

/-- The complete physical SOS law, matching-indexed ratio, uniform-root sampling,
joint stationarity, horizontal-face conditioning, and removal of exhausting
height cutoffs (Proposition 6.10 [`prop:history-rooting`]). -/
theorem physicalSosLaw_node (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalSosAtomWeight β n Θ₁ Θ₂) ∧
    IsProbabilityMeasure (physicalSosLaw β n Θ₁ Θ₂) ∧
    physicalSosAtomPartition β n Θ₁ Θ₂ =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M ∧
    (∀ f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ, (∃ B : ℝ, ∀ S, ‖f S‖ ≤ B) →
      Summable (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        PhysicalSosMatchingFiber n Θ₁ Θ₂ M) => physicalSosHeightWeight β p.2.1 *
          physicalSosRootAverage f (physicalSosRootOfHeight p.2.1)) ∧
      physicalSosDiagonalRootExpectation β f = physicalSosExpectation β f) ∧
    (∀ (z : ℤ × ℤ) (f : (Fin 3 → Fin 2 → (ℤ × ℤ) → ℤ) → ℝ),
      (∃ B : ℝ, ∀ g, ‖f g‖ ≤ B) →
      Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ => physicalSosAtomWeight β n Θ₁ Θ₂ S *
        f (physicalSosJointGradient S.1)) ∧
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
        f (fun j i x => physicalSosJointGradient S.1 j i (x+z))) /
        physicalSosAtomPartition β n Θ₁ Θ₂ =
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
        f (physicalSosJointGradient S.1)) / physicalSosAtomPartition β n Θ₁ Θ₂) ∧
    (physicalSosPalmProbability β n Θ₁ Θ₂ =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) ∧
      0 < physicalSosPalmProbability β n Θ₁ Θ₂) ∧
    (∀ f : PhysicalSosPalmSection n Θ₁ Θ₂ → ℝ,
      physicalSosPalmRestrictedExpectation β f / physicalSosPalmProbability β n Θ₁ Θ₂ =
        (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
          f (physicalSosPalmCommonRoot S)) / physicalSosAtomPartition β n Θ₁ Θ₂) ∧
    (∀ C : PhysicalSosHeightCutoffs n Θ₁ Θ₂,
      Monotone (fun k => physicalSosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) ∧
      Tendsto (fun k => physicalSosCutoffPartition β n Θ₁ Θ₂ (C.sets k)) atTop
        (𝓝 (physicalSosAtomPartition β n Θ₁ Θ₂)) ∧
      (∀ k, physicalSosTV β n Θ₁ Θ₂ (C.sets k) = physicalSosOmittedMass β n Θ₁ Θ₂ (C.sets k)) ∧
      Tendsto (fun k => physicalSosTV β n Θ₁ Θ₂ (C.sets k)) atTop (𝓝 0)) := by
  exact ⟨physicalSos_partition_summable β hβ n Θ₁ Θ₂,
    physicalSosLaw_isProbabilityMeasure β hβ n Θ₁ Θ₂,
    (physicalSos_partition_ratio β hβ n Θ₁ Θ₂).2.2,
    fun f hf => physicalSos_sampling β hβ n Θ₁ Θ₂ f hf,
    fun z f hf => physicalSos_jointGradient_stationary β hβ n Θ₁ Θ₂ z f hf,
    physicalSosPalm_probability β hβ n Θ₁ Θ₂,
    physicalSosPalm_identification β hβ n Θ₁ Θ₂,
    physicalSos_cutoff_tv β hβ n Θ₁ Θ₂⟩

end
end TiltedIsing.Impl.Transfer
