-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientEnergy
public import TiltedIsing.Impl.RG.CanonicalPhysicalCompletion

/-! # The intrinsic physical sampling sums and the RG gas
§6.2.3 [`sec:hmsos-rooting`]; §4.1.1 [`sec:canonical-extension`]. The equivalence retains every actual
height and preserves the physical Boltzmann weight before normalization. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical BigOperators

/-- The sorted, volume-selected reference used by the intrinsic matching
fiber, §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosMatchingReference {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : PeriodicFootprintReference n Θ₁ Θ₂ :=
  physicalHmsosReferenceOfHeight ⟨diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2,
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂).symm ▸
      (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1⟩

/-- The intrinsic complete-fiber partition is exactly the actual RG
quotient partition, not merely bounded by it (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosCompleteFiberPartition_eq_rgPartition
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) =
      CanonicalPeriodicGas.physicalPartition (physicalHmsosMatchingReference M) β := by
  let φ := physicalHmsosMatchingReference M
  let H₀ : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2,
      (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂).symm ▸
        (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1⟩
  have hs := (physicalHmsos_sectorFiber_mass β hβ
    (⟨M,⟨H₀,rfl⟩⟩ : RootingVolumeExactPreimageSum n Θ₁ Θ₂)).1
  trans ∑' H : PhysicalHmsosReferenceFiber φ,
    ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1)
  · apply ENNReal.ofReal_tsum_of_nonneg
    · intro H
      exact (Real.exp_pos _).le
    · exact hs
  calc
    _ = ∑' H : PhysicalHmsosReferenceFiber φ,
        ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight
          (physicalHmsosReferenceFiberEquiv φ H).1) := by
      apply tsum_congr
      intro H
      rw [physicalHmsosReferenceFiber_weight]
    _ = _ := (physicalHmsosReferenceFiberEquiv φ).tsum_eq
      (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight q.1))

/-- The complete physical normalizer is the hard-core gas sum with the
actual constrained activities, §6.2.3 [`sec:hmsos-rooting`]; §4.1.1 [`sec:canonical-extension`]. -/
theorem physicalHmsosCompleteFiberPartition_eq_rgGas
    (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) =
      CanonicalPeriodicGas.hmsosSupportGas (physicalHmsosMatchingReference M) β Set.univ := by
  rw [physicalHmsosCompleteFiberPartition_eq_rgPartition β hβ,
    CanonicalPeriodicGas.physicalPartition_eq_supportGas]

/-- The intrinsic matching-fiber partition is the RG interaction factor
of its actual reference matching, §6.2.3 [`sec:hmsos-rooting`]; §4.1.1 [`sec:canonical-extension`]. -/
theorem physicalHmsosCompleteFiberPartition_eq_canonicalCompletion
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (hβ : 0 < β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) =
      canonicalCompletion K hK β hR (physicalHmsosMatchingReference M).matching.descend := by
  rw [canonicalCompletion_eq_physicalPartition K hK hn hslope β hR hβ,
    physicalHmsosCompleteFiberPartition_eq_rgPartition β hβ]

/-- The intrinsic sector law ν and conditional fiber law π use precisely
the RG gas normalizers, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosSampling_eq_rgGas (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
    physicalHmsosSectorMass β p.1 =
      (CanonicalPeriodicGas.hmsosSupportGas (physicalHmsosMatchingReference p.1) β Set.univ).toReal /
        (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          (CanonicalPeriodicGas.hmsosSupportGas (physicalHmsosMatchingReference M) β Set.univ).toReal) ∧
    physicalHmsosCompleteFiberMass β p = physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 /
      (CanonicalPeriodicGas.hmsosSupportGas (physicalHmsosMatchingReference p.1) β Set.univ).toReal := by
  have he (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      (CanonicalPeriodicGas.hmsosSupportGas (physicalHmsosMatchingReference M) β Set.univ).toReal =
        physicalHmsosCompleteFiberPartition β M := by
    rw [← physicalHmsosCompleteFiberPartition_eq_rgGas β hβ,
      ENNReal.toReal_ofReal (physicalHmsosCompleteFiberPartition_pos β hβ M).le]
  simp_rw [he]
  rw [(physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂).2]
  exact ⟨rfl,rfl⟩

end
end TiltedIsing.Impl.Transfer
