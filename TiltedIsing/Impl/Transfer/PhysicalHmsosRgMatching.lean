-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosRgSampling

/-! # The physical sector uses the very same RG matchings and factors
§6.2.3 [`sec:hmsos-rooting`], and §4.1.1 [`sec:canonical-extension`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical BigOperators

/-- The face-based reference matching equals the matching reconstructed
from the same sorted physical height (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosReferenceOfHeight_matching {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    (physicalHmsosReferenceOfHeight H).matching =
      rootingT1PeriodicMatching n Θ₁ Θ₂ H.1
        (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2) := by
  let φ := physicalHmsosReferenceOfHeight H
  let S := surfacePlaquetteImage φ.spin
  have hS : IsPerfectHoneycombMatching S :=
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  apply Subtype.ext
  funext v
  change φ.orientation v = edgeOrientation v (surfaceMate S hS v)
  rw [surfaceMate_orientation]
  let q := φ.faceAt v
  have hq : surfacePlaquetteEdge φ.spin q ∈ S ∧
      (v = (surfacePlaquetteEdge φ.spin q).1 ∨ v = (surfacePlaquetteEdge φ.spin q).2) :=
    ⟨⟨q,rfl⟩,φ.faceAt_incident v⟩
  have he : surfaceEdgeAt S hS v = surfacePlaquetteEdge φ.spin q :=
    ((Classical.choose_spec (hS.2 v)).2 _ hq).symm
  rw [he]
  exact (φ.orientation_of_face q v hq.2).trans (plaquetteEdge_orientation q.val.1 q.val.2).symm

/-- The reference used by an intrinsic fiber descends to its original
physical-sector matching, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosMatchingReference_descend {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (physicalHmsosMatchingReference M).matching.descend = M.1 := by
  rw [physicalHmsosMatchingReference,physicalHmsosReferenceOfHeight_matching]
  change rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) _ = M.1
  exact (rooting_volume_charge_and_bijection n Θ₁ Θ₂).2.2.1 M.1 M.2 |>.2.2

/-- Exact intrinsic/RG fiber normalization on the original matching `M`,
§6.2.3 [`sec:hmsos-rooting`]; §4.1.1 [`sec:canonical-extension`]. -/
theorem physicalHmsosCompleteFiberPartition_eq_rgFactor
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (hβ : 0 < β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) =
      canonicalCompletion K hK β hR M.1 := by
  simpa only [physicalHmsosMatchingReference_descend] using
    physicalHmsosCompleteFiberPartition_eq_canonicalCompletion K hK hn hslope β hR hβ M

/-- The intrinsic sector law ν and complete-fiber law π are the RG laws
with factor `F_{β,Γ}(M)` on the same physical-sector matching,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosSampling_eq_rgFactor
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (hβ : 0 < β)
    (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
    physicalHmsosSectorMass β p.1 = (canonicalCompletion K hK β hR p.1.1).toReal /
      (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, (canonicalCompletion K hK β hR M.1).toReal) ∧
    physicalHmsosCompleteFiberMass β p = physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 /
      (canonicalCompletion K hK β hR p.1.1).toReal := by
  have he (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      (canonicalCompletion K hK β hR M.1).toReal = physicalHmsosCompleteFiberPartition β M := by
    rw [← physicalHmsosCompleteFiberPartition_eq_rgFactor K hK hn hslope β hR hβ M,
      ENNReal.toReal_ofReal (physicalHmsosCompleteFiberPartition_pos β hβ M).le]
  simp_rw [he]
  rw [(physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂).2]
  exact ⟨rfl,rfl⟩

end
end TiltedIsing.Impl.Transfer
