-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordSubwordMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberLowerMass

/-! # Absolute correction mass for every labelled subword of the cutoff-zero scalar -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- The outer correction envelope pays every nonempty native subword,
including coincident marks. The empty subword uses the spatial
section to pin the ordinary vacuum row at its first field. -/
theorem physicalT3_nativeUV_correctionSubwordMass_of_rawSectors
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (V : Finset Pt) {κ ρ s Ci Cg Cp H lo x A L : ℝ}
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (G : JetKernelTreeShellControl g κ s Ci Cg)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
      Cp * s^(1+(a.1.2.order+b.1.2.order)))
    (hp : 0 ≤ Cp) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cg ≤ ρ)
    (hB : ∀ w t n a z, ‖B (w.map (fun u => (u.1+selectedPatchFourierCoord t,u.2))) n a
      (fun i => z i+t)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ}, m ≤ 1 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    (hsmall : 2 * max (Cp/Cg) (Ci/Cg) * x < 1)
    (hU : ∀ w n a y, ‖U w n a y‖ ≤ ‖B w n a y‖)
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s) (e : SourceWord) :
    Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e i‖) := by
  by_cases he : e = []
  · subst e
    exact (vacuumPlanar_memberSpatialLower_summable_of_rawSectors g U B V hκ hH hlo G
      hpoint hp hρ hρg hB hSector hOrd hsmall (fun w _ n _ a y => hU w n a y)
      T hshape hsize).1
  · refine allWord_vacuumRows_summable_of_planarEnvelope hMass (U := vacuumPlanarSpatialRestrict V U)
      ?_ T e he
    intro w n a y
    unfold vacuumPlanarSpatialRestrict
    split
    · exact hU w n a y
    · simpa only [norm_zero] using norm_nonneg (B w n a y)

end TiltedIsing.Impl.RG.Packet3
