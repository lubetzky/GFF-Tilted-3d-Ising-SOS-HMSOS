-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthLeaf
public import TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import TiltedIsing.Impl.RG.JetKernelClassOperations

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At a positive birth the translated marginal and the unsigned native
carry use the same local kernel with the sign of the lattice field order. -/
theorem shortLag_birthReceivingSeed
    (A : AdaptedInfraredCutoffData) (X : Item5PrimitivePrefix (physicalKernelChart A false))
    (hz : (X.history 0).2 = 0) (g : ℂ) (i : Fin 2) (e : Fin 3) {k : ℕ} (hk : 0 < k)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hdiv : nativeDivisor (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalNativeShellChart A
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) k 0).2
    let U := nativePositionPlaneBirthTrack D g w k seed 0
    let deg := nativePositionMarkedUntrimmedDegree L
    let J := (jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1).smul (-1)
    (∀ n a x, HasSum (fun t : Pt => (X.withTranslatedDiagonalBirth k e i).sourcePrepared
        k [(selectedPatchFourierCoord t,e)] n a x) ((J.smul (-1)).value n a x)) ∧
      PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
        (fun l => markedPush deg (nativePositionMarkedUntrimmedRows L D g k U) (.inl l)) k
        (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) J := by
  intro D w L U deg J
  refine ⟨?_, ?_⟩
  · intro n a x
    simp only [J, JetKernel.smul, neg_one_mul, neg_neg]
    exact X.withTranslatedDiagonalBirth_hasSum_zeroTransfer hz hk e i n a x
  · let Q := jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1
    let V : NativePositionWords L := fun m l => if m = 0 then U m l else -U m l
    let M (l : (nativePositionPlaneBirthLabels (decide (w = 1)) k 0).1 1) :
        VectorMeasure ((Fin (L.degree 1 l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
      markedPush deg (nativePositionMarkedUntrimmedRows L D g k U) (.inl l)
    have hM (l : _) :
        markedPush deg (nativePositionMarkedUntrimmedRows L D g k V) (.inl l) = (-1 : ℂ) • M l := by
      change (((nativeDivisor D g k)⁻¹ ^ (2/2 : ℕ)) •
          (if (1 : Fin 2) = 0 then U 1 l else -U 1 l)).map (fermionRestrict 2 1) = _
      change _ = (-1 : ℂ) • (((nativeDivisor D g k)⁻¹ ^ (2/2 : ℕ)) • U 1 l).map (fermionRestrict 2 1)
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), smul_neg, ← neg_one_smul ℂ]
      exact VectorMeasure.map_smul (-1 : ℂ)
    have hInv := shortLag_unitBirth_receivingCarryInv D g k i seed hdiv
    change PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
      (fun l => markedPush deg (nativePositionMarkedUntrimmedRows L D g k V) (.inl l)) k
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) Q at hInv
    simp only [hM] at hInv
    intro n β p hp hc
    rw [JetKernel.symbol_smul]
    refine ((hInv n β p hp hc).mul_left (-1)).congr_fun fun l => ?_
    letI : IsFiniteMeasure (M l).variation := complexMeasure_isFiniteMeasure_variation _
    have hTerm := planeLabelTerm_smul_label D (L.degree 1) (L.colors 1) (L.directions 1)
      M (fun _ => (-1 : ℂ)) (n+2) l β p
    let c := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    change c * planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1) M (n+2) l β p =
      -1 * (c * planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
        (fun l => (-1 : ℂ) • M l) (n+2) l β p)
    rw [hTerm]
    ring

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
