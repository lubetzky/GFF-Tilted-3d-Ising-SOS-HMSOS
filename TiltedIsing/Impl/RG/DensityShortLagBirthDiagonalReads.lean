-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthPassiveContact

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Both diagonal reads use the same normalized sampled marginal of the
signed native receiving shell. -/
theorem shortLag_nativeBirth_diagonal_reads_of_signedUntrimmed
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℂ) (i : Fin 2) (e : Fin 3) (k n : ℕ) (hk : 0 < k)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (K N : JetKernel (physicalNativeShellChart A).shell.p) {κ ρ σ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let D := physicalNativeShellChart A
    let j := k+n
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) k n).2
    let V := nativePositionPlaneBirthTrack D g w k seed n
    let deg := nativePositionMarkedUntrimmedDegree L
    let M := nativePositionMarkedUntrimmedRows L D g j V
    let X := B.withTranslatedDiagonalBirth k e i
    let ζ := 1 + (X.history (j+1)).2
    let U := fun l => sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
    1 + B.outgoing j = nativeDivisor D g (j+1) → nativeDivisor D g (j+1) ≠ 0 → ζ ≠ 0 →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖U [(0,e)] z.1 z.2.1 z.2.2‖) →
    (∀ f a x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] f a x) (K.value f a x)) →
    (∀ v : Fin 2, K.symbol 1 (jetQuadraticLabels v) 0 =
      ((N.smul (-1)).normalize ζ).symbol 1 (jetQuadraticLabels v) 0) →
    PlaneLeafSymbolInv D deg (nativePositionMarkedUntrimmedColors L)
      (nativePositionMarkedUntrimmedDirections L) (markedPush deg M) j
      (fun m => (packet7C3SeedPhysicalFactor D m : ℂ)) N →
    (∀ v : Fin 2, v ≠ i → nativePositionPlaneMarkedTaylorContact L D g j V
      (nativePositionLocalPairColors (decide
        (packet7C3Chirality (referenceLatticeOrientedFlavor D v) = 1))) = 0) →
    Tendsto (fun L : ℝ => nativeBirthColumn D g w L j k) atTop
      (𝓝 (nativePositionPlaneMarkedTaylorContact L D g j V
        (nativePositionLocalPairColors (decide (w = 1))) /
        nativeSourceUnitAtomAmplitude D g (j+1) - if n = 0 then nativeCarry D k g else 0)) →
    ∀ v : Fin 2, Tendsto (fun L : ℝ => if v = i then nativeBirthColumn D g w L j k else 0)
      atTop (𝓝 (B.unitMatrix j k (0,e) (v,v) (i,i))) := by
  intro D j w L V deg M X ζ U hOut hDiv hζ hDisc hMarg hSymbol hInv hPassive hLimit v
  by_cases h : v = i
  · subst v
    have hActive : Tendsto (fun l : ℝ => nativeBirthColumn D g w l j k)
        atTop (𝓝 (B.unitMatrix j k (0,e) (i,i) (i,i))) :=
      shortLag_nativeBirth_tendsto_unitMatrix_of_matchedMarginal A B g i e k n hk seed
        hOut hDiv hζ K N (κ := κ) (ρ := ρ) (s := σ)
        hκ hρ hσ hDisc hMarg (hSymbol i) hInv hLimit
    simpa only [ite_true] using hActive
  · have hZero : B.unitMatrix j k (0,e) (v,v) (i,i) = 0 :=
      shortLag_unitMatrix_oppositeDiagonal_eq_zero_of_passiveContact
        A B g i v h e k n hk seed hζ K N (κ := κ) (ρ := ρ) (s := σ)
        hκ hρ hσ hDisc hMarg (hSymbol v) hInv (hPassive v h)
    rw [hZero]
    simpa only [if_neg h] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
