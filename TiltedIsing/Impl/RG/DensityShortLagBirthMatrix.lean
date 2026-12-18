-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthVolume
public import TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

/-! # The diagonal Item 5 read of a matched native birth symbol -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The signed marginal identifies the same-flavour unit entry with the
native birth limit, including the outgoing normalization of the direct
carry at lag zero. -/
theorem shortLag_nativeBirth_tendsto_unitMatrix_of_matchedMarginal
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℂ) (i : Fin 2) (e : Fin 3) (k n : ℕ) (hk : 0 < k)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    let D := physicalNativeShellChart A
    let j := k+n
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) k n).2
    let V := nativePositionPlaneBirthTrack D g w k seed n
    let deg := nativePositionMarkedUntrimmedDegree L
    let M := nativePositionMarkedUntrimmedRows L D g j V
    let X := B.withTranslatedDiagonalBirth k e i
    let ζ := 1 + (X.history (j+1)).2
    let U := sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)])
    1 + B.outgoing j = nativeDivisor D g (j+1) → nativeDivisor D g (j+1) ≠ 0 → ζ ≠ 0 →
    ∀ (K J : JetKernel D.shell.p) {κ ρ s : ℝ}, 0 ≤ κ → 0 < ρ → 0 < s →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      (∀ f a x, HasSum (fun t : Pt => sourceRGRawNormalize ζ
        (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) f a x)
        (K.value f a x)) →
      K.symbol 1 (jetQuadraticLabels i) 0 =
        ((J.smul (-1)).normalize ζ).symbol 1 (jetQuadraticLabels i) 0 →
      PlaneLeafSymbolInv D deg (nativePositionMarkedUntrimmedColors L)
        (nativePositionMarkedUntrimmedDirections L) (markedPush deg M) j
        (fun m => (packet7C3SeedPhysicalFactor D m : ℂ)) J →
      Tendsto (fun L : ℝ => nativeBirthColumn D g w L j k) atTop
        (𝓝 (nativePositionPlaneMarkedTaylorContact L D g j V
            (nativePositionLocalPairColors (decide (w = 1))) /
          nativeSourceUnitAtomAmplitude D g (j+1) - if n = 0 then nativeCarry D k g else 0)) →
      Tendsto (fun L : ℝ => nativeBirthColumn D g w L j k) atTop
        (𝓝 (B.unitMatrix j k (0,e) (i,i) (i,i))) := by
  intro D j w L V deg M X ζ U hOut hDiv hζ K J κ ρ s hκ hρ hs hDisc hMarg hSymbol hInv hLimit
  have h := X.zeroTransfer_untrimmed_diagonal_symbol j e i K
    (B.withTranslatedDiagonalBirth_sourcePrepared_covariant k e i j) hκ hρ hs hDisc
    (fun m x => hMarg 2 (fun l => ((jetQuadraticLabels i) l, m l)) x)
  change K.symbol 1 (jetQuadraticLabels i) 0 = ζ⁻¹ * X.bilinearRead j (0,e) i i at h
  rw [hSymbol, JetKernel.symbol_normalize, JetKernel.symbol_smul] at h
  rw [show (1+1)/2 = (1 : ℕ) by decide, pow_one] at h
  have hRead : X.bilinearRead j (0,e) i i = -(J.symbol 1 (jetQuadraticLabels i) 0) := by
    simpa only [neg_one_mul] using (mul_left_cancel₀ (inv_ne_zero hζ) h).symm
  have hj : j = k ↔ n = 0 := by dsimp [j]; omega
  have hCarry : X.sourceCarry j (0,e) i i = if n = 0 then 1 else 0 := by
    have hj₀ : j ≠ 0 := by dsimp [j]; omega
    simp [X, sourceCarry, withTranslatedDiagonalBirth, hj₀, hj]
  have hUnit := B.withTranslatedDiagonalBirth_bilinearIncrement hk j (0,e) i i i
  change X.bilinearIncrement j (0,e) i i = _ at hUnit
  have hOutX : 1 + X.outgoing j = nativeDivisor D g (j+1) := hOut
  rw [bilinearIncrement, hRead, hCarry, hOutX, sub_div] at hUnit
  have hCarryDiv : (if n = 0 then (1 : ℂ) else 0) / nativeDivisor D g (j+1) =
      if n = 0 then nativeCarry D k g else 0 := by
    by_cases hn : n = 0 <;> simp [hn, j, nativeCarry, one_div]
  rw [hCarryDiv] at hUnit
  rw [← hUnit]
  exact shortLag_birth_tendsto_of_untrimmedSymbol D g i k n seed J hDiv hInv hLimit

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
