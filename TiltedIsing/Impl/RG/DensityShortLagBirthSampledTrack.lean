-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthSampledStep
public import TiltedIsing.Impl.RG.DensityShortLagBirthReceivingSeed
public import TiltedIsing.Impl.RG.DensityShortLagBirthSeedSupport
public import TiltedIsing.Impl.RG.DensityShortLagBirthDiagonalReads
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Filter TiltedIsing.Impl.Reference Packet7R1
open scoped ENNReal Topology

/-- Iterate the sampled marginal from a positive birth, identifying both
diagonal entries through the untrimmed symbol at each receiving shell. -/
theorem shortLag_birthDiagonalReads_of_sampledTrack :
    ∃ cap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData)
      (B : Item5PrimitivePrefix (physicalKernelChart A false)) (g : ℂ),
    let D := physicalNativeShellChart A
    let z := nativeStepRatio D g
    (B.history 0).2 = 0 →
    (∀ j, B.paired j = sourceRGShellPairing D (criticalComplexShells D z true j)) →
    (∀ j, 1 + B.outgoing j = nativeDivisor D g (j+1)) →
    (∀ j, nativeDivisor D g j ≠ 0) →
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
    ∀ (O : ℕ → JetKernel D.shell.p),
    (∀ j, let σ := infraredScale D.shell j
      Nonempty (JetKernelTreeShellControl (B.paired j) κ σ c₁ cΓ) ∧
      B.sourcePrepared j [] = (O j).value ∧ (B.history (j+1)).2 = B.outgoing j ∧
      ‖(1 + B.outgoing j)⁻¹‖ ≤ 17/16 ∧ (O j).FiniteAt κ ρ σ ∧
      (c₁ / cΓ) * ((O j).normAt κ ρ σ).toReal ≤ 1/2) →
    (∀ j, (O j).ReferenceFlavorNeutral ∧ (O j).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) →
    (∀ j, ‖z j‖ < 1 ∧ infraredScale D.shell j ≤ 1) →
    ∀ (e : Fin 3) (i : Fin 2) (k : ℕ), 0 < k →
    ∀ (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let L n := (nativePositionPlaneBirthLabels (decide (w = 1)) k n).2
    let V := nativePositionPlaneBirthTrack D g w k seed
    let deg n := nativePositionMarkedUntrimmedDegree (L n)
    let M n := nativePositionMarkedUntrimmedRows (L n) D g (k+n) (V n)
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    ∀ {η p C : ℝ}, 0 < η → 0 < p → 1 ≤ C → C^2 ≤ p →
    (∀ n, let r := ((2 : ℝ)^(k+n))⁻¹
      planeSlotConst D * (2 * infraredScale D.shell (k+n)) ≤ C * (r/2)) →
    (∀ n, PlaneRowsNeutral D (L n) (V n)) →
    (∀ n (J : JetKernel D.shell.p), let j := k+n
      J.FiniteAt κ ρ (infraredScale D.shell j) → J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      J.ReferenceFlavorNeutral →
      PlaneLeafSymbolInv D ((L n).degree 1) ((L n).colors 1) ((L n).directions 1)
        (fun l => markedPush (deg n) (M n) (.inl l)) j c J →
      let dirs := nativePositionMarkedUntrimmedDirections (L n)
      let col := nativePositionMarkedUntrimmedColors (L n)
      let N := J.add (JetKernel.tsum (markedTerm
        (sourceRGIntegration D (criticalComplexShells D z true)) j (O j) J))
      (∀ l, PlaneFlavourNeutral D (col l) ∨ M n l = 0) ∧
      (∀ l q, (dirs l q).length ≤ 2) ∧
      nativeJetPlaneFamilyMass (deg n) η p (((2 : ℝ)^j)⁻¹) (((2 : ℝ)^j)⁻¹) dirs (M n) < ⊤ ∧
      PlaneLeafSymbolInv D (deg n) col dirs (markedPush (deg n) (M n)) j c N) →
    (∀ n (v : Fin 2), v ≠ i → nativePositionPlaneMarkedTaylorContact (L n) D g (k+n) (V n)
      (nativePositionLocalPairColors (decide (packet7C3Chirality (referenceLatticeOrientedFlavor D v) = 1))) = 0) →
    (∀ n, Tendsto (fun l : ℝ => nativeBirthColumn D g w l (k+n) k) atTop
      (𝓝 (nativePositionPlaneMarkedTaylorContact (L n) D g (k+n) (V n)
        (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g (k+n+1) -
          if n = 0 then nativeCarry D k g else 0))) →
    ∀ n (v : Fin 2), Tendsto (fun l : ℝ => if v = i then nativeBirthColumn D g w l (k+n) k else 0)
      atTop (𝓝 (B.unitMatrix (k+n) k (0,e) (v,v) (i,i))) := by
  obtain ⟨cap, hCap, hSample⟩ := shortLag_translatedBirth_sampledStep_of_preparedBounds
  refine ⟨cap, hCap, ?_⟩
  intro A B g D z hZero hPair hOut hDiv κ ρ c₁ cΓ hκ hκCap hρ hGram O hBounds hOrd hSmall
    e i k hk seed w L V deg M c η p C hη hp hC hDegree hTrim hNeutral hNative hPassive hLimit
  let X := B.withTranslatedDiagonalBirth k e i
  have hState (n : ℕ) : ∃ J : JetKernel D.shell.p,
      J.FiniteAt κ ρ (infraredScale D.shell (k+n)) ∧
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D (k+n)) ∧
      J.ReferenceFlavorNeutral ∧
      (∀ f a x, HasSum (fun t : Pt => X.sourcePrepared (k+n) [(selectedPatchFourierCoord t,e)] f a x)
        ((J.smul (-1)).value f a x)) ∧
      PlaneLeafSymbolInv D ((L n).degree 1) ((L n).colors 1) ((L n).directions 1)
        (fun l => markedPush (deg n) (M n) (.inl l)) (k+n) c J := by
    induction n with
    | zero =>
      let J := (jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1).smul (-1)
      have hOrdRows j f (a : Fin f → JetLeg) x
          (ha : (∑ l, referenceFlavorCharge (a l).1) ≠ 0) : B.sourcePrepared j [] f a x = 0 := by
        rw [(hBounds j).2.1]
        exact (hOrd j).1 f a x ha
      have hCharge j l m (h : (B.paired j).value l m ≠ 0) :
          referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
        rw [hPair j] at h
        exact sourceRGShellPairing_referenceFlavorCharge D _ _ _ h
      obtain ⟨hF, hJN, hS⟩ := B.shortLag_birthReceivingSeed_support A hZero i e hk hOrdRows hCharge
        (κ := κ) (ρ := ρ)
      obtain ⟨hMarg, hInv⟩ := shortLag_birthReceivingSeed A B hZero g i e hk seed (hDiv k)
      exact ⟨J, hF, hS, hJN, hMarg, hInv⟩
    | succ n ih =>
      obtain ⟨J, hJF, hJS, hJN, hJM, hInv⟩ := ih
      let j := k+n
      let N := J.add (JetKernel.tsum (markedTerm
        (sourceRGIntegration D (criticalComplexShells D z true)) j (O j) J))
      obtain ⟨hNeu, hDirs, hMass, hN⟩ := hNative n J hJF hJS hJN hInv
      obtain ⟨Jnext, K, hNF, hNS, hNextNeutral, hKN, _, hNext, hRaw, hSymbol, hDiag⟩ :=
        hSample A B g hZero hPair hκ hκCap hρ hGram O hBounds hOrd e i hk (Nat.le_add_right k n)
          (hSmall j).1 (hSmall j).2 J hJF hJS hJM
      have hζ : 1 + (X.history (j+1)).2 = nativeDivisor D g (j+1) := by
        change 1 + (B.history (j+1)).2 = _
        rw [(hBounds j).2.2.1, hOut j]
      have hNextInv := shortLag_birthReceivingCarry_succ_of_matchedMarginals A B g i e k n seed
        N Jnext K hη hp (inv_pos.mpr (pow_pos zero_lt_two _)) hC hDegree hζ
        (hTrim n) hN hNeu hDirs hMass (hNeutral (n+1)) hNextNeutral hKN hDiag hNext hRaw hSymbol
      refine ⟨Jnext.smul (-1), hNF, hNS, ?_, ?_, hNextInv⟩
      · intro f a x hCharge
        change (-1 : ℂ) * Jnext.value f a x = 0
        rw [hNextNeutral f a x hCharge, mul_zero]
      · intro f a x
        simpa only [X, Nat.add_assoc, JetKernel.smul, neg_one_mul, neg_neg] using hNext f a x
  intro n v
  obtain ⟨J, hJF, hJS, hJN, hJM, hInv⟩ := hState n
  let j := k+n
  let N := J.add (JetKernel.tsum (markedTerm
    (sourceRGIntegration D (criticalComplexShells D z true)) j (O j) J))
  obtain ⟨_, _, _, hN⟩ := hNative n J hJF hJS hJN hInv
  obtain ⟨_, K, _, _, _, _, hDisc, _, hRaw, hSymbol, _⟩ :=
    hSample A B g hZero hPair hκ hκCap hρ hGram O hBounds hOrd e i hk (Nat.le_add_right k n)
      (hSmall j).1 (hSmall j).2 J hJF hJS hJM
  have hζ : 1 + (X.history (j+1)).2 = nativeDivisor D g (j+1) := by
    change 1 + (B.history (j+1)).2 = _
    rw [(hBounds j).2.2.1, hOut j]
  exact shortLag_nativeBirth_diagonal_reads_of_signedUntrimmed A B g i e k n hk seed K N
    hκ.le hρ (div_pos D.shell.dStar.property (by positivity)) (hOut j) (hDiv (j+1))
    (hζ.trans_ne (hDiv (j+1))) hDisc hRaw (fun u => hSymbol 0 (jetQuadraticLabels u) 0)
    hN (hPassive n) (hLimit n) v

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
