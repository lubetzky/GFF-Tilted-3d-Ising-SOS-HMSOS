-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedWickAssembly
public import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import Mathlib.Tactic

/-! # The Wick part of the untrimmed marked step from the sector data

`packet7W4MarkedWickLabelSum_of_sectorData` instantiates `hasSum_markedWick_untrimmed` at the
selected combined one-source seed and gives `Packet7W4MarkedWickLabelSum` from the sector data of
the first shell (the hypotheses are exactly those of `hasSum_markedWick_untrimmed` at that
instance; the vertex symmetry is no longer a hypothesis). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- **The Wick part of the untrimmed marked step from the sector data.**  PROVEN UNDER FURTHER
ASSUMPTIONS.  The conclusion is the body of `Packet7W4MarkedWickLabelSum P i g` (spelled out because
that definition is not exposed outside its module).  The hypotheses are the sector data of the first shell (shell control, finiteness and
support, flavour neutrality and the leaf symbol invariants of the kernels `J` and `V`, size data,
finite mass of the placed histories and history integrability of the blocks, summability of the
symbols of the marked terms). -/
theorem packet7W4MarkedWickLabelSum_of_sectorData
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hz1 : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2) :
    let D := packet7C3SelectedChart P i
    let B := Packet7W1SelectedCombinedBase D 1
    let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
    let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
    let J := (markedUVRaw D g 1).normalize (nativeDivisor D g 0)
    let V := bulk D (selectedOrdinaryUVEndpoint P i) g 0
    let A := sourceRGIntegration D (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)
    let c : ℕ → ℂ := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    let M := markedPush (nativePositionMarkedUntrimmedDegree B.2)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ)
    (∀ m l, IsFiniteMeasure (U m l).variation) →
    ∀ {κ ρ s' c₁ cΓ : ℝ},
    JetKernelTreeShellControl (sourceRGShellPairing D
      (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true 0)) κ s' c₁ cΓ →
    0 < κ → 0 < ρ → J.FiniteAt κ ρ s' → V.FiniteAt κ ρ s' →
    J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
    V.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
    J.ReferenceFlavorNeutral → V.ReferenceFlavorNeutral →
    PlaneLeafSymbolInv D (B.2.degree 1) (B.2.colors 1) (B.2.directions 1)
      (fun l => M (Sum.inl l)) 0 c J →
    PlaneLeafSymbolInv D (B.2.degree 0) (B.2.colors 0) (B.2.directions 0) (U 0) 0 c V →
    PlaneLabelSizeData D (B.2.degree 0) (B.2.directions 0) (U 0)
      (2 * infraredScale D.shell 0) →
    PlaneLabelSizeData D (nativePositionMarkedUntrimmedDegree B.2)
      (nativePositionMarkedUntrimmedDirections B.2) M (2 * infraredScale D.shell 0) →
    (∀ a : NativePositionMarkedWickIndex B.2,
      PlaneHistoryMass D g 0 a.2.val 0 (fun v => B.2.directions _ (a.1.2 v))
        (fun v => U _ (a.1.2 v)) 1) →
    (∀ d : ℕ, ∀ r : ℕ, PlaneHintAtDep P i 0 (ι := fun v => B.1 (nativePositionTupleSector 1 v))
      (fun v => B.2.degree (nativePositionTupleSector 1 v))
      (fun v => B.2.colors (nativePositionTupleSector 1 v))
      (fun v => B.2.directions (nativePositionTupleSector 1 v))
      (fun v => markedPlaneBlocks B.2 U (fun l => M (Sum.inl l)) (nativePositionTupleSector 1 v))
      g d (0 : Fin (r + 1)) 1) →
    (∀ (m : Fin 2) (l : B.1 m), PlaneFlavourNeutral D (B.2.colors m l) ∨
      markedPlaneBlocks B.2 U (fun l => M (Sum.inl l)) m l = 0) →
    (∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
      Summable (fun m : MarkIx A 0 => (markedTerm A 0 V J m).symbol (d + 1) β p)) →
    ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
    (∀ k, momentumNorm (D.A (p k)) < 2 * infraredScale D.shell 0) →
    (∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) →
    HasSum (fun a : NativePositionMarkedWickIndex B.2 =>
      (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) *
        planeLabelTerm D (nativePositionMarkedUntrimmedDegree B.2)
          (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
          M (d + 2) (Sum.inr a) β p)
      (∑' m : MarkIx A 0, (markedTerm A 0 V J m).symbol (d + 1) β p) := by
  intro D B b₀ U J V A c M hUfin κ ρ s' c₁ cΓ S hκ0 hρ hJ hV hJE hVE hJf hVf hcarry hVInv hsize0
    hsize hmass hint hflav hsum d β p hp hcons
  haveI : ∀ m, Countable (B.1 m) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change Countable NativeCenteredZeroIndex
      infer_instance
    · change Countable (MarkedUVPositionIndex 1)
      infer_instance
  haveI := hUfin
  exact hasSum_markedWick_untrimmed P i (packet7C3SelectedNativeRatios D g) g hz1 rfl B.2 U b₀ J V S
    hκ0 hρ hJ hV hJE hVE hJf hVf hcarry hVInv hsize0 hsize hmass β p hp hcons (hint d) hflav
    (hsum d β p)

end TiltedIsing.Impl.Reference.Packet7R1
