-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1DegreeTwo
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
public import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import Mathlib.Tactic

/-! # B1 on the selected seed words, given the kinetic identity and the analytic data

`planeLeafSymbolInv_bulkZero_of_kinetic` on the physical seed words `selectedOrdinaryUVSeedWords`
and the selected endpoint.  The vanishing of the endpoint on chirality-charged colour words, hence
the flavour neutrality of the pretrim endpoint, and the form of the endpoint as the order sum are
proved separately; the finiteness of the order series, the finite pinned marks, the finiteness of
the normalized pretrim endpoint and of the sampled seed, the quartic readout and the kinetic
identity at degree two are premises. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

open Classical in
/-- **B1 on the selected seed words, given the kinetic identity and the analytic data.**  The
depth-zero plane label-sum invariant of `bulk` on `selectedOrdinaryUVSeedWords`, with the degree
factor `packet7C3SeedPhysicalFactor`. -/
theorem packet7W4_B1_of_kinetic
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hfin : ∀ f (hf : 2 ≤ f) β,
      (∑' r : ℕ, ((g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) ^ (r + 1) •
        selectedOrdinaryUVOrders P i f hf β (r + 1)).variation Set.univ) ≠ ⊤)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hmarks : ∀ n b', IsFiniteMeasure (referencePlanar_endpointMarks
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g)) n b').variation ∧
      ∀ᵐ x ∂(referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients
        (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i g)) n b').variation, x 0 = 0)
    (hK : ((o4PretrimEndpoint (packet7C3SelectedChart P i)
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g))).normalize
      (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).FiniteAt κ ρ
        (infraredScale (packet7C3SelectedChart P i).shell 0))
    (hI : (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
        (selectedOrdinaryUVEndpoint P i g)
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).FiniteAt κ ρ
        (infraredScale (packet7C3SelectedChart P i).shell 0))
    (hQ : packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g =
      (((o4PretrimEndpoint (packet7C3SelectedChart P i)
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g))).normalize
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
          (infraredScale (packet7C3SelectedChart P i).shell 0)).quartic)
    (hKin : ∀ (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ),
      (∀ i', momentumNorm ((packet7C3SelectedChart P i).A (p i')) <
        2 * infraredScale (packet7C3SelectedChart P i).shell 0) →
      (∑ i', infraredPhysicalMomenta (packet7C3SelectedChart P i).shell.p β p i') = 0 →
      (Even 2 ∧ InfraredBalancedLabels β ∧ (∑ i', referenceFlavorCharge (β i')) = 0 →
        ∑ w : ℤˣ, (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) 2 : ℂ) *
            planeLabelTerm (packet7C3SelectedChart P i) nativeCenteredZeroDegree
              nativeCenteredZeroColors (fun _ _ => []) (selectedOrdinaryUVSeedWords P i g 0) 2
              (Sum.inr w) β p =
          (JetKernel.localize (packet7C3SelectedChart P i).shell.p
              (infraredScale (packet7C3SelectedChart P i).shell 0)
              (⟨0, 0, packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g⟩ :
                JetLocalCoefficients)).symbol 1 β p -
            (JetKernel.localize (packet7C3SelectedChart P i).shell.p
              (infraredScale (packet7C3SelectedChart P i).shell 0)
              (((o4PretrimEndpoint (packet7C3SelectedChart P i)
                (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
                  (selectedOrdinaryUVEndpoint P i g))).normalize
                (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
                  (infraredScale (packet7C3SelectedChart P i).shell 0))).symbol 1 β p)) :
    PlaneLeafSymbolInv (packet7C3SelectedChart P i)
      (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
      (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
      (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
      (selectedOrdinaryUVSeedWords P i g 0) 0
      (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
      (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0) := by
  obtain ⟨kin, hkin⟩ : ∃ kin, selectedOrdinaryUVSeedWords P i g 0 =
      nativeCenteredZeroMeasure (nativeStepRatio (packet7C3SelectedChart P i) g 0)
        (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ))
        (selectedOrdinaryUVOrders P i) kin := ⟨_, rfl⟩
  have hν : ∀ f (hf : 2 ≤ f) β, selectedOrdinaryUVEndpoint P i g f β =
      (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) f : ℂ) •
        referenceUV_sumCoefficients (fun r : ℕ => (g /
          ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) ^ (r + 1) •
            selectedOrdinaryUVOrders P i f hf β (r + 1)) (hfin f hf β) := by
    intro f hf β
    unfold selectedOrdinaryUVEndpoint
    dsimp only
    rw [dite_eq_left hf, dite_eq_left (hfin f hf β)]
  have hν0 : ∀ f (col : Fin f → Bool × Bool) (ω : Bool), colourChiralityCharge col ω ≠ 0 →
      selectedOrdinaryUVEndpoint P i g f col = 0 :=
    fun f col ω h => selectedOrdinaryUVEndpoint_eq_zero_of_chirality P i g f col ω h
  have hJ := packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport
    (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i g)
    (fun f α ω hα => selectedOrdinaryUVEndpoint_eq_zero_of_chirality P i g f α ω hα)
  rw [hkin]
  refine planeLeafSymbolInv_bulkZero_of_kinetic (packet7C3SelectedChart P i)
    (selectedOrdinaryUVEndpoint P i) g _ (selectedOrdinaryUVOrders P i) kin hfin hν hν0 hκ hρ hJ
    hmarks hK hI hQ ?_
  intro β p hp hcons hneutral
  rw [← hkin]
  exact hKin β p hp hcons hneutral

end TiltedIsing.Impl.Reference.Packet7R1
