-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1Physical
public import TiltedIsing.Impl.Reference.W4SelectedUVFiniteness
import Mathlib.Tactic

/-! # B1 for small members from the degree-two kinetic identity alone

`selectedDegreeTwoKineticIdentity P i g` is the premise `hKin` of `packet7W4_B1_of_kinetic`: on
neutral balanced words at conserved momenta in the strict disc, the sum of the two kinetic plane
labels equals the difference of the local symbols of the prescribed quartic kernel and of the local
readout of the normalized pretrim endpoint.  All other premises of `packet7W4_B1_of_kinetic` are
discharged on the small members and small couplings by `selectedOrdinaryUVSeed_b1Data`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

open Classical in
/-- **The degree-two kinetic identity** of the selected depth-zero seed: for every neutral balanced
pair of labels at conserved momenta in the strict disc, the sum over the two kinetic plane labels of
the physical factor times the plane label term equals the local symbol of the prescribed
quartic kernel minus the local symbol of the readout of the normalized pretrim endpoint. -/
@[expose] def selectedDegreeTwoKineticIdentity
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  ∀ (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ),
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
                (infraredScale (packet7C3SelectedChart P i).shell 0))).symbol 1 β p)

open Classical in
/-- **B1 for small members from the degree-two kinetic identity.**  For small members and small
couplings, the depth-zero plane label-sum invariant of `bulk` on the physical seed words holds as
soon as `selectedDegreeTwoKineticIdentity` does. -/
theorem packet7W4_B1_of_kinetic_selected
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          selectedDegreeTwoKineticIdentity P i g →
          PlaneLeafSymbolInv (packet7C3SelectedChart P i)
            (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
            (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
            (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
            (selectedOrdinaryUVSeedWords P i g 0) 0
            (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
            (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0) := by
  obtain ⟨S, hS, H⟩ := selectedOrdinaryUVSeed_b1Data support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨η, R, hη, hR, hdata⟩ := H W s b P hs
  refine ⟨R, hR, ?_⟩
  intro i g hg hKin
  obtain ⟨hfin, hmarks, hK, hI, hQ⟩ := hdata i g hg
  exact packet7W4_B1_of_kinetic P i g hfin hη hρ hmarks hK hI hQ hKin

end TiltedIsing.Impl.Reference.Packet7R1
