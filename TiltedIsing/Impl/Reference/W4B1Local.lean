-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1KineticIdentity
public import TiltedIsing.Impl.Reference.W4B1SelectedMassZero
import Mathlib.Tactic

/-! # B1 for small members from the local kinetic identity of the normalized pretrim readout

`selectedLocalKineticIdentity P i g` is the one remaining fact: the local symbol of the readout of
`K = (o4PretrimEndpoint ..).normalize (1 + z₀)` at the scale `s₀` equals `s₀ ν_w + (1+z₀)⁻¹ z₀`
times the linear dispersion, at every diagonal pair of the strict disc.  The zero mass is proved
(`selectedOrdinaryUVSeed_localReadout_nu_eq_zero`), the plane Fourier inversion, the colour
matching and the swapped-word antisymmetry are proved
(`selectedDegreeTwoKineticIdentity_of_localReadout`). -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

open Classical in
/-- **The local kinetic identity** of the normalized pretrim endpoint of the selected seed, at the
diagonal pairs of the strict disc. -/
@[expose] def selectedLocalKineticIdentity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  ∀ (w : Fin 2) (p₀ : ℝ × ℝ),
    momentumNorm ((packet7C3SelectedChart P i).A p₀) <
      2 * infraredScale (packet7C3SelectedChart P i).shell 0 →
    (JetKernel.localize (packet7C3SelectedChart P i).shell.p
      (infraredScale (packet7C3SelectedChart P i).shell 0)
      (((o4PretrimEndpoint (packet7C3SelectedChart P i)
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g))).normalize
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
          (infraredScale (packet7C3SelectedChart P i).shell 0))).symbol 1
      (jetQuadraticLabels w) (fun _ => p₀) =
    ((infraredScale (packet7C3SelectedChart P i).shell 0 : ℝ) : ℂ) *
      (((o4PretrimEndpoint (packet7C3SelectedChart P i)
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g))).normalize
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
          (infraredScale (packet7C3SelectedChart P i).shell 0)).nu w +
    (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)⁻¹ *
      (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 *
        linearDispersion (packet7C3SelectedChart P i).shell w p₀)

open Classical in
/-- **B1 for small members from the local kinetic identity.**  For small members and small
couplings, the depth-zero plane label-sum invariant of `bulk` on the physical seed words holds as
soon as `selectedLocalKineticIdentity` does; every other premise is proved. -/
theorem packet7W4_B1_of_localKinetic
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          selectedLocalKineticIdentity P i g →
          PlaneLeafSymbolInv (packet7C3SelectedChart P i)
            (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
            (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
            (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
            (selectedOrdinaryUVSeedWords P i g 0) 0
            (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
            (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0) := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_B1_of_kinetic_selected support ρ hsupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ := selectedOrdinaryUVSeed_localReadout_nu_eq_zero support ρ hsupport hρ
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W s b P hs
  obtain ⟨R₁, hR₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, h₂⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  intro i g hg hLoc
  refine h₁ i g (hg.trans (min_le_left _ _)) ?_
  exact selectedDegreeTwoKineticIdentity_of_localReadout P i g
    (h₂ i g (hg.trans (min_le_right _ _))) hLoc

open Classical in
/-- **The local kinetic identity from the slopes of the readout.**  Granted the slopes
`slope w a = (1 + z₀)⁻¹ z₀ linearDispersion (jetMomentumBasis a)` of the readout of the normalized
pretrim endpoint, `selectedLocalKineticIdentity` holds (linearity of the dispersion and
`JetKernel.localize_quadratic_symbol`). -/
theorem selectedLocalKineticIdentity_of_slopes
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hSlope : ∀ w a : Fin 2, (((o4PretrimEndpoint (packet7C3SelectedChart P i)
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g))).normalize
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
          (infraredScale (packet7C3SelectedChart P i).shell 0)).slope w a =
      (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)⁻¹ *
        (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 *
          linearDispersion (packet7C3SelectedChart P i).shell w (jetMomentumBasis a))) :
    selectedLocalKineticIdentity P i g := by
  intro w p₀ _
  rw [JetKernel.localize_quadratic_symbol]
  congr 1
  simp only [hSlope]
  have hlin : linearDispersion (packet7C3SelectedChart P i).shell w p₀ =
      (p₀.1 : ℂ) * linearDispersion (packet7C3SelectedChart P i).shell w (jetMomentumBasis 0) +
      (p₀.2 : ℂ) * linearDispersion (packet7C3SelectedChart P i).shell w (jetMomentumBasis 1) := by
    unfold linearDispersion
    have hp : p₀ = p₀.1 • jetMomentumBasis 0 + p₀.2 • jetMomentumBasis 1 := by
      ext <;> simp [jetMomentumBasis]
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hlin, Fin.sum_univ_two]
  have h0 : jetMomentumCoordinate p₀ 0 = p₀.1 := by simp [jetMomentumCoordinate]
  have h1 : jetMomentumCoordinate p₀ 1 = p₀.2 := by simp [jetMomentumCoordinate]
  rw [h0, h1]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
