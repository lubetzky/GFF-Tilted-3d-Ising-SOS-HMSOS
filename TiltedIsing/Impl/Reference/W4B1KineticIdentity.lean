-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1KineticLabelSum
public import TiltedIsing.Impl.Reference.W4B1Selected
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # The degree-two kinetic identity from the local readout of the normalized pretrim endpoint

`selectedDegreeTwoKineticIdentity` follows from the kinetic label sums on the quadratic labels
(`kineticLabelSum_quadratic`, `kineticLabelSum_quadratic_swapped`) and the two local facts about
the readout `ℓ` of `K = (o4PretrimEndpoint ..).normalize (1 + z₀)` at the scale `s`: the vanishing
of the mass `ℓ.nu w`, and the local kinetic identity
`(localize ℓ).symbol 1 (jetQuadraticLabels w) (fun _ => p) = s ℓ.nu w + ζ⁻¹ z₀ linearDispersion`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The neutral balanced pairs of labels are the quadratic labels of a flavour in either order. -/
theorem neutral_pair_labels (β : Fin 2 → Fin 4) (hb : InfraredBalancedLabels β)
    (hc : (∑ i, referenceFlavorCharge (β i)) = 0) :
    ∃ w : Fin 2, β = jetQuadraticLabels w ∨ β = ![jetWhiteLabel w, jetBlackLabel w] := by
  revert β
  unfold InfraredBalancedLabels
  decide +revert

/-- At conserved momenta, the two momenta of a neutral pair of labels agree. -/
theorem neutral_pair_momenta (sp : Fin 2 → ℝ × ℝ) (w : Fin 2) (p : Fin 2 → ℝ × ℝ)
    (h : (∑ i, infraredPhysicalMomenta sp (jetQuadraticLabels w) p i) = 0 ∨
      (∑ i, infraredPhysicalMomenta sp ![jetWhiteLabel w, jetBlackLabel w] p i) = 0) :
    p 0 = p 1 := by
  rcases h with h | h
  · fin_cases w <;>
    · simp [infraredPhysicalMomenta, infraredSignedMomentum, jetQuadraticLabels, jetBlackLabel,
        jetWhiteLabel, infraredLabelFlavor, Fin.sum_univ_two] at h
      have h' : p 0 - p 1 = 0 := by rw [← h]; abel
      exact sub_eq_zero.mp h'
  · fin_cases w <;>
    · simp [infraredPhysicalMomenta, infraredSignedMomentum, jetBlackLabel,
        jetWhiteLabel, infraredLabelFlavor, Fin.sum_univ_two] at h
      exact neg_add_eq_zero.mp h

theorem symbol_reverseQuadratic_copy {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (w : Fin 2) (q : ℝ × ℝ) :
    K.symbol 1 ![jetWhiteLabel w, jetBlackLabel w] (fun _ => q) =
      -K.symbol 1 (jetQuadraticLabels w) (fun _ => q) := by
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hc := (jetPhysicalCarrier_quadratic (p := p) w q le_rfl).2
  rw [jetPhysicalMomentum_sum] at hc
  have h := K.symbol_permute 1 (jetQuadraticLabels w) (fun _ => q) hc π
  have hLabels : jetQuadraticLabels w ∘ π = ![jetWhiteLabel w, jetBlackLabel w] := by
    funext k
    fin_cases k <;> simp [π, jetQuadraticLabels]
  rw [hLabels, show Equiv.Perm.sign π = -1 from Equiv.Perm.sign_swap (by decide)] at h
  simpa [Function.comp_def] using h

open Classical in
/-- **The degree-two kinetic identity from the local readout.**  The identity
`selectedDegreeTwoKineticIdentity` holds as soon as the local readout of the normalized pretrim
endpoint has zero mass and satisfies the local kinetic identity on the strict disc. -/
theorem selectedDegreeTwoKineticIdentity_of_localReadout
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hNu : ∀ w : Fin 2, (((o4PretrimEndpoint (packet7C3SelectedChart P i)
        (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
          (selectedOrdinaryUVEndpoint P i g))).normalize
        (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
          (infraredScale (packet7C3SelectedChart P i).shell 0)).nu w = 0)
    (hLocal : ∀ (w : Fin 2) (p₀ : ℝ × ℝ),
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
          linearDispersion (packet7C3SelectedChart P i).shell w p₀)) :
    selectedDegreeTwoKineticIdentity P i g := by
  intro β p hp hcons hneutral
  obtain ⟨-, hbal, hch⟩ := hneutral
  obtain ⟨w, hw | hw⟩ := neutral_pair_labels β hbal hch
  · subst hw
    have hp01 : p 0 = p 1 := neutral_pair_momenta _ w p (Or.inl hcons)
    have hpc : p = fun _ => p 0 := by
      funext j; fin_cases j
      · rfl
      · exact hp01.symm
    rw [hpc]
    have hp0 := hp 0
    have hz : packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 =
        nativeStepRatio (packet7C3SelectedChart P i) g 0 := rfl
    have hL := kineticLabelSum_quadratic (packet7C3SelectedChart P i)
      (nativeStepRatio (packet7C3SelectedChart P i) g 0)
      (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ))
      (selectedOrdinaryUVOrders P i) w (p 0) hp0
    have hq : (JetKernel.localize (packet7C3SelectedChart P i).shell.p
        (infraredScale (packet7C3SelectedChart P i).shell 0)
        (⟨0, 0, packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g⟩ :
          JetLocalCoefficients)).symbol 1 (jetQuadraticLabels w) (fun _ => p 0) = 0 := by
      rw [JetKernel.localize_quadratic_symbol]
      simp
    have hl := hLocal w (p 0) hp0
    rw [← hz] at hL
    refine Eq.trans hL ?_
    rw [hq, hl, hNu w]
    ring
  · subst hw
    have hp01 : p 0 = p 1 := neutral_pair_momenta _ w p (Or.inr hcons)
    have hpc : p = fun _ => p 0 := by
      funext j; fin_cases j
      · rfl
      · exact hp01.symm
    rw [hpc]
    have hp0 := hp 0
    have hz : packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 =
        nativeStepRatio (packet7C3SelectedChart P i) g 0 := rfl
    have hL := kineticLabelSum_quadratic_swapped (packet7C3SelectedChart P i)
      (nativeStepRatio (packet7C3SelectedChart P i) g 0)
      (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ))
      (selectedOrdinaryUVOrders P i) w (p 0) hp0
    have hq : (JetKernel.localize (packet7C3SelectedChart P i).shell.p
        (infraredScale (packet7C3SelectedChart P i).shell 0)
        (⟨0, 0, packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g⟩ :
          JetLocalCoefficients)).symbol 1 ![jetWhiteLabel w, jetBlackLabel w] (fun _ => p 0) = 0 := by
      rw [symbol_reverseQuadratic_copy, JetKernel.localize_quadratic_symbol]
      simp
    have hl := hLocal w (p 0) hp0
    rw [← hz] at hL
    refine Eq.trans hL ?_
    rw [hq, symbol_reverseQuadratic_copy, hl, hNu w]
    ring

end TiltedIsing.Impl.Reference.Packet7R1
