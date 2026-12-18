-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedLocalProjection
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredRestoration
import Mathlib.Tactic

/-! # The local projection in physical coefficients and a centered state -/

public section

namespace TiltedIsing.Impl.RG

private theorem sourceRGRawMarkedContraction_readout_recenter
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (U : SourceRGRawKernel) (u : ℤ × ℤ) :
    sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g (V.recenterSource u).value
      (fun n α x => U n α (fun l => x l + u))) =
        sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U) := by
  let C := sourceRGRawMarkedContraction g V.value U
  have h : sourceRGRawMarkedContraction g (V.recenterSource u).value
      (fun n α x => U n α (fun l => x l + u)) =
      fun n α x => C n α (fun l => x l + u) := by
    funext n α x
    exact (sourceRGRawMarkedContraction_translate_inputs g V.value U u n α x).symm
  rw [h]
  exact funext fun a => funext fun b => sourceRGRawBilinearReadout_translate C u a b

set_option backward.isDefEq.respectTransparency false in
/-- The local readout of the physical signed marked contraction is
the sum of the two local phase-transported operators acting on the
centered state and the physical local readout. The contact of the
adapted representative is restored at its marked origin and the 
ordinary input is taken from the same member (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourcePhysicalLocalProjection_of_centeredPairing
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (u : ℤ × ℤ) (U W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hUext : SourceRGRawExteriorField U) (hWext : SourceRGRawExteriorField W)
    (hWdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0)
    (hUrow : ∀ k α, Summable (U (2 * k + 2) α)) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let E := Fin 2 → Fin 2 → ℂ
    let Γ := sourceRGRawBilinearReadout U
    let contact := hmsosSampledSourceLocalContactColumn g ζ V.value
    let column := hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V.value
    let Uc : SourceRGRawKernel := fun n α x => U n α (fun l => x l + u)
    HmsosSampledSourceCenteredPairingAt D j Uc W →
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖Uc z.1 z.2.1 z.2.2‖) →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ (L : SourceRGRawSourceSpace →L[ℂ] E) (T : (E × SourceRGRawSourceSpace) →L[ℂ] E),
      (∀ v', HasSum (fun i => v' i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) (L v')) →
      (∀ γ v', HasSum (fun i => v' i • column i)
        (T (γ, v') - ∑ a, ∑ b, γ a b • contact a b)) →
      ζ⁻¹ • sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U) =
        sourceRGRawTransportSelfLocal D.shell.p u L v +
          sourceRGRawTransportBranchLocal D.shell.p u T (Γ, v) := by
  intro s ζ g V E Γ contact column Uc hPair hs hV hVbound hreserve hU hv L T hL hT
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  let W' := sourceRGRawRestoreMarkedRepresentative 0 Uc W
  have hUcExt : SourceRGRawExteriorField Uc :=
    ⟨fun n α x π => hUext.1 n α (fun l => x l + u) π,
      fun n α x hn => hUext.2 n α (fun l => x l + u) hn⟩
  have hUc (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) : Summable (Uc (2 * k + 2) α) :=
    (hUrow k α).comp_injective (Equiv.addRight (fun _ : Fin (2 * k + 2) => u)).injective
  have hW' := sourceRGRawRestoreMarkedRepresentative_exteriorField_at_zero Uc W hUcExt hWext
  have hWdeg' (n : ℕ) (hn : ∀ k, n ≠ 2 * k + 2) (α : Fin n → JetLeg) x : W' n α x = 0 := by
    have hn' : n ≠ 2 := hn 0
    simp only [W', sourceRGRawRestoreMarkedRepresentative, hWdeg n hn, hn', false_and, ite_false,
      add_zero]
  obtain ⟨hv', hΓ', hp⟩ :=
    hmsosSampledSourceCenteredPairingAt_restoreFull D j Uc W G.kappa_nonneg hρ v hv hUc hPair
  have he := hmsosSampledOneSourceMarkedLocalProjection_of_adaptedRepresentative O hcausal hnorm
    hnormSmall j hρ hdegree hsmall hM H u Uc W' v hW' hWdeg'
    (fun n hn he φ hφ => hp n hn he φ le_rfl hφ) hΓ' hs hV hVbound hreserve hU hv' L T hL hT
  have hg : sourceRGRawBilinearReadout Uc = Γ :=
    funext fun a => funext fun b => sourceRGRawBilinearReadout_translate U u a b
  rw [sourceRGRawMarkedContraction_readout_recenter g V U u, hg] at he
  exact he

end TiltedIsing.Impl.RG
