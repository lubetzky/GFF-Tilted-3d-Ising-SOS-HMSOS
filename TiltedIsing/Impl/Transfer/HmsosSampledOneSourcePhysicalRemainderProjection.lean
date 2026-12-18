-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderBranchAction
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningRemainderPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderSymmetry
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningBranchProjection
import Mathlib.Tactic

/-! # Exact projected remainder on the marked physical source chart -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

local notation "E" => (Fin 2 → Fin 2 → ℂ)
local notation "X" => SourceRGRawSourceSpace

private theorem sourceRGRawNormalizedMarkedContraction_fermiPhase
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ) (u : ℤ × ℤ)
    (V : JetKernel p) (U : SourceRGRawKernel) :
    sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g (V.recenterSource u).value U) =
      sourceRGRawFermiPhase p u
        (sourceRGRawNormalize ζ
          (sourceRGRawMarkedContraction g V.value (sourceRGRawFermiPhase p (-u) U))) := by
  have h := sourceRGRawMarkedContraction_recenterSource_fermiPhase g V
    (sourceRGRawFermiPhase p (-u) U) u
  rw [sourceRGRawFermiPhase_neg_cancel] at h
  rw [h]
  funext n α x
  simp only [sourceRGRawNormalize, sourceRGRawFermiPhase, mul_assoc]

private theorem sourceRGRawNormalizedMarkedContraction_split
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ) (V U : SourceRGRawKernel) :
    sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V U) =
      sourceRGRawAdd (sourceRGRawNormalizedSelf g ζ U)
        (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U)) := by
  funext n α x
  simp only [sourceRGRawNormalize, sourceRGRawMarkedContraction, sourceRGRawPositiveBranching,
    sourceRGRawNormalizedSelf, sourceRGRawAdd, mul_add]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized outgoing self and branching columns yield one
exterior-symmetric representative of the running physical contraction.
The sum is formed on the same independent source weight and on the
same centered chart as the incoming representative. Fermi phase
transport accounts for the marked origin (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosSampledOneSourcePhysicalRemainderProjection_of_centeredPairing
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (hcut : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (u : ℤ × ℤ) (U W : SourceRGRawKernel) (v : X)
    (hUext : SourceRGRawExteriorField U) (hWext : SourceRGRawExteriorField W)
    (hWdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0)
    (hUrow : ∀ k α, Summable (U (2 * k + 2) α))
    (P : X →L[ℂ] X)
    (hP : ∀ (κ ρ s : ℝ) (A : SourceRGRawKernel) (x : X),
      (∀ i, x i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) * A (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P x i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        sourceRGRawExteriorProject A (2 * i.1 + 2) i.2.1 i.2.2) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let B := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g (V.recenterSource u).value U)
    let U' := sourceRGRawFermiPhase D.shell.p (-u) U
    let v' := sourceRGRawSourcePhaseIsometry D.shell.p (-u) v
    let γ' := sourceRGRawLocalPhaseIsometry D.shell.p (-u) (sourceRGRawBilinearReadout U)
    HmsosSampledSourceCenteredPairingAt D j U W →
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2) →
    SourceRGRawExteriorField B → (∀ k α, Summable (B (2 * k + 2) α)) →
    ∀ (S : X →L[ℂ] X) (T : (E × X) →L[ℂ] X)
      (contact : Fin 2 → Fin 2 → Bool → X) (column : SourceRGRawSourceIndex → X),
    (∀ v i, HasSum (fun k => v k * sourceRGRawSelfRemainderColumn g ζ κ ρ s k i) (S v i)) →
    (∀ a b r, HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V.value
      (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b r)) (contact a b r)) →
    (∀ i, i.1 + jetWordOrder i.2.1 ≠ 0 → HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s
      V.value (sourceRGRawWeightedCoordinateKernel κ ρ s i) (column i)) →
    (∀ (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ), jetWordOrder α = 0 → x ≠ 0 →
      HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V.value
        (sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩) (column ⟨0, α, x⟩)) →
    (∀ (γ : E) (v₁ : X), HasSum (fun i => v₁ i • column i)
      (T (γ, v₁) - ∑ a, ∑ b, γ a b • (contact a b false - contact a b true))) →
    ∃ R : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1) B R ∧
      (∀ i, P (sourceRGRawSourcePhaseIsometry D.shell.p u (S v' + T (γ', v'))) i =
        (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
          R (2 * i.1 + 2) i.2.1 i.2.2) ∧
      SourceRGRawExteriorField R ∧
      ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, R n α x = 0 := by
  intro s ζ g V B U' v' γ' hPair hs hV hVbound hreserve hU hv hB hrB S T contact column
    hS hcontact hcolumn hquad hT
  let p := D.shell.p
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  let W₀ := sourceRGRawRestoreMarkedRepresentative 0 U W
  let W' := sourceRGRawFermiPhase p (-u) W₀
  obtain ⟨hv₀, hγ₀, hp⟩ := hmsosSampledSourceCenteredPairingAt_restoreFull
    D j U W hκ.le hρ v hv hUrow hPair
  have hv' := sourceRGRawSourcePhaseIsometry_of_weightedCoordinates p (-u) κ ρ s W₀ v hv₀
  have hW' := SourceRGRawExteriorField.fermiPhase
    (sourceRGRawRestoreMarkedRepresentative_exteriorField_at_zero U W hUext hWext) p (-u)
  have hWdeg' (n : ℕ) (hn : ∀ k, n ≠ 2 * k + 2) (α : Fin n → JetLeg) x :
      W' n α x = 0 := by
    have h := hn 0
    simp only [W', W₀, sourceRGRawFermiPhase, sourceRGRawRestoreMarkedRepresentative, hWdeg n hn α,
      h, false_and, ite_false, add_zero, zero_mul]
  have hU' : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U' z.1 z.2.1 z.2.2‖) := by
    dsimp only [U']
    rw [hmsosSampledSourceDiscMass_fermiPhase p (-u) U κ ρ s]
    exact hU
  have hWm := hmsosSampledSourceFullDiscMass_of_weightedCoordinates hρ G.scale_pos W' v' hWdeg' hv'
  have hPairFull (n : ℕ) (hn : 2 ≤ n) (he : Even n) (φ : JetLowFamily Real.pi n)
      (hφ : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) :
      (∑ α, ∑' x, U' n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W' n α x * ∏ l, φ.jetValue l (α l) (x l) :=
    sourceRGRawFullLowPairing_fermiPhase p (-u) U W₀ (fun θ hθ => hp n hn he θ le_rfl hθ) φ hφ
  have hγ : sourceRGRawBilinearReadout W' = γ' := by
    dsimp only [W', γ']
    rw [sourceRGRawBilinearReadout_fermiPhase_isometry, ← hγ₀]
  have hSelf := hmsosSampledOneSourceSelfRemainder_pairing_of_fullLowPairing
    D O.normalizedShells j hκ hρ hs H ζ hreserve V hV U' W' hU' hWm hPairFull
  have hSelfCoord (i : SourceRGRawSourceIndex) := hmsosSampledOneSourceSelfRemainderOperator_apply_of_weightedCoordinates
    G hs hκ hρ ζ hreserve V hV W' v' hv' (S v') (hS v') i
  have hMass (A : SourceRGRawKernel) (hA : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖A z.1 z.2.1 z.2.2‖)) := by
    let f (z : Unit × HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ ρ s 0 z.2 * ‖A z.2.1 z.2.2.1 z.2.2.2‖
    have hf : Summable f := hA.comp_injective
      (show Function.Injective (Prod.snd : Unit × HmsosSampledSourceCoefficient → HmsosSampledSourceCoefficient) from
        fun _ _ h => Prod.ext (Subsingleton.elim _ _) h)
    have hm := hmsosSampledOneSourceOutgoingBranchSeries_columns_of_discMass
      O hcausal hnorm hnormSmall j hκ hρ hdegree hsmall hM (fun _ : Unit => A) G hV hVbound hf
    exact hmsosSampledOneSourceActiveOutgoingMass_of_countedMass g ζ κ ρ s hρ.le G.scale_pos.le
      V.value A (hm.prod_factor ())
  have hBranch := hmsosSampledOneSourceBranchRemainder_pairing_of_fullLowPairing
    D O.normalizedShells j hκ.le hρ hs H ζ V hV U' W' hU' hWm hPairFull
    (hMass U' hU') (hMass W' hWm)
  obtain ⟨R, hR, hRCoord⟩ := hmsosSampledOneSourceRemainderBranchOperator_apply_of_weightedCoordinates
    O hcausal hnorm hnormSmall j hκ hρ hdegree hsmall hM hcut W' v' hW' hWdeg'
    G hs hV hVbound hv' contact column T hcontact hcolumn hquad hT
  let contracted := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value U')
  let rep := sourceRGRawAdd (sourceRGRawNormalizedSelf g ζ W') R
  have hRep : HmsosSampledSourceCenteredPairingAt D (j + 1) contracted rep := by
    dsimp only [contracted]
    rw [sourceRGRawNormalizedMarkedContraction_split]
    exact HmsosSampledSourceCenteredPairingAt.add hSelf
      (HmsosSampledSourceCenteredPairingAt.trans hBranch hR)
  have hcoord (i : SourceRGRawSourceIndex) :
      (S v' + T (γ', v')) i =
        (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
          rep (2 * i.1 + 2) i.2.1 i.2.2 := by
    rw [infraredScale_succ]
    change S v' i + T (γ', v') i = _
    rw [← hγ, hSelfCoord i, hRCoord i]
    simp only [rep, sourceRGRawAdd, sourceRGRawNormalizedSelf, mul_add, s]
  have hB' : sourceRGRawFermiPhase p u contracted = B :=
    (sourceRGRawNormalizedMarkedContraction_fermiPhase g ζ u V U).symm
  refine ⟨sourceRGRawExteriorProject (sourceRGRawFermiPhase p u rep), ?_⟩
  have h := hmsosSampledOneSourceOutgoingRepresentative_of_fermiPhase_and_exteriorProjection
    D (j + 1) hκ.le hρ u P hP contracted rep (S v' + T (γ', v')) hRep
    (hB'.symm ▸ hB) (hB'.symm ▸ hrB) hcoord
  dsimp only at h
  rw [hB'] at h
  exact h

end TiltedIsing.Impl.RG
