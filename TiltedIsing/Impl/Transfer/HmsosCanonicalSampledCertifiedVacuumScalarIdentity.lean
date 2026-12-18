-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumSignedTable
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredChartComparison
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarReserve
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalFrame
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedWinding

/-! # Scalar winding identity on the certified physical stop -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG
open scoped Classical

/-- The scalar readouts supplied by the witness have the same
normalization and cutoff as the vacuum provider's readouts. Transport the
scalar identity to that witness's two readout functions. -/
theorem HmsosSampledFiniteMixedRetainedCommonLiftAtV2.vacuum_of_scalar
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} {h : HmsosFiniteSourceCertificate B}
    {β : ℝ} {hlarge : B.β₀ ≤ β} {hβ : β ∈ ((FH K hK).slice β).betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ (FH K hK).parameterRange} {w : LiquidHoneycombWeights}
    {hw : w ∈ W.weights} {T : RGTorusShape} {y : Fin 3 → ℂ} {j d : ℕ}
    {E : Finset CoefficientRgEdge} {A : CoefficientRgFiniteSource E}
    {principal long : ℕ → HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice T) d → ℂ}
    {quotient vacuumPrincipal vacuumLong : ℕ → ℂ}
    (hLift : HmsosSampledFiniteMixedRetainedCommonLiftAtV2 h β hlarge hβ ξ hξ w hw T y j A
      principal long vacuumPrincipal vacuumLong)
    (hScalar : ∃ p l, HmsosSampledFiniteVacuumRetainedCommonLiftAt h β hlarge hβ ξ hξ w hw T y j d A
      quotient p l) :
    HmsosSampledFiniteVacuumRetainedCommonLiftAt h β hlarge hβ ξ hξ w hw T y j d A
      quotient vacuumPrincipal vacuumLong := by
  obtain ⟨p, l, hRead⟩ := hScalar
  have hp : vacuumPrincipal = p := funext fun r => (hLift.2.1 r).trans (hRead.1 r).symm
  have hl : vacuumLong = l := funext fun r => (hLift.2.2 r).trans (hRead.2.1 r).symm
  simpa only [hp, hl] using hRead

/-- The field-free part of the retained common lift at every shell of the
certified physical stop. The sole comparison input is the signed Taylor
table of the actual measured vacuum colours. The ordinary chart, marked
word, covariance and twist are the ones used by the signed vacuum provider.
In particular the statement uses the same (2d) cutoff on every complete
child, with no field multiplier on the scalar output. -/
theorem HmsosFiniteSourceCertificate.vacuumScalarCommonLiftAtStop_of_measuredHistoryTable
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    let δ := coefficientRgMovingScale B.MP.Cd B.MP.cd β
    ∀ {N₀ : ℕ}
      (read : LastModeSampledStoppedReadoutWithQuantitativeIncomingAt hβ
        (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ C.data.lo.val C.data.C
        δ C.data.Cr C.data.Cu (C.frame.cut v) B.MP.c.val (C.mass.val * δ) C.bounds)
      (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori) (hN : N₀ ≤ T.scale)
      (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
      {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E),
    let S := (read.2.2 T hT hN y hy).choose
    let incoming := read.incoming T hT hN y hy
    let D := M.chart
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let d := Fintype.card (FiniteVolumeBBFGrid Γ)
    let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
    let G := hmsosSampledShell_physicalGrid D M.history Γ θ grid
    let V := (incoming.ordinaryComparisonAt (c := 0)
      (mul_nonneg B.MP.Cd_pos.le (Real.exp_nonneg _)) (le_refl (C.bounds.wind * δ))
      (half_pos C.bounds.rate_pos).le).choose
    let P j (a : CoefficientRgFiniteSource E) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      @hmsosSampledFiniteMixed_planarWord Q.ord Q.cutoff Q.matched.normalizedShells Q.matched.prescribedHistory
        Q.matched.initialInteraction Q.kernel j E a Γ (hmsosSampledFiniteMixed_liftPhase τ)
        (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    let κ := C.data.C.κ / 2
    let ρ := C.data.C.ρ
    let vacuumRow j V := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ (infraredScale D.shell j) V
    ∀ j < S.J + 1,
      @HmsosSampledVacuumMeasuredHistoryTableAt Q.ord Γ inferInstance Q.cutoff Q.matched.normalizedShells
        Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel τ j d κ ρ cg (V j) E (P j) A →
      ∃ principal long,
        HmsosSampledFiniteVacuumRetainedCommonLiftAt h β hlarge hβ ξ hξ w hw T y j d A
          (fun r => vacuumRow j (V j) (P j A) r - vacuumRow j (V j) 0 r) principal long := by
  intro C Q v M δ N₀ read T hT hN y hy E A S incoming D Γ θ τ d site grid G V P cg κ ρ vacuumRow
    j hj hTable
  let _ := Q.ord
  have hD : D = Q.cutoff :=
    (C.atFrame β hlarge hβ ξ hξ w hw).2.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp only [θ, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hEig := (h.measuredWickAt β hlarge hβ ξ hξ w hw Γ θ grid j).1
  have hScale : infraredScale D.shell j = infraredScale Q.cutoff.shell j :=
    congrArg (fun cutoff : AdaptedInfraredCutoffData => infraredScale cutoff.shell j) hD
  have hTwist : τ = finiteVolumeBBFFlavorTwist Q.cutoff.shell.p θ :=
    congrArg (fun cutoff : AdaptedInfraredCutoffData => finiteVolumeBBFFlavorTwist cutoff.shell.p θ) hD
  have hOrd := (incoming.ordinaryComparisonAt (c := 0)
    (mul_nonneg B.MP.Cd_pos.le (Real.exp_nonneg _)) (le_refl (C.bounds.wind * δ))
    (half_pos C.bounds.rate_pos).le).choose_spec
  have hV : WitnessGridChartBalanced (V j) := by
    obtain ⟨finite, he⟩ := (hOrd j hj).1
    have hPeriodized : V j = _ := he
    rw [hPeriodized]
    exact witnessGridChart_periodizedChart_balanced _ _ _ _ _ _ _ _ _ _ finite
  have hρ : 0 < ρ := zero_lt_one.trans_le C.data.C.rho_ge_one
  have hGram : 0 < cg := C.wideCalc.cΓ_pos.trans_le (le_max_right _ _)
  let wind (part : HmsosSampledShellWindingPart) (r : ℕ) :=
    ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
      hmsosSampledShell_vacuumWindingTaylorCoefficient Γ Q.cutoff Q.matched.normalizedShells
        Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel
        (finiteVolumeBBFFlavorTwist Q.cutoff.shell.p θ) j ρ cg part d (Subtype.val ∘ e) r
  refine ⟨wind .principal, wind .long, fun _ => rfl, fun _ => rfl, ?_⟩
  have hCore := hmsosSampledShell_vacuumOrder_eq_winding_of_measuredHistoryTable Γ Q.cutoff
    Q.matched.normalizedShells Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel
    τ hτ grid site G j hEig κ ρ cg hρ hGram (V j) hV (P j) A hTable
  dsimp only [wind, vacuumRow]
  simp only [hScale, ← hTwist]
  exact hCore

end TiltedIsing.Impl.Transfer

end
