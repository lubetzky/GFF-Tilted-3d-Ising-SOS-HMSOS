-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingReadoutRevised
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTaylor

/-! # Signed retained common lifts for the scalar shell row -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed scalar identity on the retained input cutoff. The argument
`quotient` is the source-dependent vacuum row of the periodized ordinary
and marked inputs, with its empty-source row subtracted. The two signed
readouts are fixed by the principal and nonprincipal common lifts. -/
@[expose] def HmsosSampledFiniteVacuumRetainedCommonLiftAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (w : LiquidHoneycombWeights)
    (hw : w ∈ W.weights) (T : RGTorusShape) (y : Fin 3 → ℂ) (j d : ℕ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (quotient principal long : ℕ → ℂ) : Prop :=
  let C := h.data
  let Q := B.bulk β hlarge hβ ξ hξ w hw
  letI := Q.ord
  let D := Q.cutoff
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
  let cg := max C.data.C.cΓ C.wideCalc.cΓ
  let term := sourceRGRunningVacuumTerm D Q.matched.normalizedShells Q.matched.prescribedHistory
    Q.matched.initialInteraction (coefficientRgFirstStepSourceField Q.kernel D.shell.p) j A
  let retained (r : ℕ) := ∑' u,
    if ∃ i, 2 * d < (⟨r, u⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2 then
      0 else term ⟨r, u⟩
  let coef := hmsosSampledShell_vacuumWindingTaylorCoefficient Γ D Q.matched.normalizedShells
    Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel τ j C.data.C.ρ cg
  let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
    ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) * coef part d (Subtype.val ∘ e) r
  (∀ r, principal r = read .principal r) ∧
    (∀ r, long r = read .long r) ∧
    ∀ r, quotient r - retained r = principal r + long r

end TiltedIsing.Impl.Transfer

end
