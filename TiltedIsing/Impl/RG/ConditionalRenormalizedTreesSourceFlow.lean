-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
public import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import TiltedIsing.Impl.RG.JetKernelClassOperations

/-! # Prescribed-history source recursion, Theorem 5.17 [`thm:conditional-renormalized-trees`]

The values are compared as classes of effective interactions. The
representatives here implement the Wick cumulant and subtract the actual
zero-momentum Taylor polynomial. The prescription retains the normalized
shells and field ratios as prescribed inputs of the bridge theorem.
-/

public section

namespace TiltedIsing.Impl.RG

/-- Shell multipliers in the prescribed normalized fields. The
shell and differentiated Gram estimates in Theorem 5.17 [`thm:conditional-renormalized-trees`] are
conditions to check for these multipliers. -/
abbrev SourceRGNormalizedShells := ℕ → Fin 2 → (ℝ × ℝ) → ℂ

/-- The source-localized remainder is exactly `(1 - L)` in the same
momentum and field units as its argument. -/
@[expose] noncomputable def sourceRGRemainder
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (K : JetKernel p) : JetKernel p :=
  K.add ((JetKernel.localize p s (K.localReadout s)).smul (-1))

/-- The signed Wick series determined by the supplied Fourier
multipliers, using the exact exponential symmetry factors. -/
@[expose] noncomputable def sourceRGIntegration
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) :
    JetKernelIntegration D.shell.p :=
  jetKernelCanonicalIntegration (fun k => jetKernelOneStepShellPairingData D.shell.p
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (shells k w))))

/-- Unnormalized logarithm of Gaussian integration against the given
normalized-coordinate shell. Its one-input carry, contracted
one-input term and higher cumulants are all included. -/
@[expose] noncomputable def sourceRGGaussianStep
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (j : ℕ) (V : JetKernel D.shell.p) : JetKernel D.shell.p :=
  (sourceRGIntegration D shells).integration j V

/-- Representatives before selecting the next prescribed local
coefficients. At zero use the actual initial action. At each later
scale integrate the previous prescribed local part plus the actual
remainder, then change the field units by the prescribed ratio. -/
@[expose] noncomputable def sourceRGIntegratedKernel
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) :
    ℕ → JetKernel D.shell.p
  | 0 => V₀
  | j + 1 =>
    let s := infraredScale D.shell j
    let V := (JetKernel.localize D.shell.p s (H.localCoefficients j)).add
      (sourceRGRemainder s (sourceRGIntegratedKernel D shells H V₀ j))
    (sourceRGGaussianStep D shells j V).normalize (H.normalization j)

/-- The integrated action in the remaining slow momentum region.
Its local part is extracted using the class operation
`SourceRGAction.localPart`. -/
@[expose] noncomputable def sourceRGIntegratedAction
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ) :
    SourceRGAction D j :=
  Quotient.mk (sourceRGActionSetoid D j) (sourceRGIntegratedKernel D shells H V₀ j)

/-- The history carries the local part in scale-j units. The
propagated part at the output contains the engineering factor
for the relevant jet and the normalization factor per field pair. -/
@[expose] noncomputable def sourceRGPropagatedLocalPart (H : JetKernelPrescribedHistory)
    (j : ℕ) : JetLocalCoefficients :=
  ⟨fun w => (2 / H.normalization j) * (H.localCoefficients j).nu w,
    fun w a => (H.localCoefficients j).slope w a / H.normalization j,
    (H.localCoefficients j).quartic / (H.normalization j) ^ 2⟩

/-- The generated increment at one shell, with the propagated
local part subtracted in output units. -/
@[expose] noncomputable def sourceRGGeneratedBeta
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ) :
    JetLocalCoefficients :=
  SourceRGAction.betaIncrement (sourceRGIntegratedAction D shells H V₀ (j + 1))
    (sourceRGPropagatedLocalPart H j)

/-- The exact corrections of §5.4.2 [`sec:critical-flow`]. The relevant and marginal
components subtract the engineering transport without field
renormalization. The quartic component subtracts the input quartic. -/
@[expose] noncomputable def sourceRGCriticalBeta
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ) :
    JetLocalCoefficients :=
  SourceRGAction.betaIncrement (sourceRGIntegratedAction D shells H V₀ (j + 1))
    ⟨fun w => 2 * (H.localCoefficients j).nu w, (H.localCoefficients j).slope,
      (H.localCoefficients j).quartic⟩

/-- In unrescaled fields the quartic contribution is the actual
output jet less the incoming quartic coefficient. -/
@[expose] noncomputable def sourceRGUnrescaledQuarticContribution
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ) : ℂ :=
  let s := infraredScale D.shell j
  let V := (JetKernel.localize D.shell.p s (H.localCoefficients j)).add
    (sourceRGRemainder s (sourceRGIntegratedKernel D shells H V₀ j))
  (sourceRGGaussianStep D shells j V).symbol 3 id 0 - (H.localCoefficients j).quartic

/-- Subtracting the incoming quartic after the field rescaling yields
the normalized reference beta formula when applied to a pure reference
history with `ζ = 1 + z` (§5.4.1 [`sec:infrared-scales`]). This identity uses the
computed quartic jet in the given shells. -/
theorem sourceRGCriticalBeta_quartic_formula
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ) :
    (sourceRGCriticalBeta D shells H V₀ j).quartic =
      ((H.localCoefficients j).quartic +
        sourceRGUnrescaledQuarticContribution D shells H V₀ j) /
          (H.normalization j) ^ 2 - (H.localCoefficients j).quartic := by
  unfold sourceRGCriticalBeta SourceRGAction.betaIncrement sourceRGIntegratedAction
    sourceRGUnrescaledQuarticContribution SourceRGAction.localPart
  simp only [Quotient.liftOn_mk, sourceRGIntegratedKernel, JetKernel.localReadout,
    JetKernel.symbol_normalize]
  rw [show (3 + 1) / 2 = (2 : ℕ) by decide, inv_pow, div_eq_mul_inv]
  ring

end TiltedIsing.Impl.RG
