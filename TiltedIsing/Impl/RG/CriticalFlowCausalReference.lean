-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalShells

/-! # Scalar history from the pure reference interaction, §5.4.1 [`sec:infrared-scales`] -/

public section
namespace TiltedIsing.Impl.RG

/-- Cumulative normalization just before step j, given the history of
scalar jets already integrated into the slow covariance. -/
@[expose] def criticalCumulativeNormalization (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => criticalCumulativeNormalization z j * (1 + z (j + 1))

/-- Normalization uses only the scalar jets through the current index. -/
theorem criticalCumulativeNormalization_congr_prefix
    {z z' : ℕ → ℝ} (j : ℕ) (h : ∀ k ≤ j, z k = z' k) :
    criticalCumulativeNormalization z j = criticalCumulativeNormalization z' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [criticalCumulativeNormalization, criticalCumulativeNormalization, h _ le_rfl,
      ih (fun k hk => h k (Nat.le_succ_of_le hk))]

/-- Gaussian integration at a fixed step depends on the shell only at that step. -/
theorem sourceRGGaussianStep_congr_shell
    (D : AdaptedInfraredCutoffData) {g g' : SourceRGNormalizedShells}
    (j : ℕ) (h : g j = g' j) (V : JetKernel D.shell.p) :
    sourceRGGaussianStep D g j V = sourceRGGaussianStep D g' j V := by
  simp only [sourceRGGaussianStep, sourceRGIntegration, JetKernelIntegration.integration,
    JetKernelIntegration.selfPart, JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration,
    h]

/-- The integrated input action at step j uses only earlier steps. -/
theorem sourceRGIntegratedKernel_congr_prefix
    (D : AdaptedInfraredCutoffData) {g g' : SourceRGNormalizedShells}
    {H H' : JetKernelPrescribedHistory} (V₀ : JetKernel D.shell.p) (j : ℕ)
    (hg : ∀ k < j, g k = g' k)
    (hH : ∀ k < j, H.localCoefficients k = H'.localCoefficients k)
    (hζ : ∀ k < j, H.normalization k = H'.normalization k) :
    sourceRGIntegratedKernel D g H V₀ j = sourceRGIntegratedKernel D g' H' V₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : j < j + 1 := Nat.lt_succ_self j
    simp only [sourceRGIntegratedKernel, hH j hj, hζ j hj,
      ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))
        (fun k hk => hH k (Nat.lt_succ_of_lt hk))
        (fun k hk => hζ k (Nat.lt_succ_of_lt hk))]
    rw [sourceRGGaussianStep_congr_shell D j (hg j hj)]

/-- The prescribed pure reference history. Its local endpoints are quartic,
and its output fields are normalized by the next scalar jet. -/
@[expose] def criticalPureReferenceHistory (quartics z : ℕ → ℝ) : JetKernelPrescribedHistory :=
  ⟨fun j => ⟨0, 0, quartics j⟩, fun j => 1 + (z (j + 1) : ℂ)⟩

/-- The actual unrescaled pure reference output, before extracting the
scalar or rescaling the fields. The initial irrelevant remainder is zero. -/
@[expose] noncomputable def criticalReferenceUnrescaled
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics z : ℕ → ℝ) (j : ℕ) : JetKernel D.shell.p :=
  let g := criticalCausalShells D initial z (criticalCumulativeNormalization z) true
  let H := criticalPureReferenceHistory quartics z
  let s := infraredScale D.shell j
  sourceRGGaussianStep D g j
    ((JetKernel.localize D.shell.p s (H.localCoefficients j)).add
      (sourceRGRemainder s (sourceRGIntegratedKernel D g H (JetKernel.zero D.shell.p) j)))

/-- Both unrescaled jets are causal since the ratio at step j only
normalizes the output, after the two jets have been read. -/
theorem criticalReferenceUnrescaled_congr_prefix
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    {quartics quartics' z z' : ℕ → ℝ} (j : ℕ)
    (hquartics : ∀ k ≤ j, quartics k = quartics' k) (hz : ∀ k ≤ j, z k = z' k) :
    criticalReferenceUnrescaled D initial quartics z j =
      criticalReferenceUnrescaled D initial quartics' z' j := by
  let g := criticalCausalShells D initial z (criticalCumulativeNormalization z) true
  let g' := criticalCausalShells D initial z' (criticalCumulativeNormalization z') true
  have hg (k : ℕ) (hk : k ≤ j) : g k = g' k :=
    criticalCausalShells_congr_prefix D initial true k
      (fun l hl => hz l (hl.trans hk))
      (fun l hl => criticalCumulativeNormalization_congr_prefix l
        (fun i hi => hz i ((hi.trans hl).trans hk)))
  have hU := sourceRGIntegratedKernel_congr_prefix D (JetKernel.zero D.shell.p) j
    (H := criticalPureReferenceHistory quartics z) (H' := criticalPureReferenceHistory quartics' z')
    (fun k hk => hg k hk.le)
    (fun k hk => by simp only [criticalPureReferenceHistory, hquartics k hk.le])
    (fun k hk => by simp only [criticalPureReferenceHistory, hz (k + 1) (Nat.succ_le_of_lt hk)])
  dsimp only [criticalReferenceUnrescaled]
  rw [hU, sourceRGGaussianStep_congr_shell D j (hg j le_rfl)]
  simp only [criticalPureReferenceHistory, hquartics j le_rfl]
  rfl

/-- Extend a finite history to call the full-history implementation.
The unrescaled output is independent of the extension. -/
@[expose] def criticalExtendPrefix {j : ℕ} (x : Fin (j + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < j + 1 then x ⟨k, hk⟩ else 0

/-- The unrescaled output restricted to the fields left after shell `j`.
Its scalar and quartic coefficients are read through the action class. -/
@[expose] noncomputable def criticalReferenceOutputAction
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics z : ℕ → ℝ) (j : ℕ) : SourceRGAction D (j + 1) :=
  Quotient.mk _ (criticalReferenceUnrescaled D initial quartics z j)

/-- The scalar kinetic coefficient of a source action. -/
@[expose] noncomputable def criticalReferenceActionScalar
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D (j + 1)) : ℝ :=
  (U.localPart.slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re

/-- In the reference sector the generated kinetic term is +z L.
Read its real scalar using the plus-flavor slope in the first direction.
Invertibility of the linearization makes that direction nonzero.
The identification with the whole generated linear jet uses the
scalar form of the reference self-energy, as in GMT20 (6.42). -/
@[expose] noncomputable def criticalReferenceScalarReadout
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : JetKernel D.shell.p) : ℝ :=
  (((U.localReadout (infraredScale D.shell (j + 1))).slope 0 0) /
    linearDispersion D.shell 0 (jetMomentumBasis 0)).re

/-- The local readout computes the class-level coefficient on any representative. -/
theorem criticalReferenceActionScalar_mk
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : JetKernel D.shell.p) :
    criticalReferenceActionScalar D j (Quotient.mk _ U) =
      criticalReferenceScalarReadout D j U := rfl

/-- The normalized derivative in the first coordinate recovers the
scalar whenever the reference quadratic jet is a scalar kinetic term. -/
theorem criticalReferenceScalarReadout_eq_of_scalarJet
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : JetKernel D.shell.p) (z : ℝ)
    (hz : (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 =
      (z : ℂ) * linearDispersion D.shell 0 (jetMomentumBasis 0)) :
    criticalReferenceScalarReadout D j U = z := by
  have hL : linearDispersion D.shell 0 (jetMomentumBasis 0) ≠ 0 := by
    intro h
    have h' : D.shell.differential 0 (jetMomentumBasis 0) =
        D.shell.differential 0 0 := by rw [map_zero]; exact h
    have he := (D.shell.differential_bijective 0).1 h'
    simp [jetMomentumBasis] at he
  unfold criticalReferenceScalarReadout
  rw [hz, mul_div_cancel_right₀ _ hL, Complex.ofReal_re]

/-- The pure reference scalar evaluated from the finite input history. -/
@[expose] noncomputable def criticalPhysicalNormalizationJet
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) : ReferenceNormalizationJet where
  lambda := quartics
  scalarJet j l z := criticalReferenceActionScalar D j
    (criticalReferenceOutputAction D initial (criticalExtendPrefix l) (criticalExtendPrefix z) j)

/-- The scalar sequence determined by the finite history recurrence. -/
@[expose] noncomputable def criticalScalarHistory (J : ReferenceNormalizationJet) : ℕ → ℝ
  | 0 => 0
  | j + 1 => J.scalarJet j (fun i => J.lambda i) (fun i => criticalScalarHistory J i)
termination_by n => n
decreasing_by exact i.isLt

/-- For every real quartic prescription the scalar recurrence has a
causal history. Smallness bounds are needed for the ensuing division. -/
@[expose] noncomputable def criticalCausalNormalization (J : ReferenceNormalizationJet) :
    ReferenceNormalizationRecursion J where
  z := criticalScalarHistory J
  Z := criticalCumulativeNormalization (criticalScalarHistory J)
  z_zero := by rw [criticalScalarHistory]
  Z_zero := rfl
  step j := ⟨by rw [criticalScalarHistory], rfl⟩

/-- Real unrescaled quartic contribution, on the same finite input
history and in the same pre-absorption units as the scalar jet. -/
@[expose] noncomputable def criticalReferenceQuarticJet
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (j : ℕ) (l z : Fin (j + 1) → ℝ) : ℝ :=
  (criticalReferenceOutputAction D initial (criticalExtendPrefix l)
    (criticalExtendPrefix z) j).localPart.quartic.re - l (Fin.last j)

end TiltedIsing.Impl.RG
