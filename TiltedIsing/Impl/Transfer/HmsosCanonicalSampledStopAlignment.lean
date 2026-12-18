-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawInput
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledRetainedPrefix
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import all TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.Tactic.Linarith

/-! # Index and normalization on the physical sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann

/-- The public source comparison and the sampled determinant estimate use
the same normalization when their bulk scalars have the same real part
(Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem hmsosCanonicalSourceNormalization_eq_sampled (T : RGTorusShape)
    (D : FourierTorus → ℂ) {Δ Δ' : ℂ} (hΔ : Δ.re = Δ'.re) :
    hmsosCanonicalSourceNormalization T D Δ = rgDeletedDeterminantNormalization T D Δ' := by
  rw [hmsosCanonicalSourceNormalization_eq_of_re_eq T D hΔ]
  rfl

/-- Lift the dispersion of the normalization member to the real chart of
the same physical interaction (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem hmsosSampledNormalizationMember_dispersion
    {F : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember F)
    (k : ℝ × ℝ) :
    rgDressedFourierDispersion (F.physicalSetup M.param) (rgFourierProjection k) = M.chart.shell.D k := by
  rw [rgDressedFourierDispersion_projection, M.symbol_eq]

/-- The three densities of the shared-stop comparison give the scalar
on the normalization member's own interaction and sampled history
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledNormalizationMember_bulkScalar
    {F : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember F)
    (C : JetFlowConstants) :
    let D := M.chart
    let H := M.history
    letI := jetF54SamplingKernel D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let G := sourceRGIntegration D g
    let vacuum j := ∑' r, witnessLastModePlanarVacuumOrder D (g j) C.ρ
      (infraredScale D.shell j) C.cΓ r (G.flowInput D.shell A M.interaction j)
    M.ultravioletScalar + lastMode_sampledQuadraticDensity D H + (∑' j, vacuum j) =
      lastMode_sampledBulkScalar D M.interaction H C.ρ C.cΓ M.ultravioletScalar := by
  dsimp only [lastMode_sampledBulkScalar]
  exact add_right_comm _ _ _

/-- The sourced prefix counts the bare annulus. Its rescaling reads the
causal normalization at `G.J - 1`, and the stop bound in the comparison
uses one further dyadic step after `G.J`. The latter has lower constant
`lo / 2` for the stop with constant `lo` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledPrefix_stopIndices {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (D : InfraredShellData) {d m : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d m) (hJ : G.J = S.J + 1) (lo : ℝ)
    (hlo : lo ≤ (T.scale : ℝ) * infraredScale D (S.J + 1))
    (hhi : (T.scale : ℝ) * infraredScale D (S.J + 1) ≤ 2 * lo) :
    G.J - 1 = S.J ∧
      lo / 2 ≤ (T.scale : ℝ) * infraredScale D (G.J + 1) ∧
      (T.scale : ℝ) * infraredScale D (G.J + 1) ≤ 2 * (lo / 2) := by
  rw [hJ, Nat.add_sub_cancel, infraredScale_succ D (S.J + 1), ← mul_div_assoc]
  exact ⟨rfl, by linarith only [hlo], by linarith only [hhi]⟩

/-- The discarded part of the finite sourced Gaussian prefix uses the same
shell indices as the bulk sampled recursion. The bare annulus is shell `0`
on both sides. The finite step and bulk multiplier at index `j + 1` use
the normalization data at `j`, with the outgoing field change made
explicit in the finite moment (§5.5.1 [`sec:bulk-sources`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem HmsosCanonicalSampledDiscardedInputs.steps_eq_causalShells
    {d n : ℕ} {D : AdaptedInfraredCutoffData} {H : SourceCriticalHistory}
    {F : FiniteTorusPrescribedHistory} {G : HmsosCanonicalSampledSourcePrefix d n}
    {S : HmsosCanonicalSampledSplitGaussian n} {ω : Fin n → Fin 2} {q : Fin n → ℝ × ℝ}
    {active : ℕ → Finset (Fin n)}
    (I : HmsosCanonicalSampledDiscardedInputs D
      (criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)) F G S ω q active) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    (∀ U, S.discardedStep 0 U = finiteVolumeShellMoment
      (Matrix.diagonal fun i => g 0 (ω i) (q i)) LinearMap.id
      (finiteVolumeActiveModeProjection (active 1)) U) ∧
    ∀ j, j + 1 < G.J → ∀ U,
      let K := movingSlowJetKernel fun i => if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
        else -(R.z (j + 1) : ℂ) * linearDispersion D.shell (ω i) (q i)
      S.discardedStep (j + 1) U = finiteVolumeShellMoment
        (F.fieldScale j ^ 2 • Matrix.diagonal fun i => g (j + 1) (ω i) (q i)) LinearMap.id
        (F.fieldScale j • finiteVolumeActiveModeProjection (active (j + 2))) (U * bilinearExp n K) := by
  intro R Dh g
  refine ⟨I.step_bare, ?_⟩
  intro j hj U
  simpa only [g, Dh, criticalCausalShells, criticalAbsorbedShell_halfCutoff, Complex.ofReal_eq_zero]
    using (I.steps j hj).2 U

end TiltedIsing.Impl.Transfer

end
