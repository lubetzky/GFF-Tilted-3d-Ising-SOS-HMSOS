-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldFirstShellCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationBoundary

/-! # The absorbed finite torus polynomial at the incoming UV boundary -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Dimers Grassmann Lozenge Transfer Weak51

/-- The quadratic still present after absorbing the UV contraction on
the compensated grid. Its input support and the exact native remaining
cutoff are each imposed before entering the ordered site table. -/
@[expose] noncomputable def preparedUVResidualDiagonal {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (i : Fin G.modes) : ℂ :=
  let D := physicalNativeShellChart (movingNativeChart O)
  let q A := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist A) ∘ G.grid
  if i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧
      i ∈ coefficientRgRetainedCutoffModes D (if j = 0 then 0 else 1) (q D) then
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) /
        physicalTorusUVJetFactor G S O j i
  else 0

private theorem project_diagonal_bilinear {n : ℕ} (I : Finset (Fin n)) (a : Fin n → ℂ) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
        (bilinearForm n (Matrix.diagonal a)) =
      bilinearForm n (Matrix.diagonal fun i => if i ∈ I then a i else 0) := by
  simp only [bilinearForm, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    rw [show pair i i = ExteriorAlgebra.ι ℂ (blackVector i) *
      ExteriorAlgebra.ι ℂ (whiteVector i) from rfl]
    by_cases hi : i ∈ I <;>
      simp [hi, ExteriorAlgebra.map_apply_ι]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The physical UV incoming word has the absorbed connected
polynomial and the same residual diagonal as the raw quotient seed.
The determinant is removed by incoming vacuum normalization. The
residual survives at source order zero. -/
theorem preparedInteraction_zero_eq_absorbed_and_residual
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (V : JetKernel (movingNativeChart O).shell.p)
    (hFactors : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let A := movingNativeChart O
    let Y := physicalTorusUVAbsorbedSiteField D β ξ hT G S O cut r out X 0
    let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r out E
    GrassmannEven Y → grassmannScalarPart G.modes Y ≠ 0 →
      preparedInteraction G A V Z 0 X =
        bilinearForm G.modes (Matrix.diagonal (preparedUVResidualDiagonal G S O 0)) +
          connected G Y := by
  intro A Y Z hEven hVac
  let N := physicalNativeShellChart A
  let P := G.projection N 0
  let q B := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist B) ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 (q O)
  let a (i : Fin G.modes) := if i ∈ I then
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) else 0
  let den := physicalTorusUVJetFactor G S O 0
  let K := Matrix.diagonal fun i => a i / den i
  let J := ExteriorAlgebra.map P (bilinearForm G.modes K)
  have hsplit : Z X = (∏ i, den i) • (ExteriorAlgebra.map P (bilinearExp G.modes K) * Y) := by
    have h := physicalTorusUVFields_eq_absorbedSite_of_jetFactors D β ξ hT G S O cut r out
      (jetFlowLocalEncode (V.localReadout (infraredScale A.shell 0))) E X 0 hFactors
    dsimp only [Z, den, P, K, a, I, N, A, q, Y, physicalTorusUVAbsorbedSiteField,
      physicalTorusUVRetainedSiteMap]
    simp only [ite_eq_left (rfl : (0 : Fin 2) = 0), if_true] at h ⊢
    exact h
  have hnil : IsNilpotent (bilinearForm G.modes K) := ⟨_, bilinearForm_pow_eq_zero K⟩
  have hExp : ExteriorAlgebra.map P (bilinearExp G.modes K) = IsNilpotent.exp J := by
    rw [bipartiteBilinearExp_eq_nilpotent_exp, IsNilpotent.map_exp hnil]
  have hJ : J = bilinearForm G.modes (Matrix.diagonal (preparedUVResidualDiagonal G S O 0)) := by
    change ExteriorAlgebra.map (finiteVolumeActiveModeProjection
      (coefficientRgRetainedCutoffModes N 0 (q N))) (bilinearForm G.modes K) = _
    rw [show K = Matrix.diagonal (fun i => a i / den i) from rfl, project_diagonal_bilinear]
    congr 2
    funext i
    by_cases hi : i ∈ I <;>
      by_cases hj : i ∈ coefficientRgRetainedCutoffModes N 0 (q N) <;>
      simp [a, den, I, N, A, q, preparedUVResidualDiagonal, hi, hj]
  change connected G (Z X) = _
  rw [hsplit, hExp, connected_smul G _
    (Finset.prod_ne_zero_iff.mpr fun i _ => hFactors i)]
  exact (vacuumNormalizedConnected_exp_mul J Y (hnil.map (ExteriorAlgebra.map P))
    (map_even _ (bilinearForm_even K)) hEven hVac).trans (congrArg (· + connected G Y) hJ)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

