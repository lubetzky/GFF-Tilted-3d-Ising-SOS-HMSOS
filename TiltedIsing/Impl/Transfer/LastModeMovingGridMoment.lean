-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
public import TiltedIsing.Impl.Transfer.LastModeMovingGridLog
import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory

/-! # The discarded moment on the shifted flavour grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

private theorem lastMode_unnormalizedHistory_smul {n : ℕ}
    (C : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (f : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (A : ℕ → Algebra n)
    (X : Algebra n) (u : ℂ) (J : ℕ) :
    witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A (u • X) J =
      u • witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J := by
  induction J with
  | zero => rfl
  | succ j ih =>
    simp only [witnessUnnormalizedShellHistory, ih, smul_mul_assoc,
      finiteVolumeShellMoment, map_smul]

/-- The short displacement used to select a retained mode is the chart
displacement used in the shell covariance and quadratic logarithm. This
identifies the stopping plateau in the two readouts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.selectedChartDifference_eq_of_short
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ν : Fin 2)
    (hmode : rgFourierProjection (p ν + S.q ν) = S.mode ν)
    (hshort : ‖S.q ν‖ < Real.pi) :
    physicalTorusChartDifference
      (S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (p ν) =
      S.q ν := by
  let k := S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))
  let q := S.q ν
  change rgFourierProjection (p ν + q) = rgFourierProjection k at hmode
  have periodDifference (x y : ℝ)
      (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) :
      ∃ m : ℤ, y = x + 2 * Real.pi * (m : ℝ) := by
    have hzero : ((y - x : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, ← h, sub_self]
    obtain ⟨m, hm⟩ := ((AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hzero)
    rw [zsmul_eq_mul] at hm
    exact ⟨m, by linarith only [hm, mul_comm (m : ℝ) (2 * Real.pi)]⟩
  obtain ⟨a, ha⟩ := periodDifference (p ν + q).1 k.1 (congrArg Prod.fst hmode)
  obtain ⟨b, hb⟩ := periodDifference (p ν + q).2 k.2 (congrArg Prod.snd hmode)
  have hk : k = p ν + q + (2 * Real.pi * (a : ℝ), 2 * Real.pi * (b : ℝ)) :=
    Prod.ext ha hb
  have h₁ : |q.1| < Real.pi :=
    (show ‖q.1‖ ≤ ‖q‖ from le_max_left _ _).trans_lt hshort
  have h₂ : |q.2| < Real.pi :=
    (show ‖q.2‖ ≤ ‖q‖ from le_max_right _ _).trans_lt hshort
  change physicalTorusChartDifference k (p ν) = q
  rw [hk, physicalTorusChartDifference_addPeriod]
  exact physicalTorusChartDifference_add_interior_shell _ _
    (abs_lt.mp h₁).1 (abs_lt.mp h₁).2 (abs_lt.mp h₂).1 (abs_lt.mp h₂).2

set_option backward.isDefEq.respectTransparency false in
/-- The actual discarded moment is the masked terminal Gaussian on the
shifted flavour grid. An initial polynomial specified by its restriction
can carry the ultraviolet scalar separately: the scalar factors out of
all the shell moments and the terminal contraction. This accounts for the
Gaussian logarithms and the initial scalar in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem LastModeMovingCoordinates.discardedMoment_eq_gridHistory_of_initialRestriction
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
        (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge),
      sourceFastSetup S.family S.member = M.physical →
      M.infrared.shell.chi = M.physical.chi →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν) →
      (∀ ν, ‖S.q ν‖ < Real.pi) →
      (∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      (∀ j < S.J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∃ ω : Fin S.discarded → Fin 2,
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
        (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) ∧
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (X : Algebra d) (C₀ : ℂ),
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let cutoff j q := (adaptedInfraredCutoff M.infrared j q : ℂ)
      let L ν := linearDispersion M.infrared.shell ν
      let R ν q := localDispersion M.infrared.shell ν q - L ν q
      let displacement i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let logSum := ∑ j ∈ Finset.range S.J, ∑ i,
        lastModeGridQuadraticLog M.infrared (Z j) (z j) j (ω i) (displacement i)
      let g j ν q := M.torusHistory.fieldScale j ^ 2 *
        criticalAbsorbedShell M.infrared j (Z j) (z j) false ν q
      let c j ν q := if cutoff j q = 0 then 0 else -(z j : ℂ) * L ν q
      let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
      let A j := bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid (c j))
      let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
        M.torusHistory.fieldScale j • LinearMap.id
      let terminal ν q := (Z S.J : ℂ) * (cutoff S.J q / ((Z S.J : ℂ) * L ν q + R ν q))
      let terminalCov := Matrix.diagonal fun a : Fin d =>
        if a ∈ Finset.univ.image e then terminal (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a))
        else 0
      S.discardedInitial D β ξ hT w F 0 =
        Complex.exp C₀ • ExteriorAlgebra.map (lastModeGridRestriction e) X →
      S.discardedMoment D β ξ hT w F 0 =
        Complex.exp (C₀ + logSum) * gaussianCovarianceFunctional terminalCov
          (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X S.J) := by
  obtain ⟨ε, _, hε, _, h⟩ :=
    lastMode_movingDiscardedMoment_eq_stoppedShellHistory_of_smallRatios
      (D := D) (ξ := ξ) (M := M)
  refine ⟨ε, hε, fun {T} hT {y} S F hP hχ hNear hmode hshort hplateau hratio => ?_⟩
  obtain ⟨ω, hActive, _, _, _, hMoment⟩ := h hT S F hP hχ hNear hratio
  refine ⟨ω, hActive, ?_⟩
  intro d grid X C₀ Γ τ e Z z cutoff L R displacement logSum g c C A f terminal terminalCov hInitial
  let proj := ExteriorAlgebra.map (lastModeGridRestriction e)
  let W := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X
  let Csmall j := Matrix.diagonal fun i => g j (ω i) (displacement i)
  let Asmall j := bilinearForm S.discarded (movingSlowJetKernel fun i => c j (ω i) (displacement i))
  let fsmall (j : ℕ) : GeneratorSpace S.discarded →ₗ[ℂ] GeneratorSpace S.discarded :=
    M.torusHistory.fieldScale j • LinearMap.id
  let terminalSmall := Matrix.diagonal fun i => terminal (ω i) (displacement i)
  have hProj : proj (W S.J) =
      witnessUnnormalizedShellHistory Csmall (fun _ => LinearMap.id) fsmall Asmall (proj X) S.J :=
    S.discardedGridRestriction_unnormalizedHistory M ω hP hχ hActive
      (fun j hj ν => by
        rw [S.selectedChartDifference_eq_of_short M.infrared.shell.p ν (hmode ν) (hshort ν)]
        exact hplateau j hj ν) grid X
  have hTerminal : gaussianCovarianceFunctional terminalCov (W S.J) =
      gaussianCovarianceFunctional terminalSmall (proj (W S.J)) :=
    S.discardedGridRestriction_terminalGaussian M ω grid (W S.J)
  have hCov : (fun j => M.torusHistory.fieldScale j ^ 2 •
      Matrix.diagonal (fun i => criticalAbsorbedShell M.infrared j (Z j) (z j) false
        (ω i) (displacement i))) = Csmall :=
    funext fun _ => (Matrix.diagonal_smul _ _).symm
  have hlog : logSum = ∑ j ∈ Finset.range S.J, ∑ i, Complex.log
      (1 + (z j : ℂ) * cutoff j (displacement i) * L (ω i) (displacement i) /
        (L (ω i) (displacement i) + R (ω i) (displacement i) / (Z j : ℂ))) := by
    dsimp only [logSum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact ite_eq_right (lastMode_discardedChartDifference_ne_zero M S hNear i (ω i))
  have hActual : S.discardedMoment D β ξ hT w F 0 =
      Complex.exp logSum * gaussianCovarianceFunctional terminalSmall
        (witnessUnnormalizedShellHistory Csmall (fun _ => LinearMap.id) fsmall Asmall
          (S.discardedInitial D β ξ hT w F 0) S.J) := by
    rw [← hCov, hlog]
    exact hMoment
  rw [hActual, hInitial, lastMode_unnormalizedHistory_smul, ← hProj, map_smul, smul_eq_mul,
    ← hTerminal, Complex.exp_add]
  ring

end TiltedIsing.Impl.Transfer
