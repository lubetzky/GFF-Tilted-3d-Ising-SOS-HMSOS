-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGrid
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic

/-! # The matched shell history on the discarded grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- Project both colours along a mode inclusion, setting all other fields to
zero. The output fields are in the order of the inclusion. -/
@[expose] noncomputable def lastModeGridRestriction {m d : ℕ} (e : Fin m → Fin d) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace m :=
  firstStepGaussianLinearGeneratorMap
    (fun j i => if e i = j then 1 else 0) (fun j i => if e i = j then 1 else 0)

private theorem lastModeGridRestriction_pair {m d : ℕ} (e : Fin m → Fin d)
    (he : Function.Injective e) (j : Fin d) :
    ExteriorAlgebra.map (lastModeGridRestriction e) (pair j j) =
      ∑ i, if e i = j then pair i i else 0 := by
  classical
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp only [lastModeGridRestriction, pair,
      show @psiB = (fun n k => ExteriorAlgebra.ι ℂ (@blackVector n k)) from rfl,
      show @psiW = (fun n k => ExteriorAlgebra.ι ℂ (@whiteVector n k)) from rfl,
      map_mul, ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, he.eq_iff, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hn (i : Fin m) : e i ≠ j := fun h => hj ⟨i, h⟩
    simp only [lastModeGridRestriction, pair,
      show @psiB = (fun n k => ExteriorAlgebra.ι ℂ (@blackVector n k)) from rfl,
      show @psiW = (fun n k => ExteriorAlgebra.ι ℂ (@whiteVector n k)) from rfl,
      map_mul, ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, hn, ite_false, zero_smul,
      Finset.sum_const_zero, map_zero, mul_zero]

private theorem lastModeGridRestriction_diagonal {m d : ℕ} (e : Fin m → Fin d)
    (he : Function.Injective e) (c : Fin d → ℂ) :
    ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal c)) =
      bilinearForm m (Matrix.diagonal (c ∘ e)) := by
  classical
  have hdiag {n : ℕ} (a : Fin n → ℂ) :
      bilinearForm n (Matrix.diagonal a) = ∑ i, a i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [hdiag, hdiag, map_sum]
  simp only [map_smul, lastModeGridRestriction_pair e he, Finset.smul_sum, smul_ite,
    smul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Function.comp_apply]

/-- The ultraviolet compensating quadratic polynomial on the shifted
grid restricts to the actual moving first-step jet. Each grid entry is
evaluated at the physical momentum belonging to its inverse character
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridRestriction_compensatingJet
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
    let P := sourceFastSetup S.family S.member
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    ExteriorAlgebra.map (lastModeGridRestriction e) (bilinearForm d (Matrix.diagonal a)) =
      bilinearForm S.discarded (movingSlowJetKernel
        fun i => witnessMovingCompensatingJet P (S.discardedMomentum i)) := by
  intro P e a
  rw [lastModeGridRestriction_diagonal e
    (grid.symm.injective.comp (S.discardedGridEmbedding ω).injective)]
  apply congrArg (fun g : Fin S.discarded → ℂ => bilinearForm S.discarded (Matrix.diagonal g))
  funext i
  change witnessMovingCompensatingJet P
    (torusFirstStepActualModeMomentum y (grid (grid.symm (S.discardedGridEmbedding ω i))).2⁻¹) = _
  rw [Equiv.apply_symm_apply]
  simp only [LastModeMovingCoordinates.discardedGridEmbedding, Function.Embedding.coeFn_mk, inv_inv,
    LastModeMovingCoordinates.discardedMomentum]

/-- Restrict a diagonal quadratic form to the discarded shifted-grid modes
in the same order as the covariance (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridRestriction_bilinearForm
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (c : Fin 2 → (ℝ × ℝ) → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    ExteriorAlgebra.map (lastModeGridRestriction e)
      (bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid c)) =
      bilinearForm S.discarded (movingSlowJetKernel fun i =>
        c (ω i) (physicalTorusChartDifference (S.discardedMomentum i) (p (ω i)))) := by
  intro Γ τ e
  rw [finiteVolumeBBFGridCovariance, lastModeGridRestriction_diagonal e
    (grid.symm.injective.comp (S.discardedGridEmbedding ω).injective)]
  apply congrArg (fun a : Fin S.discarded → ℂ =>
    bilinearForm S.discarded (Matrix.diagonal a))
  funext i
  change c (grid (e i)).1 (finiteVolumeBBFGridMomentum Γ τ (grid (e i))) = _
  rw [show grid (e i) = S.discardedGridEmbedding ω i from grid.apply_symm_apply _]
  exact congrArg (c (ω i)) (S.discardedGridEmbedding_momentum p ω i)

/-- The actual gated quadratic correction in the matched stopped history
is the restriction of the same correction on the shifted flavour grid.
The cutoff is evaluated at the physical discarded displacement, including
when it vanishes (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridRestriction_correction
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (j : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let z := M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1
    let c (ν : Fin 2) (q : ℝ × ℝ) :=
      if (adaptedInfraredCutoff M.infrared j q : ℂ) = 0 then 0
      else -(z : ℂ) * linearDispersion M.infrared.shell ν q
    ExteriorAlgebra.map (lastModeGridRestriction e)
      (bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid c)) =
      bilinearForm S.discarded (movingSlowJetKernel fun i =>
        c (ω i) (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) := by
  intro Γ τ e z c
  exact S.discardedGridRestriction_bilinearForm M.infrared.shell.p ω grid c

private theorem lastModeGridRestriction_comp_inclusion {m d : ℕ} (e : Fin m → Fin d)
    (he : Function.Injective e) :
    (gaussianGeneratorMap e e).comp (lastModeGridRestriction e) =
      finiteVolumeActiveModeProjection (Finset.univ.image e) := by
  classical
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro k
  obtain ⟨j, rfl⟩ := (colorSumEquiv d).surjective k
  have hmem (i : Fin d) : i ∈ Finset.univ.image e ↔ i ∈ Set.range e := by
    simp [Set.mem_range]
  cases j with
  | inl j =>
    rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change gaussianGeneratorMap e e (lastModeGridRestriction e (blackVector j)) =
      finiteVolumeActiveModeProjection (Finset.univ.image e) (blackVector j)
    simp only [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black, map_sum,
      map_smul, gaussianGeneratorMap_black, finiteVolumeActiveModeProjection_black, hmem]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [he.eq_iff, ite_smul]
    · have hn (i : Fin m) : e i ≠ j := fun h => hj ⟨i, h⟩
      simp [hn, hj]
  | inr j =>
    rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change gaussianGeneratorMap e e (lastModeGridRestriction e (whiteVector j)) =
      finiteVolumeActiveModeProjection (Finset.univ.image e) (whiteVector j)
    simp only [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_white, map_sum,
      map_smul, gaussianGeneratorMap_white, finiteVolumeActiveModeProjection_white, hmem]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [he.eq_iff, ite_smul]
    · have hn (i : Fin m) : e i ≠ j := fun h => hj ⟨i, h⟩
      simp [hn, hj]

/-- An integration with diagonal noise supported on the discarded array
commutes with restriction in both colours. The field rescaling and the
unnormalized scalar coefficient are carried through the same moment map
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeGridRestriction_shellMoment {m d : ℕ} (e : Fin m → Fin d)
    (he : Function.Injective e) (g : Fin d → ℂ)
    (hg : ∀ j, j ∉ Set.range e → g j = 0) (t : ℂ) (X : Algebra d) :
    ExteriorAlgebra.map (lastModeGridRestriction e)
      (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id (t • LinearMap.id) X) =
      finiteVolumeShellMoment (Matrix.diagonal (g ∘ e)) LinearMap.id
        (t • LinearMap.id) (ExteriorAlgebra.map (lastModeGridRestriction e) X) := by
  let P := lastModeGridRestriction e
  let I := gaussianGeneratorMap e e
  let C := Matrix.diagonal g
  let u : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m := t • LinearMap.id
  let v : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
  have hP : P.comp v = u.comp P := by ext x; simp [u, v]
  have hprod : (LinearMap.id.prodMap P).comp (LinearMap.id.prod v) =
      LinearMap.id.prod (u.comp P) := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (LinearMap.congr_fun hP x)
  have hmap : ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id v X) =
      finiteVolumeShellMoment C LinearMap.id (u.comp P) X := by
    unfold finiteVolumeShellMoment
    have h := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C P)
      (ExteriorAlgebra.map (LinearMap.id.prod v) X)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hprod] at h
    exact h.symm
  rw [hmap, ← finiteVolumeShellMoment_diagonal_project_noise (Finset.univ.image e) g
    (fun j hj => hg j (by simpa [Set.mem_range] using hj))]
  rw [← lastModeGridRestriction_comp_inclusion e he, finiteVolumeShellMoment_restrict]
  unfold finiteVolumeShellMoment
  have hsplit : I.prod u = (gaussianExternalGeneratorMap e e).comp (LinearMap.id.prod u) := rfl
  rw [hsplit, ← ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply]
  have h := LinearMap.congr_fun (externalCovarianceFunctional_naturality (d := m) C e e)
    (ExteriorAlgebra.map (LinearMap.id.prod u) (ExteriorAlgebra.map P X))
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, C,
    Matrix.submatrix_diagonal _ _ he] using h

/-- The unnormalized history on the shifted flavour grid restricts to the
actual causal history used by the discarded moment. The terminal Gaussian
can therefore be applied to the restricted history, with the incoming
scalar retained in the initial polynomial (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridRestriction_unnormalizedHistory
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (hplateau : ∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j
      (physicalTorusChartDifference (S.momentum
        (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let Z := M.bulk.referenceNormalization
    let z j := Z (j + 1) / Z j - 1
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
    let g j ν q := M.torusHistory.fieldScale j ^ 2 *
      criticalAbsorbedShell M.infrared j (Z j) (z j) false ν q
    let c j (ν : Fin 2) (q : ℝ × ℝ) :=
      if (adaptedInfraredCutoff M.infrared j q : ℂ) = 0 then 0
      else -(z j : ℂ) * linearDispersion M.infrared.shell ν q
    let C₁ j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let C₂ j := Matrix.diagonal fun i => g j (ω i) (x i)
    let A₁ j := bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid (c j))
    let A₂ j := bilinearForm S.discarded (movingSlowJetKernel fun i => c j (ω i) (x i))
    ExteriorAlgebra.map (lastModeGridRestriction e)
      (witnessUnnormalizedShellHistory C₁ (fun _ => LinearMap.id)
        (fun j => M.torusHistory.fieldScale j • LinearMap.id) A₁ X S.J) =
      witnessUnnormalizedShellHistory C₂ (fun _ => LinearMap.id)
        (fun j => M.torusHistory.fieldScale j • LinearMap.id) A₂
        (ExteriorAlgebra.map (lastModeGridRestriction e) X) S.J := by
  intro Γ τ e Z z x g c C₁ C₂ A₁ A₂
  let P := lastModeGridRestriction e
  have he : Function.Injective e := grid.symm.injective.comp (S.discardedGridEmbedding ω).injective
  have hcov (j : ℕ) :
      Matrix.diagonal ((fun a => g j (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a))) ∘ e) =
        C₂ j := by
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    change g j (grid (e i)).1 (finiteVolumeBBFGridMomentum Γ τ (grid (e i))) = _
    rw [show grid (e i) = S.discardedGridEmbedding ω i from grid.apply_symm_apply _]
    exact congrArg (g j (ω i)) (S.discardedGridEmbedding_momentum M.infrared.shell.p ω i)
  have hzero (j : ℕ) (hj : j < S.J) (a : Fin d) (ha : a ∉ Set.range e) :
      g j (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a)) = 0 := by
    have ha' : grid a ∉ Set.range (S.discardedGridEmbedding ω) := by
      rintro ⟨i, hi⟩
      exact ha ⟨i, grid.injective ((grid.apply_symm_apply _).trans hi)⟩
    exact mul_eq_zero_of_right _ (S.absorbedShell_eq_zero_off_discardedGrid
      M ω hP hχ hActive hplateau (grid a) ha' j hj)
  have hcor (j : ℕ) : ExteriorAlgebra.map P (A₁ j) = A₂ j :=
    S.discardedGridRestriction_correction M ω grid j
  let W₁ := witnessUnnormalizedShellHistory C₁ (fun _ => LinearMap.id)
    (fun j => M.torusHistory.fieldScale j • LinearMap.id) A₁ X
  let W₂ := witnessUnnormalizedShellHistory C₂ (fun _ => LinearMap.id)
    (fun j => M.torusHistory.fieldScale j • LinearMap.id) A₂ (ExteriorAlgebra.map P X)
  change ExteriorAlgebra.map P (W₁ S.J) = W₂ S.J
  have h (k : ℕ) (hk : k ≤ S.J) : ExteriorAlgebra.map P (W₁ k) = W₂ k := by
    induction k with
    | zero => rfl
    | succ j ih =>
      change ExteriorAlgebra.map P
        (finiteVolumeShellMoment (C₁ j) LinearMap.id (M.torusHistory.fieldScale j • LinearMap.id)
          (W₁ j * IsNilpotent.exp (A₁ j))) =
        finiteVolumeShellMoment (C₂ j) LinearMap.id (M.torusHistory.fieldScale j • LinearMap.id)
          (W₂ j * IsNilpotent.exp (A₂ j))
      have hn : IsNilpotent (A₁ j) := ⟨_, bilinearForm_pow_eq_zero _⟩
      rw [show C₁ j = Matrix.diagonal (fun a =>
        g j (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a))) from rfl,
        lastModeGridRestriction_shellMoment e he _ (hzero j hk), hcov,
        map_mul, IsNilpotent.map_exp hn, hcor, ih (Nat.le_of_succ_le hk)]
  exact h S.J le_rfl

/-- A diagonal Gaussian on the discarded shifted-grid modes is the
Gaussian of the restricted polynomial. This applies to the bare and
normalized terminal cutoff conventions. -/
theorem LastModeMovingCoordinates.discardedGridRestriction_gaussian
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (p (ω i))
    gaussianCovarianceFunctional (Matrix.diagonal fun a =>
        if a ∈ Finset.univ.image e then g (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a)) else 0) X =
      gaussianCovarianceFunctional (Matrix.diagonal fun i => g (ω i) (x i))
        (ExteriorAlgebra.map (lastModeGridRestriction e) X) := by
  classical
  intro Γ τ e x
  let P := lastModeGridRestriction e
  let v : Fin d → ℂ := fun a =>
    if a ∈ Finset.univ.image e then g (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a)) else 0
  have he : Function.Injective e := grid.symm.injective.comp (S.discardedGridEmbedding ω).injective
  let E := Finset.univ.image e
  have hzero (a : Fin d) (ha : a ∉ E) : v a = 0 := by
    exact if_neg ha
  have hv : v ∘ e = fun i => g (ω i) (x i) := by
    funext i
    change (if e i ∈ Finset.univ.image e then
      g (grid (e i)).1 (finiteVolumeBBFGridMomentum Γ τ (grid (e i))) else 0) = _
    rw [if_pos (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), show grid (e i) = S.discardedGridEmbedding ω i from grid.apply_symm_apply _]
    exact congrArg (g (ω i)) (S.discardedGridEmbedding_momentum p ω i)
  change gaussianCovarianceFunctional (Matrix.diagonal v) X = _
  rw [← finiteVolumeActiveModeProjection_diagonal E v hzero,
    ← lastModeGridRestriction_comp_inclusion e he, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply]
  have h := LinearMap.congr_fun (gaussianCovarianceFunctional_naturality (Matrix.diagonal v) e e)
    (ExteriorAlgebra.map P X)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Matrix.submatrix_diagonal _ _ he, hv] using h

/-- Perform the terminal Gaussian on the discarded coordinates of the
shifted grid, retaining the scalar of an arbitrary grid polynomial. The
terminal covariance is masked before division, since the selected
momenta are external to this contraction (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedGridRestriction_terminalGaussian
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let Z : ℂ := M.bulk.referenceNormalization S.J
    let g (ν : Fin 2) (q : ℝ × ℝ) :=
      let L := linearDispersion M.infrared.shell ν q
      let R := localDispersion M.infrared.shell ν q - L
      Z * ((adaptedInfraredCutoff M.infrared S.J q : ℂ) / (Z * L + R))
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
    gaussianCovarianceFunctional (Matrix.diagonal fun a =>
        if a ∈ Finset.univ.image e then g (grid a).1 (finiteVolumeBBFGridMomentum Γ τ (grid a)) else 0) X =
      gaussianCovarianceFunctional (Matrix.diagonal fun i => g (ω i) (x i))
        (ExteriorAlgebra.map (lastModeGridRestriction e) X) := by
  intro Γ τ e Z g x
  exact S.discardedGridRestriction_gaussian M.infrared.shell.p ω grid g X

end TiltedIsing.Impl.Transfer
