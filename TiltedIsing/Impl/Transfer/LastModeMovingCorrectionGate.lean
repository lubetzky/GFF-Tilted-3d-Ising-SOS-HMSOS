-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGridMoment
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants

/-! # Removing the shell cutoff gate inside the terminal vacuum contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem projectedShellMoment_eq_of_subset {n : ℕ}
    (S T : Finset (Fin n)) (hTS : T ⊆ S) (g : Fin n → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0) (t : ℂ) (X : Algebra n) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection T)
        (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id (t • LinearMap.id) X) =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id (t • finiteVolumeActiveModeProjection T)
        (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X) := by
  let P := finiteVolumeActiveModeProjection S
  let Q := finiteVolumeActiveModeProjection T
  let C := Matrix.diagonal g
  let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
  have hQf : Q.comp f = t • Q := by ext x; simp [f]
  have hcomp : (t • Q).comp P = t • Q := by
    rw [LinearMap.smul_comp, finiteVolumeActiveModeProjection_comp S T hTS]
  have hmap :
      ExteriorAlgebra.map Q (finiteVolumeShellMoment C LinearMap.id f X) =
        finiteVolumeShellMoment C LinearMap.id (t • Q) X := by
    unfold finiteVolumeShellMoment
    have h := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C Q)
      (ExteriorAlgebra.map (LinearMap.id.prod f) X)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    let I : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
    have hp : (I.prodMap Q).comp (I.prod f) = I.prod (t • Q) := by
      apply LinearMap.ext
      intro x
      exact Prod.ext rfl (LinearMap.congr_fun hQf x)
    dsimp only [I] at hp
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hp] at h
    exact h.symm
  rw [hmap, ← finiteVolumeShellMoment_diagonal_project_noise S g hg]
  rw [← finiteVolumeShellMoment_restrict, LinearMap.id_comp]
  change finiteVolumeShellMoment C P (t • Q) X =
    finiteVolumeShellMoment C P ((t • Q).comp P) X
  rw [hcomp]

private theorem project_diagonalCorrection_eq {n : ℕ}
    (S : Finset (Fin n)) (a b : Fin n → ℂ) (h : ∀ i ∈ S, a i = b i) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) (bilinearForm n (Matrix.diagonal a)) =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) (bilinearForm n (Matrix.diagonal b)) := by
  have hdiag (c : Fin n → ℂ) :
      bilinearForm n (Matrix.diagonal c) = ∑ i, c i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  simp only [hdiag, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [h i hi]
  · change a i • ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
        (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) =
      b i • ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
        (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))
    simp [hi]

/-- Successive Gaussian integrations preserve equality on the remaining
active modes when the quadratic corrections agree on each incoming shell. -/
theorem lastMode_projectedShellHistory_eq_of_agreeOnActiveModes {n : ℕ}
    (S : ℕ → Finset (Fin n)) (g : ℕ → Fin n → ℂ) (t : ℕ → ℂ)
    (a b : ℕ → Fin n → ℂ) (X : Algebra n) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j)
    (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0)
    (ha : ∀ j < J, ∀ i ∈ S j, a j i = b j i) :
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t j • LinearMap.id
    let A j := bilinearForm n (Matrix.diagonal (a j))
    let B j := bilinearForm n (Matrix.diagonal (b j))
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S J))
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J) =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S J))
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X J) := by
  intro C f A B
  let P := fun j => ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S j))
  let U := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X
  let V := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X
  have hprefix (j : ℕ) (hj : j ≤ J) : P j (U j) = P j (V j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      have hA : IsNilpotent (A j) := ⟨_, bilinearForm_pow_eq_zero _⟩
      have hB : IsNilpotent (B j) := ⟨_, bilinearForm_pow_eq_zero _⟩
      change P (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
          (U j * IsNilpotent.exp (A j))) =
        P (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
          (V j * IsNilpotent.exp (B j)))
      dsimp only [P, C, f]
      rw [projectedShellMoment_eq_of_subset _ _ (hS j hj') _ (hg j hj'),
        projectedShellMoment_eq_of_subset _ _ (hS j hj') _ (hg j hj'),
        map_mul, map_mul, IsNilpotent.map_exp hA, IsNilpotent.map_exp hB,
        project_diagonalCorrection_eq _ _ _ (ha j hj')]
      rw [ih hj'.le]
  exact hprefix J le_rfl

/-- The terminal scalar only sees shell corrections on the modes still
present when those corrections are applied. The proof projects both
colours before each shell, including the noise fields of that shell. -/
theorem lastMode_terminalGaussian_eq_of_agreeOnActiveModes {n : ℕ}
    (S : ℕ → Finset (Fin n)) (g : ℕ → Fin n → ℂ) (t : ℕ → ℂ)
    (a b : ℕ → Fin n → ℂ) (v : Fin n → ℂ) (X : Algebra n) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j)
    (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0)
    (ha : ∀ j < J, ∀ i ∈ S j, a j i = b j i)
    (hv : ∀ i, i ∉ S J → v i = 0) :
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t j • LinearMap.id
    let A j := bilinearForm n (Matrix.diagonal (a j))
    let B j := bilinearForm n (Matrix.diagonal (b j))
    gaussianCovarianceFunctional (Matrix.diagonal v)
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J) =
      gaussianCovarianceFunctional (Matrix.diagonal v)
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X J) := by
  intro C f A B
  let U := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X
  let V := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X
  rw [← finiteVolumeActiveModeProjection_diagonal (S J) v hv (U J),
    ← finiteVolumeActiveModeProjection_diagonal (S J) v hv (V J)]
  exact congrArg (gaussianCovarianceFunctional (Matrix.diagonal v))
    (lastMode_projectedShellHistory_eq_of_agreeOnActiveModes S g t a b X J hS hg ha)

private theorem adaptedCutoff_eq_zero_at_succ (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) (h : adaptedInfraredCutoff D j q = 0) :
    adaptedInfraredCutoff D (j + 1) q = 0 := by
  let u := fun k => D.A ((infraredScale D.shell k)⁻¹ • q)
  have hscale (k : ℕ) : 0 < infraredScale D.shell k := div_pos D.shell.dStar.property (by positivity)
  have hnorm (k : ℕ) : momentumNorm (u k) =
      momentumNorm (D.A q) / infraredScale D.shell k := by
    have hu : u k = ((D.A q).1 / infraredScale D.shell k,
        (D.A q).2 / infraredScale D.shell k) := by
      dsimp only [u]
      rw [map_smul]
      apply Prod.ext <;>
        simp [div_eq_mul_inv, mul_comm]
    rw [hu, momentumNorm_div _ _ (hscale k)]
  have hn : momentumNorm (u j) ≤ momentumNorm (u (j + 1)) := by
    rw [hnorm, hnorm]
    exact div_le_div_of_nonneg_left (momentumNorm_nonneg _) (hscale (j + 1))
      (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ j))
  exact le_antisymm ((D.shell.chi_antitone _ _ hn).trans_eq h)
    (infraredCutoff_value_bounds D.shell (u (j + 1))).1

/-- In the actual grid history of the discarded moment (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]),
the cutoffs gate the local linear correction before each Gaussian step.
The same terminal scalar is obtained with the uncut linear correction.
The terminal covariance retains its original mask and dispersion
denominator. -/
theorem lastMode_terminalGaussian_eq_of_ungatedCorrection
    (D : AdaptedInfraredCutoffData) {n : ℕ}
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (Z z : ℕ → ℝ) (t : ℕ → ℂ) (mask : Finset (Fin n)) (X : Algebra n) (J : ℕ) :
    let cut j i := adaptedInfraredCutoff D j (q i)
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let C j := Matrix.diagonal fun i => t j ^ 2 * criticalAbsorbedShell D j (Z j) (z j) false (ω i) (q i)
    let f (j : ℕ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t j • LinearMap.id
    let A j := bilinearForm n (Matrix.diagonal fun i =>
      if (cut j i : ℂ) = 0 then 0 else -(z j : ℂ) * L i)
    let B j := bilinearForm n (Matrix.diagonal fun i => -(z j : ℂ) * L i)
    let terminal := Matrix.diagonal fun i =>
      if i ∈ mask then (Z J : ℂ) * ((cut J i : ℂ) / ((Z J : ℂ) * L i + R i)) else 0
    gaussianCovarianceFunctional terminal
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J) =
      gaussianCovarianceFunctional terminal
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X J) := by
  classical
  intro cut L R C f A B terminal
  let S (j : ℕ) := Finset.univ.filter (fun i : Fin n => cut j i ≠ 0)
  have hS (j : ℕ) (i : Fin n) : i ∈ S j ↔ cut j i ≠ 0 := by simp [S]
  apply lastMode_terminalGaussian_eq_of_agreeOnActiveModes S
  · intro j _ i hi
    exact (hS j i).mpr fun h => (hS (j + 1) i).mp hi (adaptedCutoff_eq_zero_at_succ D j (q i) h)
  · intro j _ i hi
    have h : cut j i = 0 := not_ne_iff.mp (mt (hS j i).mpr hi)
    have h' := adaptedCutoff_eq_zero_at_succ D j (q i) h
    simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff,
      show adaptedInfraredCutoff D j (q i) = 0 from h, h']
  · intro j _ i hi
    exact ite_eq_right (Complex.ofReal_ne_zero.mpr ((hS j i).mp hi))
  · intro i hi
    have h : cut J i = 0 := not_ne_iff.mp (mt (hS J i).mpr hi)
    simp [h]

end TiltedIsing.Impl.Transfer
