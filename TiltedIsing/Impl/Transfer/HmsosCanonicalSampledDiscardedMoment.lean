-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTransport
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFunctional
import Mathlib.Tactic

/-! # The discarded Gaussian on a sampled finite prefix

The absorbed covariance and determinant use the shell indices of the
sampled prefix. The proof is applied to the discarded block only, before
any choice of the sourced polynomial or evaluation of the retained modes.
The scalar identities are the discarded part of the last-mode formula
in the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
-/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem sampledDiscarded_projectedDiagonalGaussian {n : ℕ}
    (S : Finset (Fin n)) (g : Fin n → ℂ) (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X) =
      gaussianCovarianceFunctional (Matrix.diagonal fun i => if i ∈ S then g i else 0) X := by
  let U : Fin n → Fin n → ℂ := fun i => if i ∈ S then Pi.single i 1 else 0
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, U i a * Matrix.diagonal g a b * U j b) =
      Matrix.diagonal (fun i => if i ∈ S then g i else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ S <;>
        simp [U, hi, Pi.single_apply, ite_mul, mul_ite, Matrix.diagonal_apply, eq_comm]
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [U, hi, hj, Pi.single_apply, ite_mul, mul_ite, Matrix.diagonal_apply, hij,
          eq_comm]
  have h := firstStepGaussianLinearFunctional_naturality (Matrix.diagonal g) U U
  rw [hC] at h
  exact LinearMap.congr_fun h X

private theorem sampledDiscarded_activeProjection_jet {n : ℕ}
    (S : Finset (Fin n)) (jet : Fin n → ℂ) (hjet : ∀ i, i ∉ S → jet i = 0) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
        (bilinearExp n (movingSlowJetKernel jet)) =
      bilinearExp n (movingSlowJetKernel jet) := by
  classical
  have hform : bilinearForm n (movingSlowJetKernel jet) = ∑ i, jet i • pair i i := by
    simp [bilinearForm, movingSlowJetKernel, Matrix.diagonal_apply, ite_smul]
  simp only [bilinearExp, hform]
  suffices h : ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
      (∑ i, jet i • pair i i) = ∑ i, jet i • pair i i by
    simp only [finiteExp, map_sum, map_smul, map_pow, h]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · change ExteriorAlgebra.map _ (jet i •
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
    simp [hi]
    rfl
  · simp [hjet i hi]

/-- A nonzero diagonal inverse kernel represents the same functional as its
covariance matrix in the normalized Berezin density. -/
private theorem sampledDiscarded_diagonalGaussian_eq_density {n : ℕ}
    (μ χ : Fin n → ℂ) (hμ : ∀ i, μ i ≠ 0) (hχ : ∀ i, χ i ≠ 0) (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / μ i) X =
      movingSlowGaussianDensity (movingSlowQuadraticKernel μ χ) X := by
  let d i := μ i / χ i
  have hd : ∀ i, d i ≠ 0 := fun i => div_ne_zero (hμ i) (hχ i)
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hinv : (Matrix.diagonal d)⁻¹.transpose = Matrix.diagonal (fun i => χ i / μ i) := by
    rw [Matrix.inv_diagonal, Matrix.diagonal_transpose]
    congr 1
    funext i
    have hu : IsUnit d := (Pi.isUnit_iff).mpr fun j => (isUnit_iff_ne_zero).mpr (hd j)
    have hr : Ring.inverse d i = (d i)⁻¹ := by
      calc
        _ = ((hu.unit⁻¹ : (Fin n → ℂ)ˣ) : Fin n → ℂ) i :=
          congrFun (Ring.inverse_unit hu.unit) i
        _ = (↑((hu.apply i).unit⁻¹) : ℂ) := hu.val_inv_apply i
        _ = _ := by simp
    rw [hr, show d i = μ i / χ i from rfl, inv_div]
  rw [← hinv, gaussianCovarianceFunctional_eq_gaussianExpectation _ hdet,
    gaussianExpectationLinearMap_apply]
  rfl

/-- Absorb the quadratic jet on the active part of the fixed discarded array.
Outside the cutoff, both Gaussian multipliers vanish and the mode
contributes the unit determinant ratio (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem sampledDiscarded_activeGaussian_absorption_of_nonzero {n : ℕ}
    (χ μ ν jet : Fin n → ℂ)
    (hμ : ∀ i, χ i ≠ 0 → μ i ≠ 0) (hν : ∀ i, χ i ≠ 0 → ν i ≠ 0)
    (hjet : ∀ i, μ i - ν i = χ i * jet i)
    (hzero : ∀ i, χ i = 0 → jet i = 0)
    (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / μ i) X =
      (∏ i, if χ i = 0 then 1 else ν i / μ i) *
        gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / ν i)
          (X * bilinearExp n (movingSlowJetKernel jet)) := by
  classical
  let S := Finset.univ.filter (fun i => χ i ≠ 0)
  have hm (i : Fin n) : i ∈ S ↔ χ i ≠ 0 := by simp [S]
  let fill (a : Fin n → ℂ) i := if i ∈ S then a i else 1
  have hfill (a : Fin n → ℂ) (ha : ∀ i, χ i ≠ 0 → a i ≠ 0) (i : Fin n) :
      fill a i ≠ 0 := by
    by_cases hi : i ∈ S
    · simpa [fill, hi] using ha i ((hm i).mp hi)
    · simp [fill, hi]
  have hχ' := hfill χ (fun _ h => h)
  have hμ' := hfill μ hμ
  have hν' := hfill ν hν
  have hzero' (i : Fin n) (hi : i ∉ S) : jet i = 0 :=
    hzero i (by simpa only [hm, not_not] using hi)
  have hjet' (i : Fin n) : fill μ i - fill ν i = fill χ i * jet i := by
    by_cases hi : i ∈ S
    · simpa only [fill, ite_eq_left hi] using hjet i
    · simp [fill, hi, hzero' i hi]
  have hdet (a : Fin n → ℂ) (ha : ∀ i, fill a i ≠ 0) :
      (movingSlowQuadraticKernel (fill a) (fill χ)).det ≠ 0 := by
    rw [movingSlowQuadraticKernel, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (ha i) (hχ' i)
  have hcov (a : Fin n → ℂ) :
      (fun i => if i ∈ S then fill χ i / fill a i else 0) = fun i => χ i / a i := by
    funext i
    by_cases hi : i ∈ S
    · simp [fill, hi]
    · have hz : χ i = 0 := by simpa only [hm, not_not] using hi
      simp [hi, hz]
  have hratio : (∏ i, fill ν i / fill μ i) = ∏ i, if χ i = 0 then 1 else ν i / μ i := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : χ i = 0 <;> simp [fill, hm, hi]
  let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
  let A := bilinearExp n (movingSlowJetKernel jet)
  have hA : P A = A := sampledDiscarded_activeProjection_jet S jet hzero'
  have h := movingSlowGaussian_reorganization (fill μ) (fill ν) (fill χ) jet
    hχ' hjet' (hdet μ hμ') (hdet ν hν') (P X)
  rw [movingSlowGaussian_determinantRatio _ _ _ hμ' hχ', hratio,
    ← sampledDiscarded_diagonalGaussian_eq_density _ _ hμ' hχ',
    ← sampledDiscarded_diagonalGaussian_eq_density _ _ hν' hχ',
    show P X * A = P (X * A) by rw [map_mul, hA],
    sampledDiscarded_projectedDiagonalGaussian, sampledDiscarded_projectedDiagonalGaussian, hcov, hcov] at h
  exact h

private theorem sampledDiscarded_gaussian_add_eq_shellMoment {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (X : Algebra n) :
    gaussianCovarianceFunctional (C₁ + C₂) X =
      gaussianCovarianceFunctional C₂
        (finiteVolumeShellMoment C₁ LinearMap.id LinearMap.id X) := by
  classical
  let l := (firstStepGaussianAdditionIndexEquiv n) ∘ Sum.inl
  let r := (firstStepGaussianAdditionIndexEquiv n) ∘ Sum.inr
  let B := gaussianGeneratorMap l l
  let W := gaussianGeneratorMap r r
  let G := B.coprod W
  let C := firstStepGaussianAdditionDirectSumCovariance C₁ C₂
  let diagonal := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id
  have hleft (i j : Fin n) : C (l i) (l j) = C₁ i j := by
    simp [C, l, firstStepGaussianAdditionDirectSumCovariance]
  have hright (i j : Fin n) : C (r i) (r j) = C₂ i j := by
    simp [C, r, firstStepGaussianAdditionDirectSumCovariance]
  have hlr (i j : Fin n) : C (l i) (r j) = 0 := by
    simp [C, l, r, firstStepGaussianAdditionDirectSumCovariance]
  have hrl (i j : Fin n) : C (r i) (l j) = 0 := by
    simp [C, l, r, firstStepGaussianAdditionDirectSumCovariance]
  have h₁ : C.submatrix l l = C₁ := Matrix.ext hleft
  have h₂ : C.submatrix r r = C₂ := Matrix.ext hright
  have hsplit : G.comp diagonal = firstStepGaussianAdditionFieldMap n := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change B (blackVector i) + W (blackVector i) =
        firstStepGaussianAdditionFieldMap n (blackVector i)
      simp [B, W, l, r, firstStepGaussianAdditionFieldMap,
        firstStepGaussianAdditionFieldCoefficient, Finset.sum_add_distrib, add_smul]
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change B (whiteVector i) + W (whiteVector i) =
        firstStepGaussianAdditionFieldMap n (whiteVector i)
      simp [B, W, l, r, firstStepGaussianAdditionFieldMap,
        firstStepGaussianAdditionFieldCoefficient, Finset.sum_add_distrib, add_smul]
  have hfubini : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map G).toLinearMap =
      (gaussianCovarianceFunctional C₂).comp (externalCovarianceFunctional (d := n) C₁) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n n)
    rintro _ ⟨a, b, d, u, v, e, _, _, rfl⟩
    have hinl : G.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)) = B :=
      LinearMap.coprod_inl _ _
    have hinr : G.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)) = W :=
      LinearMap.coprod_inr _ _
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord,
      externalCovarianceFunctional_separated, map_smul, smul_eq_mul, map_mul, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hinl, hinr]
    rw [gaussianCovarianceFunctional_independent C l l r r hlr hrl, h₁, h₂]
  rw [firstStepGaussianAddition, ← hsplit, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact LinearMap.congr_fun hfubini (ExteriorAlgebra.map diagonal X)

private theorem sampledDiscarded_shellMoment_rescale {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (X : Algebra n) :
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
    gaussianCovarianceFunctional (t ^ 2 • C₂)
        (finiteVolumeShellMoment (t ^ 2 • C₁) LinearMap.id LinearMap.id X) =
      gaussianCovarianceFunctional C₂ (finiteVolumeShellMoment C₁ f f X) := by
  intro f
  have hid : gaussianGeneratorMap (id : Fin n → Fin n) id = LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      exact gaussianGeneratorMap_black id id i
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      exact gaussianGeneratorMap_white id id i
  have hf : diracScalarGeneratorMap (n := n) t id id = f := by
    rw [diracScalarGeneratorMap, hid]
  have hmap : (diracJointGeneratorMap (n := n) (d := n) t id id).comp
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id) =
        f.prod f := by
    simp only [diracJointGeneratorMap, hf]
    apply LinearMap.ext
    intro v
    rfl
  have hshell := externalCovarianceFunctional_scalar_change (t ^ 2 • C₁) C₁ t rfl
    (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod
      LinearMap.id) X)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmap] at hshell
  have hfinal := LinearMap.congr_fun (gaussianCovarianceFunctional_scalar_change
    (t ^ 2 • C₂) C₂ t rfl) (finiteVolumeShellMoment (t ^ 2 • C₁) LinearMap.id LinearMap.id X)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hfinal
  rw [← hfinal]
  unfold finiteVolumeShellMoment
  rw [← hshell]

private theorem sampledDiscarded_cutoff_prev_eq_one
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (h : adaptedInfraredCutoff D (j + 1) q ≠ 0) : adaptedInfraredCutoff D j q = 1 := by
  let u := D.A ((infraredScale D.shell j)⁻¹ • q)
  have hu : D.A ((infraredScale D.shell (j + 1))⁻¹ • q) = (2 : ℝ) • u := by
    rw [infraredScale_succ, inv_div, div_eq_mul_inv, mul_smul, map_smul]
  have hsmall : momentumNorm ((2 : ℝ) • u) < 2 := by
    apply lt_of_not_ge
    intro hlarge
    exact h (by rw [adaptedInfraredCutoff, hu, D.shell.chi_zero _ hlarge])
  have hnorm : momentumNorm ((2 : ℝ) • u) = 2 * momentumNorm u := by
    unfold momentumNorm
    change Real.sqrt ((2 * u.1) ^ 2 + (2 * u.2) ^ 2) = _
    rw [show (2 * u.1) ^ 2 + (2 * u.2) ^ 2 = 4 * (u.1 ^ 2 + u.2 ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  exact D.shell.chi_one u (by linarith)

/-- The absorbed slow covariance is the actual causal shell in the
original field units plus the next slow covariance. This uses the
support implication `χ_{j+1} ≠ 0 → χ_j = 1`, and applies even at
the two retained zeros (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem sampledDiscarded_absorbedCovariance_add
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ)
    (hZ : Z ≠ 0) (hz : 1 + z ≠ 0) (ω : Fin 2) (q : ℝ × ℝ) :
    let L := linearDispersion D.shell ω q
    let R := localDispersion D.shell ω q - L
    let χ := (adaptedInfraredCutoff D j q : ℂ)
    let χ' := (adaptedInfraredCutoff D (j + 1) q : ℂ)
    let Z' := ((Z * (1 + z) : ℝ) : ℂ)
    χ / ((Z : ℂ) * (1 + (z : ℂ) * χ) * L + R) =
      criticalAbsorbedShell D j Z z false ω q / Z' + χ' / (Z' * L + R) := by
  intro L R χ χ' Z'
  have hZ' : Z' ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hZ hz)
  have hshell : criticalAbsorbedShell D j Z z false ω q / Z' =
      (χ - χ') / ((Z : ℂ) * (1 + (z : ℂ) * χ) * L + R) := by
    rw [criticalAbsorbedShell_formula D j Z z hZ]
    simp only [Bool.false_eq_true, ite_false]
    change Z' * ((adaptedInfraredShellCutoff D j q : ℂ) /
      ((Z : ℂ) * (1 + (z : ℂ) * χ) * L + R)) / Z' = _
    rw [mul_div_cancel_left₀ _ hZ']
    simp only [adaptedInfraredShellCutoff, Complex.ofReal_sub, χ, χ']
  rw [hshell]
  by_cases hχ' : adaptedInfraredCutoff D (j + 1) q = 0
  · have hzero : χ' = 0 := by simp only [χ', hχ', Complex.ofReal_zero]
    rw [hzero, sub_zero, zero_div, add_zero]
  · have hχ : χ = 1 := by
      simp only [χ, sampledDiscarded_cutoff_prev_eq_one D j q hχ', Complex.ofReal_one]
    have hden : (Z : ℂ) * (1 + (z : ℂ) * χ) * L + R = Z' * L + R := by
      rw [hχ, mul_one]
      simp only [Z', Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    rw [hden, ← add_div, sub_add_cancel]

/-- Absorb the next jet at a separate outer cutoff index. Here the
bare matching shell has already been integrated, so cutoff index `j + 1`
uses input normalization `Z j` (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledDiscardedMoment_succ_of_nonzero
    (D : AdaptedInfraredCutoffData) (H : FiniteTorusPrescribedHistory)
    (Z : ℕ → ℝ) (j k : ℕ) (hZ : Z j ≠ 0) (hZnext : Z (j + 1) ≠ 0)
    (hHZ : ∀ j, H.Z j = Z j) {n : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (X : Algebra n) :
    let z := Z (j + 1) / Z j - 1
    let χ l i := (adaptedInfraredCutoff D (k + l) (q i) : ℂ)
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let μ k i := (Z k : ℂ) * L i + R i
    let ν i := (Z j : ℂ) * (1 + (z : ℂ) * χ 0 i) * L i + R i
    (∀ i, χ 0 i ≠ 0 → μ j i ≠ 0) →
    (∀ i, χ 0 i ≠ 0 → ν i ≠ 0) →
    let C l := Matrix.diagonal fun i => (Z (j + l) : ℂ) * (χ l i / μ (j + l) i)
    let G := Matrix.diagonal fun i => criticalAbsorbedShell D k (Z j) z false (ω i) (q i)
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := H.fieldScale j • LinearMap.id
    let A := bilinearExp n (movingSlowJetKernel fun i =>
      if χ 0 i = 0 then 0 else -(z : ℂ) * L i)
    gaussianCovarianceFunctional (C 0) X =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ 0 i * L i /
        (L i + R i / (Z j : ℂ)))) *
        gaussianCovarianceFunctional (C 1) (finiteVolumeShellMoment G f f (X * A)) := by
  classical
  intro z χ L R μ ν hμ hν C G f A
  let a := (Z j : ℂ)
  let b := (Z (j + 1) : ℂ)
  let t := H.fieldScale j
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr hZnext
  have hz : 1 + z = Z (j + 1) / Z j := by dsimp [z]; ring
  have hz' : 1 + z ≠ 0 := hz ▸ div_ne_zero hZnext hZ
  have hab : ((Z j * (1 + z) : ℝ) : ℂ) = b := by
    rw [hz]
    dsimp only [b]
    exact_mod_cast (show Z j * (Z (j + 1) / Z j) = Z (j + 1) by
      field_simp [hZ])
  have ht : t ^ 2 * b = a := by
    simpa only [t, a, b, ← hHZ] using H.fieldScale_sq j
  let jet i := if χ 0 i = 0 then 0 else -(z : ℂ) * L i
  let U i := μ j i / a
  let V i := ν i / a
  have hj (i : Fin n) : U i - V i = χ 0 i * jet i := by
    dsimp [U, V, μ, ν]
    change (a * L i + R i) / a - (a * (1 + (z : ℂ) * χ 0 i) * L i + R i) / a = _
    by_cases hi : χ 0 i = 0 <;> simp only [jet, hi, ite_true, ite_false] <;>
      field_simp <;> ring
  have hAbs := sampledDiscarded_activeGaussian_absorption_of_nonzero (χ 0) U V jet
    (fun i hi => div_ne_zero (hμ i hi) ha) (fun i hi => div_ne_zero (hν i hi) ha)
    hj (fun i hi => by simp [jet, hi]) X
  have hbefore : (fun i => χ 0 i / U i) = fun i => a * (χ 0 i / μ j i) := by
    funext i
    simp only [U, div_div_eq_mul_div, mul_comm (χ 0 i) a, mul_div_assoc]
  have hratio : (∏ i, if χ 0 i = 0 then 1 else V i / U i) =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ 0 i * L i /
        (L i + R i / a))) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : χ 0 i = 0
    · simp [hi]
    · have hm := hμ i hi
      have he : L i + R i / a = U i := by
        dsimp [U, μ]
        rw [add_div, mul_div_cancel_left₀ _ ha]
      have he' : V i = U i + (z : ℂ) * χ 0 i * L i := by
        dsimp [U, V, μ, ν]
        field_simp
        ring
      have hU : U i ≠ 0 := div_ne_zero hm ha
      rw [ite_eq_right hi, he, ← div_self hU, ← add_div, ← he', Complex.exp_log]
      exact div_ne_zero (div_ne_zero (hν i hi) ha) hU
  have hafter : Matrix.diagonal (fun i => χ 0 i / V i) = t ^ 2 • G + t ^ 2 • C 1 := by
    dsimp only [G, C]
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    change χ 0 i / V i = t ^ 2 * criticalAbsorbedShell D k (Z j) z false (ω i) (q i) +
      t ^ 2 * (b * (χ 1 i / μ (j + 1) i))
    have hs := sampledDiscarded_absorbedCovariance_add
      D k (Z j) z hZ hz' (ω i) (q i)
    dsimp only at hs
    rw [hab] at hs
    change χ 0 i / ν i = _ / b + χ 1 i / μ (j + 1) i at hs
    rw [show χ 0 i / V i = a * (χ 0 i / ν i) by
      simp only [V, div_div_eq_mul_div, mul_comm (χ 0 i) a, mul_div_assoc], hs, ← ht]
    rw [mul_add, mul_assoc, mul_div_cancel₀ _ hb]
    ring
  rw [hbefore, hratio, hafter, sampledDiscarded_gaussian_add_eq_shellMoment, sampledDiscarded_shellMoment_rescale] at hAbs
  exact hAbs

/-- Move the scalar on the noise fields into their covariance and use the
retained-field map of the shifted-grid vacuum history. -/
private theorem sampledDiscarded_shellMoment_scaleNoise {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (X : Algebra n) :
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
    finiteVolumeShellMoment G f f X =
      finiteVolumeShellMoment (t ^ 2 • G) LinearMap.id f X := by
  intro f
  have hm : f.prod f = (f.prodMap LinearMap.id).comp (LinearMap.id.prod f) := by
    apply LinearMap.ext
    intro v
    rfl
  have hf : diracScalarGeneratorMap (n := n) t id id = f := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change t • gaussianGeneratorMap id id (blackVector i) = t • blackVector i
      simp only [gaussianGeneratorMap_black, id_eq]
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change t • gaussianGeneratorMap id id (whiteVector i) = t • whiteVector i
      simp only [gaussianGeneratorMap_white, id_eq]
  have hGaussian : (gaussianCovarianceFunctional G).comp (ExteriorAlgebra.map f).toLinearMap =
      gaussianCovarianceFunctional (t ^ 2 • G) := by
    rw [← hf]
    exact gaussianCovarianceFunctional_scalar_change (t ^ 2 • G) G t rfl
  have hExternal :
      (externalCovarianceFunctional (d := n) G).comp
        (ExteriorAlgebra.map (f.prodMap LinearMap.id)).toLinearMap =
      externalCovarianceFunctional (t ^ 2 • G) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n n)
    rintro _ ⟨a, b, d, u, v, e, _, _, rfl⟩
    have hleft : (f.prodMap (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
        (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)) =
        (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)).comp f := by
      ext v <;> simp
    have hright : (f.prodMap (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)) =
        LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n) := by
      ext v <;> simp
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord,
      map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hleft, hright]
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_separated]
    exact congrArg (fun c : ℂ => c • ExteriorAlgebra.ιMulti ℂ d e)
      (LinearMap.congr_fun hGaussian (gaussianColourWord u v))
  unfold finiteVolumeShellMoment
  rw [hm, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact LinearMap.congr_fun hExternal (ExteriorAlgebra.map (LinearMap.id.prod f) X)

/-- The bare matching annulus precedes absorption. Its covariance and the
inner covariance add in the original field units, so its determinant
factor in the discarded history is one (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledDiscardedMoment_bare
    (D : AdaptedInfraredCutoffData) {n : ℕ} (ω : Fin n → Fin 2)
    (q : Fin n → ℝ × ℝ) (U : Algebra n) :
    let d i := localDispersion D.shell (ω i) (q i)
    let C j := Matrix.diagonal fun i => (adaptedInfraredCutoff D j (q i) : ℂ) / d i
    let G := Matrix.diagonal fun i =>
      criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false (ω i) (q i)
    gaussianCovarianceFunctional (C 0) U =
      gaussianCovarianceFunctional (C 1) (finiteVolumeShellMoment G LinearMap.id LinearMap.id U) := by
  intro d C G
  rw [← sampledDiscarded_gaussian_add_eq_shellMoment]
  have hcov : G + C 1 = C 0 := by
    dsimp only [G, C]
    rw [Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    simp only [criticalMatchingShell_halfCutoff, Bool.false_eq_true, ite_false,
      adaptedInfraredShellCutoff, Complex.ofReal_sub, d, ← add_div, sub_add_cancel]
  rw [hcov]

/-- The surviving fields can be projected onto the outgoing active modes
before the discarded Gaussian readout. The noise contraction still uses the
full incoming polynomial (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem sampledDiscarded_readout_project {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) (active : Finset (Fin n))
    (hactive : ∀ i, i ∉ active → g i = 0) (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (U : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal g) (finiteVolumeShellMoment C LinearMap.id
      ((finiteVolumeActiveModeProjection active).comp f) U) =
      gaussianCovarianceFunctional (Matrix.diagonal g)
        (finiteVolumeShellMoment C LinearMap.id f U) := by
  let P := finiteVolumeActiveModeProjection active
  have hprod : LinearMap.id.prod (P.comp f) =
      (LinearMap.id.prodMap P).comp (LinearMap.id.prod f) := by
    ext v <;> rfl
  have hmap := externalCovarianceFunctional_naturality_of_invariant C LinearMap.id P
    (by simp) (ExteriorAlgebra.map (LinearMap.id.prod f) U)
  rw [finiteVolumeShellMoment, hprod, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply, hmap, finiteVolumeActiveModeProjection_diagonal active g hactive]
  rfl

/-- The diagonal discarded covariance in the prefix. At step zero
this is the outer bare chart. At step `j+1` it is the inner cutoff in the
units of `R.Z j`, before the scalar of shell `j` is absorbed. -/
@[expose] noncomputable def hmsosSampledDiscardedCovariance
    (D : AdaptedInfraredCutoffData) {J : ReferenceNormalizationJet}
    (R : ReferenceNormalizationRecursion J)
    {n : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => Matrix.diagonal fun i =>
      (adaptedInfraredCutoff D 0 (q i) : ℂ) / localDispersion D.shell (ω i) (q i)
  | j + 1 => Matrix.diagonal fun i =>
      (R.Z j : ℂ) * ((adaptedInfraredCutoff D (j + 1) (q i) : ℂ) /
        ((R.Z j : ℂ) * linearDispersion D.shell (ω i) (q i) +
          (localDispersion D.shell (ω i) (q i) - linearDispersion D.shell (ω i) (q i))))

/-- One source-independent determinant history for the exact `discardedMoment`
field. The first shell is the bare annulus. Every successor uses the scalar
and field units of the same canonical normalization recursion, sampled on
the discarded grid in the split frame. The outgoing active set may include
any modes on which its covariance is zero. §5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
structure HmsosCanonicalSampledDiscardedInputs {d n : ℕ}
    (D : AdaptedInfraredCutoffData) {J : ReferenceNormalizationJet}
    (R : ReferenceNormalizationRecursion J) (H : FiniteTorusPrescribedHistory)
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (active : ℕ → Finset (Fin n)) : Prop where
  normalization : ∀ j, H.Z j = R.Z j
  active_support : ∀ j < G.J, ∀ i, i ∉ active (j + 1) → adaptedInfraredCutoff D (j + 1) (q i) = 0
  denominators : ∀ j, j + 1 < G.J → ∀ i, adaptedInfraredCutoff D (j + 1) (q i) ≠ 0 →
    let L := linearDispersion D.shell (ω i) (q i)
    let E := localDispersion D.shell (ω i) (q i) - L
    (R.Z j : ℂ) * L + E ≠ 0 ∧
    (R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ) * (adaptedInfraredCutoff D (j + 1) (q i) : ℂ)) *
      L + E ≠ 0
  covariance : ∀ j ≤ G.J, S.covariance j = hmsosSampledDiscardedCovariance D R ω q j
  determinant_bare : S.determinant 0 = 1
  step_bare : ∀ U, S.discardedStep 0 U =
    finiteVolumeShellMoment (Matrix.diagonal fun i =>
      criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false (ω i) (q i))
      LinearMap.id (finiteVolumeActiveModeProjection (active 1)) U
  steps : ∀ j, j + 1 < G.J →
    let χ i := (adaptedInfraredCutoff D (j + 1) (q i) : ℂ)
    let L i := linearDispersion D.shell (ω i) (q i)
    let E i := localDispersion D.shell (ω i) (q i) - L i
    let z := R.z (j + 1)
    let shell := H.fieldScale j ^ 2 • Matrix.diagonal (fun i =>
      criticalAbsorbedShell D (j + 1) (R.Z j) z false (ω i) (q i))
    let f := H.fieldScale j • finiteVolumeActiveModeProjection (active (j + 2))
    let K := movingSlowJetKernel fun i => if χ i = 0 then 0 else -(z : ℂ) * L i
    S.determinant (j + 1) = Complex.exp
      (∑ i, Complex.log (1 + (z : ℂ) * χ i * L i / (L i + E i / (R.Z j : ℂ)))) ∧
    ∀ U, S.discardedStep (j + 1) U = finiteVolumeShellMoment shell
      LinearMap.id f (U * bilinearExp n K)

set_option backward.isDefEq.respectTransparency false in
/-- The local discarded determinant identity through the shared stop.
The step acts on an arbitrary polynomial, so it supplies the discarded
Gaussian history for every source while both selected fields stay
external (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledDiscardedMoment_of_history {d n : ℕ}
    (D : AdaptedInfraredCutoffData) (B : SourceCriticalHistory) (H : FiniteTorusPrescribedHistory)
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (active : ℕ → Finset (Fin n))
    (I : HmsosCanonicalSampledDiscardedInputs D
      (criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)) H G S ω q active)
    (j : ℕ) (hj : j < G.J) (U : Algebra n) :
    gaussianCovarianceFunctional (S.covariance j) U =
      S.determinant j *
        gaussianCovarianceFunctional (S.covariance (j + 1)) (S.discardedStep j U) := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)
  change HmsosCanonicalSampledDiscardedInputs D R H G S ω q active at I
  rw [I.covariance j hj.le, I.covariance (j + 1) (Nat.succ_le_of_lt hj)]
  cases j with
  | zero =>
    rw [I.determinant_bare, one_mul, I.step_bare]
    simp only [hmsosSampledDiscardedCovariance, R.Z_zero, Complex.ofReal_one, one_mul, add_sub_cancel]
    rw [← LinearMap.comp_id (finiteVolumeActiveModeProjection (active 1)),
      sampledDiscarded_readout_project _ _ _ (fun i hi => by rw [I.active_support 0 hj i hi,
        Complex.ofReal_zero, zero_div])]
    exact hmsosSampledDiscardedMoment_bare D ω q U
  | succ j =>
    rcases I.steps j hj with ⟨hdet, hstep⟩
    rw [hdet, hstep]
    simp only [hmsosSampledDiscardedCovariance]
    have hmap : H.fieldScale j • finiteVolumeActiveModeProjection (active (j + 2)) =
        (finiteVolumeActiveModeProjection (active (j + 2))).comp
          (H.fieldScale j • LinearMap.id) := by
      ext v
      simp
    rw [hmap, sampledDiscarded_readout_project _ _ _ (fun i hi => by
      rw [I.active_support (j + 1) hj i hi, Complex.ofReal_zero, zero_div, mul_zero])]
    have hZ (k : ℕ) : R.Z k ≠ 0 := fun hz => H.Z_ne_zero k
      (by rw [I.normalization k, hz, Complex.ofReal_zero])
    have hz : R.Z (j + 1) / R.Z j - 1 = R.z (j + 1) := by
      rw [(R.step j).2, mul_div_cancel_left₀ _ (hZ j)]
      ring
    have hs := hmsosSampledDiscardedMoment_succ_of_nonzero
      D H R.Z j (j + 1) (hZ j) (hZ (j + 1)) I.normalization ω q U
    dsimp only at hs
    rw [hz] at hs
    simp only [Nat.add_zero] at hs
    rw [← sampledDiscarded_shellMoment_scaleNoise]
    exact hs (fun i hi => (I.denominators j hj i (fun h => hi (by rw [h, Complex.ofReal_zero]))).1)
      (fun i hi => (I.denominators j hj i (fun h => hi (by rw [h, Complex.ofReal_zero]))).2)

end TiltedIsing.Impl.Transfer
