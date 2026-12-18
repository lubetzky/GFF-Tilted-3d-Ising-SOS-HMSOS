-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import Mathlib.Tactic

/-! # Gaussian normalization with two unintegrated modes -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical

private theorem stoppedBilinearExp_eq_exp {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) :
    bilinearExp m K = IsNilpotent.exp (bilinearForm m K) := by
  simpa only [AlgHom.id_apply] using map_bilinearExp (AlgHom.id ℂ (Algebra m)) K

private theorem stoppedBilinearExp_add {m : ℕ} (K S : Matrix (Fin m) (Fin m) ℂ) :
    bilinearExp m (K + S) = bilinearExp m K * bilinearExp m S := by
  simp only [stoppedBilinearExp_eq_exp, bilinearForm_add]
  exact IsNilpotent.exp_add_of_commute (bilinearForm_commute _ _)
    ⟨_, bilinearForm_pow_eq_zero K⟩ ⟨_, bilinearForm_pow_eq_zero S⟩

private theorem stoppedBilinearExp_zero (m : ℕ) :
    bilinearExp m (0 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  simp [stoppedBilinearExp_eq_exp, bilinearForm]

/-- The raw partial Berezin map is the coefficientwise Berezin map on the
fast factor of the split exterior algebra. The order of the fast and slow
white fields is included in the split map. -/
private theorem stoppedPartial_eq_external {m k : ℕ} (X : Algebra (m + k)) :
    firstStepFastBerezinPartial m k X =
      firstStepExternalUnnormalizedGaussian (0 : Matrix (Fin m) (Fin m) ℂ)
        (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k) X) := by
  let C : Matrix (Fin m) (Fin m) ℂ := 0
  have he : firstStepFastBerezinPartial m k =
      (firstStepExternalUnnormalizedGaussian (d := k) C).comp
        (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k)).toLinearMap := by
    apply (monomialBasis (m + k)).ext
    intro s
    let f := firstStepGaussianFastCoordinates m k s
    let t := firstStepGaussianSlowCoordinates m k s
    let a := firstStepGaussianReorderingSign m k s
    have hright :
        firstStepExternalUnnormalizedGaussian C
          (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k) (monomialBasis (m + k) s)) =
          a • ((if f = Finset.univ then pairNormalization m else 0) • monomialBasis k t) := by
      rw [splitMonomial s, map_smul, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        firstStepJointGeneratorSplit_comp_fast, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        firstStepJointGeneratorSplit_comp_slow, map_smul,
        firstStepExternalUnnormalizedGaussian_separated]
      rw [show C = 0 from rfl, stoppedBilinearExp_zero, mul_one, berezin_monomial]
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hright,
      firstStepFastBerezinPartial, Module.Basis.constr_basis]
    have hcoords (u : Finset (Fin (2 * k))) :
        s = firstStepFastGeneratorCoordinates m k ∪ firstStepSlowGeneratorCoordinates m k u ↔
          f = Finset.univ ∧ t = u := by
      have hdis (i : Fin (2 * m)) (j : Fin (2 * k)) :
          firstStepFastGeneratorEmbedding m k i ≠ firstStepSlowGeneratorEmbedding m k j := by
        intro h
        have hs : (Sum.inl i : Fin (2 * m) ⊕ Fin (2 * k)) = Sum.inr j :=
          (firstStepSplitGeneratorIndex m k).symm.injective h
        cases hs
      have hf (i : Fin (2 * m)) : i ∈ f ↔ firstStepFastGeneratorEmbedding m k i ∈ s := by
        simp [f, firstStepGaussianFastCoordinates]
      have ht (i : Fin (2 * k)) : i ∈ t ↔ firstStepSlowGeneratorEmbedding m k i ∈ s := by
        simp [t, firstStepGaussianSlowCoordinates]
      constructor
      · intro h
        constructor
        · ext i
          rw [hf, h]
          simp [firstStepFastGeneratorCoordinates]
        · ext i
          rw [ht, h]
          simp [firstStepFastGeneratorCoordinates, firstStepSlowGeneratorCoordinates, hdis]
      · rintro ⟨hf₀, ht₀⟩
        ext i
        cases h : firstStepSplitGeneratorIndex m k i with
        | inl j =>
          have hj : firstStepFastGeneratorEmbedding m k j = i :=
            (Equiv.symm_apply_eq _).2 h.symm
          rw [← hj, ← hf, hf₀]
          simp [firstStepFastGeneratorCoordinates]
        | inr j =>
          have hj : firstStepSlowGeneratorEmbedding m k j = i :=
            (Equiv.symm_apply_eq _).2 h.symm
          rw [← hj, ← ht, ht₀]
          simp [firstStepFastGeneratorCoordinates, firstStepSlowGeneratorCoordinates, hdis]
    simp_rw [hcoords]
    by_cases hf : f = Finset.univ
    · have hcard :
          ((Finset.univ : Finset (Fin (2 * m))).filter fun i => m ≤ i.val).card = m := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * m)))) (fun i => i.val < m)
        have hlt := Fin.card_filter_val_lt (n := 2 * m) (m := m)
        rw [min_eq_right (by omega)] at hlt
        simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have ha : a = firstStepBerezinCrossingSign m k t := by
        change (-1 : ℂ) ^ ((f.filter fun i => m ≤ i.val).card *
          (t.filter fun i => i.val < k).card) = _
        rw [hf, hcard]
        rfl
      simp only [hf, true_and, ite_true, ha, smul_smul]
      rw [Finset.sum_eq_single t, ite_eq_left rfl]
      · exact congrArg (fun z : ℂ => z • monomialBasis k t) (mul_comm _ _)
      · intro u _ hu
        rw [ite_eq_right (Ne.symm hu)]
      · simp
    · simp [hf]
  exact LinearMap.congr_fun he X

private theorem stoppedExternal_unnormalized_eq_mul
    {m k : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (S : Algebra k)
    (Y : GaussianExternalAlgebra m k) :
    firstStepExternalUnnormalizedGaussian (0 : Matrix (Fin m) (Fin m) ℂ)
      ((ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k))
        (bilinearExp m K) * Y) *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) S) =
      firstStepExternalUnnormalizedGaussian K Y * S := by
  let f := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k))
  let g := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k))
  let L := (firstStepExternalUnnormalizedGaussian (d := k)
    (0 : Matrix (Fin m) (Fin m) ℂ)).comp
      ((LinearMap.mulRight ℂ (g S)).comp (LinearMap.mulLeft ℂ (f (bilinearExp m K))))
  let R := (LinearMap.mulRight ℂ S).comp (firstStepExternalUnnormalizedGaussian (d := k) K)
  have he : L = R := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span m k)
    rintro _ ⟨a, b, c, u, v, q, _, _, rfl⟩
    let W := gaussianColourWord u v
    let Q := ExteriorAlgebra.ιMulti ℂ c q
    change firstStepExternalUnnormalizedGaussian (0 : Matrix (Fin m) (Fin m) ℂ)
      ((f (bilinearExp m K) * (f W * g Q)) * g S) =
        firstStepExternalUnnormalizedGaussian K (f W * g Q) * S
    rw [← mul_assoc (f (bilinearExp m K)), ← map_mul f, mul_assoc, ← map_mul g,
      firstStepExternalUnnormalizedGaussian_separated,
      firstStepExternalUnnormalizedGaussian_separated,
      (bilinearExp_commute K W).eq, stoppedBilinearExp_zero, mul_one, smul_mul_assoc]
  exact LinearMap.congr_fun he Y

private theorem stoppedSplit_diagonalExp {m k : ℕ} (a : Fin m → ℂ) (b : Fin k → ℂ)
    (X : Algebra (m + k)) :
    let f := ExteriorAlgebra.map (splitFastLinear m k)
    let g := ExteriorAlgebra.map (splitSlowLinear m k)
    X * bilinearExp (m + k) (Matrix.diagonal (Fin.addCases a b)) =
      (f (bilinearExp m (Matrix.diagonal a)) * X) * g (bilinearExp k (Matrix.diagonal b)) := by
  intro f g
  have hf :
      f (bilinearForm m (Matrix.diagonal a)) =
      bilinearForm (m + k) (Matrix.diagonal (Fin.addCases a (fun _ : Fin k => 0))) := by
    simp only [f, splitFastLinear_eq, bilinearForm, Matrix.diagonal_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sum, map_smul]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_smul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    change a i • (ExteriorAlgebra.map (gaussianGeneratorMap (Fin.castAdd k) (Fin.castAdd k))
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
      gaussianGeneratorMap_black, gaussianGeneratorMap_white]
    rfl
  have hg :
      g (bilinearForm k (Matrix.diagonal b)) =
      bilinearForm (m + k) (Matrix.diagonal (Fin.addCases (fun _ : Fin m => 0) b)) := by
    simp only [g, splitSlowLinear_eq, bilinearForm, Matrix.diagonal_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sum, map_smul]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_smul, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    change b i • (ExteriorAlgebra.map (gaussianGeneratorMap (Fin.natAdd m) (Fin.natAdd m))
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
      gaussianGeneratorMap_black, gaussianGeneratorMap_white]
    rfl
  let K := Matrix.diagonal (Fin.addCases a (fun _ : Fin k => 0))
  let S := Matrix.diagonal (Fin.addCases (fun _ : Fin m => 0) b)
  have hsum : K + S = Matrix.diagonal (Fin.addCases a b) := by
    dsimp only [K, S]
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    refine Fin.addCases (fun u => ?_) (fun v => ?_) i
    · simp
    · simp
  rw [map_bilinearExp f, map_bilinearExp g, hf, hg, ← stoppedBilinearExp_eq_exp,
    ← stoppedBilinearExp_eq_exp]
  rw [← hsum, stoppedBilinearExp_add, ← mul_assoc, (bilinearExp_commute K X).eq]

/-- Initial Gaussian reorganization after placing the discarded modes
first and the selected modes last. The full exterior polynomial may
couple both blocks. Only discarded symbols must be nonzero. The determinant
of that block is exposed and the selected quadratic factor stays in the
external algebra, including when its symbol vanishes
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledGaussian_start_of_discarded_nonzero {m k : ℕ}
    (a : Fin m → ℂ) (b : Fin k → ℂ) (ha : ∀ i, a i ≠ 0) (X : Algebra (m + k)) :
    firstStepFastBerezinPartial m k
        (X * bilinearExp (m + k) (Matrix.diagonal (Fin.addCases a b))) =
      (∏ i, a i) •
        (externalCovarianceFunctional (Matrix.diagonal fun i => (a i)⁻¹)
          (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k) X) *
          bilinearExp k (Matrix.diagonal b)) := by
  have hdet : (Matrix.diagonal a).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have hinv : (Matrix.diagonal a)⁻¹ = Matrix.diagonal fun i => (a i)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ha i)
  rw [stoppedSplit_diagonalExp a b X, stoppedPartial_eq_external,
    map_mul (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k)),
    map_mul (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k)),
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, firstStepJointGeneratorSplit_comp_fast,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, firstStepJointGeneratorSplit_comp_slow,
    stoppedExternal_unnormalized_eq_mul, firstStepExternalUnnormalizedGaussian_eq _ hdet,
    LinearMap.smul_apply, smul_mul_assoc, Matrix.det_diagonal,
    hinv, Matrix.diagonal_transpose]

/-- Apply a discarded-field map and a selected-field map coefficientwise on
the split exterior algebra. This is a tensor product of linear maps, so it
also acts on polynomials coupling the two kinds of fields. -/
@[expose] noncomputable def hmsosSampledGaussianLift {m k : ℕ}
    (L : Algebra m →ₗ[ℂ] Algebra m) (R : Algebra k →ₗ[ℂ] Algebra k) :
    GaussianExternalAlgebra m k →ₗ[ℂ] GaussianExternalAlgebra m k :=
  let e := ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace m) (GeneratorSpace k)
  let t := GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace m))
    (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace k))
  let p := t.symm.toLinearMap.comp e.toLinearMap
  let q := e.symm.toLinearMap.comp t.toLinearMap
  q.comp ((TensorProduct.map L R).comp p)

private theorem sampledGaussianLift_separated {m k : ℕ}
    (L : Algebra m →ₗ[ℂ] Algebra m) (R : Algebra k →ₗ[ℂ] Algebra k)
    (U : Algebra m) (V : Algebra k) :
    hmsosSampledGaussianLift L R
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k)) U *
       ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) V) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k)) (L U) *
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) (R V) := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul,
    ← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp [hmsosSampledGaussianLift]

/-- A discarded Gaussian step determines the corresponding step for every
coefficient of the retained exterior polynomial. The selected action is
transported by the retained linear map, which may include its quadratic
multiplier and field rescaling. The selected symbol may vanish
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledGaussian_liftStep_of_discardedIdentity {m k : ℕ}
    (C C' : Matrix (Fin m) (Fin m) ℂ) (a : ℂ)
    (L : Algebra m →ₗ[ℂ] Algebra m) (R : Algebra k →ₗ[ℂ] Algebra k)
    (h : ∀ U, gaussianCovarianceFunctional C U = a * gaussianCovarianceFunctional C' (L U))
    (X : GaussianExternalAlgebra m k) :
    R (externalCovarianceFunctional C X) =
      a • externalCovarianceFunctional C' (hmsosSampledGaussianLift L R X) := by
  let A := R.comp (externalCovarianceFunctional (d := k) C)
  let B := a • ((externalCovarianceFunctional (d := k) C').comp (hmsosSampledGaussianLift L R))
  have he : A = B := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span m k)
    rintro _ ⟨p, q, r, u, v, e, _, _, rfl⟩
    simp only [A, B, LinearMap.comp_apply, LinearMap.smul_apply, gaussianExternalWord,
      sampledGaussianLift_separated, externalCovarianceFunctional_separated, map_smul, smul_smul, h]
  exact LinearMap.congr_fun he X

/-- Telescope the discarded determinant on a finite sampled history while
leaving the selected modes in the exterior algebra. The selected readout
at each stage includes the re-expression of the remaining quadratic in
that stage's field units. This equality applies before terminal Berezin
integration (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledGaussian_prefix_of_discardedSteps {m k : ℕ}
    (J : ℕ) (C : ℕ → Matrix (Fin m) (Fin m) ℂ) (a : ℕ → ℂ)
    (L : ℕ → Algebra m →ₗ[ℂ] Algebra m) (R Q : ℕ → Algebra k →ₗ[ℂ] Algebra k)
    (hL : ∀ j < J, ∀ U, gaussianCovarianceFunctional (C j) U =
      a j * gaussianCovarianceFunctional (C (j + 1)) (L j U))
    (hQ : ∀ j < J, Q j = (Q (j + 1)).comp (R j))
    (X : GaussianExternalAlgebra m k) :
    let W : ℕ → GaussianExternalAlgebra m k :=
      fun j => Nat.rec X (fun i U => hmsosSampledGaussianLift (L i) (R i) U) j
    Q 0 (externalCovarianceFunctional (C 0) X) =
      (∏ j ∈ Finset.range J, a j) • Q J (externalCovarianceFunctional (C J) (W J)) := by
  intro W
  have hp (k' : ℕ) (hk : k' ≤ J) :
      Q 0 (externalCovarianceFunctional (C 0) X) =
        (∏ j ∈ Finset.range k', a j) • Q k' (externalCovarianceFunctional (C k') (W k')) := by
    induction k' with
    | zero => simp [W]
    | succ j ih =>
      have hj : j < J := Nat.lt_of_succ_le hk
      rw [ih hj.le, hQ j hj, LinearMap.comp_apply,
        hmsosSampledGaussian_liftStep_of_discardedIdentity _ _ _ _ _ (hL j hj),
        map_smul, smul_smul, Finset.prod_range_succ]
  exact hp J le_rfl

/-- Substitute one field scale on both colours after multiplying by the
given diagonal quadratic exponential. This is used both for a selected
kinetic correction and for the final selected Gaussian. -/
@[expose] noncomputable def hmsosSampledSelectedMap {k : ℕ}
    (t : ℂ) (d : Fin k → ℂ) : Algebra k →ₗ[ℂ] Algebra k :=
  (ExteriorAlgebra.map (t • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)))
    |>.toLinearMap.comp (LinearMap.mulRight ℂ (bilinearExp k (Matrix.diagonal d)))

private theorem sampledSelected_map_form {k : ℕ} (s : ℂ) (d : Fin k → ℂ) :
    ExteriorAlgebra.map (s • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k))
      (bilinearForm k (Matrix.diagonal d)) =
      bilinearForm k (Matrix.diagonal fun i => s ^ 2 * d i) := by
  simp only [bilinearForm, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sum, map_smul, pair, map_mul,
    psiB, psiW, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply, LinearMap.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_smul, smul_smul]
  congr 1
  ring

private theorem sampledSelected_map_exp {k : ℕ} (s : ℂ) (d : Fin k → ℂ) :
    ExteriorAlgebra.map (s • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k))
      (bilinearExp k (Matrix.diagonal d)) =
      bilinearExp k (Matrix.diagonal fun i => s ^ 2 * d i) := by
  rw [map_bilinearExp, sampledSelected_map_form, stoppedBilinearExp_eq_exp]

/-- On the cutoff plateau, the retained fields undergo only the field
change and kinetic multiplication. The removed kinetic term is exactly
the increment of the selected quadratic, even when a selected
momentum is the Fermi point (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledSelectedMap_step {k : ℕ}
    (s s' t Z Z' z : ℂ) (L R : Fin k → ℂ)
    (hscale : s' * t = s) (hZ : s ^ 2 = Z) (hZ' : s' ^ 2 = Z')
    (hZne : Z ≠ 0) (hZ'ne : Z' ≠ 0) (hz : Z' = Z * (1 + z)) :
    hmsosSampledSelectedMap s (fun i => L i + R i / Z) =
      (hmsosSampledSelectedMap s' (fun i => L i + R i / Z')).comp
        (hmsosSampledSelectedMap t (fun i => -z * L i)) := by
  let f (q : ℂ) := ExteriorAlgebra.map (q • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k))
  have hf (U : Algebra k) : f s' (f t U) = f s U := by
    change _ = ExteriorAlgebra.map _ U
    dsimp only [f]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, smul_smul, hscale]
  have hquad :
      Matrix.diagonal (fun i => s ^ 2 * (-z * L i)) +
        Matrix.diagonal (fun i => s' ^ 2 * (L i + R i / Z')) =
        Matrix.diagonal (fun i => s ^ 2 * (L i + R i / Z)) := by
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [hZ, hZ', mul_add, mul_add, mul_div_cancel₀ _ hZ'ne, mul_div_cancel₀ _ hZne, hz]
    ring
  apply LinearMap.ext
  intro U
  change f s (U * bilinearExp k _) =
    f s' (f t (U * bilinearExp k _) * bilinearExp k _)
  rw [map_mul (f s'), hf, map_mul (f s), map_mul (f s), mul_assoc]
  simp only [f, sampledSelected_map_exp]
  rw [← stoppedBilinearExp_add, hquad]

end TiltedIsing.Impl.Transfer
