-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.TorusFirstStepBerezinFubini
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import all TiltedIsing.Impl.RG.ReferenceUVExternalGaussianFubini
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # The unnormalized fast Berezin integral with surviving modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers
open scoped TensorProduct

private noncomputable def lastMode_externalBerezin (m k : ℕ) :
    GaussianExternalAlgebra m k →ₗ[ℂ] Algebra k :=
  (TensorProduct.lid ℂ (Algebra k)).toLinearMap.comp
    ((TensorProduct.map (berezin m) LinearMap.id).comp
      ((GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace m))
        (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace k))).symm.toLinearMap.comp
          (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace m) (GeneratorSpace k)).toLinearMap))

private theorem lastMode_externalBerezin_separated {m k : ℕ}
    (F : Algebra m) (Q : Algebra k) :
    lastMode_externalBerezin m k
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace k)) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace k)) Q) =
      berezin m F • Q := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp [lastMode_externalBerezin]

private theorem lastMode_partialBerezin_eq_external {m k : ℕ} (Y : Algebra (m + k)) :
    firstStepFastBerezinPartial m k Y =
      lastMode_externalBerezin m k (ExteriorAlgebra.map (firstStepJointGeneratorSplit m k) Y) := by
  classical
  let J := ExteriorAlgebra.map (firstStepJointGeneratorSplit m k)
  suffices h : firstStepFastBerezinPartial m k =
      (lastMode_externalBerezin m k).comp J.toLinearMap from LinearMap.congr_fun h Y
  apply (monomialBasis (m + k)).ext
  intro s
  let sf := firstStepGaussianFastCoordinates m k s
  let ss := firstStepGaussianSlowCoordinates m k s
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  conv_rhs => rw [splitMonomial s]
  rw [map_smul J, map_mul J, map_smul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    firstStepJointGeneratorSplit_comp_fast, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    firstStepJointGeneratorSplit_comp_slow, lastMode_externalBerezin_separated]
  change _ = firstStepGaussianReorderingSign m k s • (berezin m (monomialBasis m sf) • monomialBasis k ss)
  rw [firstStepFastBerezinPartial, Module.Basis.constr_basis, berezin_monomial]
  have hmatch (t : Finset (Fin (2 * k))) :
      s = firstStepFastGeneratorCoordinates m k ∪ firstStepSlowGeneratorCoordinates m k t ↔
        sf = Finset.univ ∧ ss = t := by
    let ef := firstStepFastGeneratorEmbedding m k
    let es := firstStepSlowGeneratorEmbedding m k
    have hdis (i : Fin (2 * m)) (j : Fin (2 * k)) :
        firstStepFastGeneratorEmbedding m k i ≠ firstStepSlowGeneratorEmbedding m k j := by
      intro h
      exact Sum.inl_ne_inr ((firstStepSplitGeneratorIndex m k).symm.injective h)
    constructor
    · intro h
      constructor
      · ext i
        simp [sf, firstStepGaussianFastCoordinates, h, firstStepFastGeneratorCoordinates]
      · ext j
        simp [ss, firstStepGaussianSlowCoordinates, h, firstStepFastGeneratorCoordinates,
          firstStepSlowGeneratorCoordinates, hdis]
    · rintro ⟨hf, hs⟩
      ext i
      rcases h : firstStepSplitGeneratorIndex m k i with a | a
      · have ha : ef a = i := (Equiv.symm_apply_eq _).mpr h.symm
        have hmem : a ∈ sf := hf.symm ▸ Finset.mem_univ _
        have hi : ef a ∈ s := (Finset.mem_filter.mp hmem).2
        rw [← ha]
        simp [hi, firstStepFastGeneratorCoordinates, ef]
      · have ha : es a = i := (Equiv.symm_apply_eq _).mpr h.symm
        rw [← ha]
        have hmem : es a ∈ s ↔ a ∈ ss := by simp [ss, es, firstStepGaussianSlowCoordinates]
        rw [hmem, hs]
        simp [firstStepFastGeneratorCoordinates, firstStepSlowGeneratorCoordinates, es, hdis]
  simp only [hmatch]
  by_cases hf : sf = Finset.univ
  · have hs : firstStepGaussianReorderingSign m k s = firstStepBerezinCrossingSign m k ss := by
      unfold firstStepGaussianReorderingSign firstStepBerezinCrossingSign
      change (-1 : ℂ) ^ ((sf.filter fun i => m ≤ i.val).card * _) = _
      have hcard : (Finset.univ.filter fun i : Fin (2 * m) => m ≤ i.val).card = m := by
        have hge : (Finset.univ.filter fun i : Fin (2 * m) => m ≤ i.val) =
            Finset.univ.map ((Fin.natAddEmb m).trans (finCongr (Nat.two_mul m).symm).toEmbedding) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, true_and]
          constructor
          · intro hi
            refine ⟨⟨i.val - m, by omega⟩, Fin.ext ?_⟩
            change m + (i.val - m) = i.val
            omega
          · rintro ⟨j, rfl⟩
            exact Nat.le_add_right _ _
        rw [hge, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hf, hcard]
    simp [hf, hs, smul_smul, mul_comm]
  · simp [hf]

/-- Extract the discarded determinant from a partial Berezin integral while
keeping the entire selected polynomial. This uses the ordinary normalized
Gaussian identity only on the discarded kernel (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_partialBerezin_mul_discardedGaussian {m k : ℕ}
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.det ≠ 0) (Y : Algebra (m + k)) :
    firstStepFastBerezinPartial m k
        (ExteriorAlgebra.map (gaussianGeneratorMap (Fin.castAdd k) (Fin.castAdd k))
          (bilinearExp m K) * Y) =
      K.det • finiteVolumeShellMoment K⁻¹.transpose
        ((LinearMap.fst ℂ _ _).comp (firstStepJointGeneratorSplit m k))
        ((LinearMap.snd ℂ _ _).comp (firstStepJointGeneratorSplit m k)) Y := by
  let U := GeneratorSpace m
  let V := GeneratorSpace k
  let f := LinearMap.inl ℂ U V
  let g := LinearMap.inr ℂ U V
  let J := firstStepJointGeneratorSplit m k
  let Q := ExteriorAlgebra.map f (bilinearExp m K)
  have hmap : J.comp (gaussianGeneratorMap (Fin.castAdd k) (Fin.castAdd k)) = f := by
    rw [← splitFastLinear_eq]
    exact firstStepJointGeneratorSplit_comp_fast m k
  have hj : ((LinearMap.fst ℂ U V).comp J).prod ((LinearMap.snd ℂ U V).comp J) = J := by
    ext x <;> rfl
  rw [lastMode_partialBerezin_eq_external, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, hmap, finiteVolumeShellMoment, hj]
  let L := (lastMode_externalBerezin m k).comp (LinearMap.mulLeft ℂ Q)
  let R := K.det • externalCovarianceFunctional (d := k) K⁻¹.transpose
  change L (ExteriorAlgebra.map J Y) = R (ExteriorAlgebra.map J Y)
  apply DFunLike.congr_fun
  apply exterior_ext_separated
  intro A B
  simp only [L, R, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply]
  change lastMode_externalBerezin m k (ExteriorAlgebra.map f (bilinearExp m K) *
      (ExteriorAlgebra.map f A * ExteriorAlgebra.map g B)) = _
  rw [← mul_assoc, ← map_mul, lastMode_externalBerezin_separated,
    externalCovarianceFunctional_separated, smul_smul, gaussianCovarianceFunctional_eq_gaussianExpectation K hK,
    gaussianExpectationLinearMap_apply]
  rw [(bilinearExp_commute K A).eq]
  congr 1
  unfold gaussianExpectation
  field_simp [hK]

private theorem lastMode_partialBerezin_mul_retained {m k : ℕ}
    (Y : Algebra (m + k)) (B : Algebra k) :
    firstStepFastBerezinPartial m k
        (Y * ExteriorAlgebra.map (gaussianGeneratorMap (Fin.natAdd m) (Fin.natAdd m)) B) =
      firstStepFastBerezinPartial m k Y * B := by
  let J := firstStepJointGeneratorSplit m k
  let U := GeneratorSpace m
  let V := GeneratorSpace k
  let f := LinearMap.inl ℂ U V
  let g := LinearMap.inr ℂ U V
  have hmap : J.comp (gaussianGeneratorMap (Fin.natAdd m) (Fin.natAdd m)) = g := by
    rw [← splitSlowLinear_eq]
    exact firstStepJointGeneratorSplit_comp_slow m k
  rw [lastMode_partialBerezin_eq_external, lastMode_partialBerezin_eq_external, map_mul,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmap]
  let L := (lastMode_externalBerezin m k).comp (LinearMap.mulRight ℂ (ExteriorAlgebra.map g B))
  let R := (LinearMap.mulRight ℂ B).comp (lastMode_externalBerezin m k)
  change L (ExteriorAlgebra.map J Y) = R (ExteriorAlgebra.map J Y)
  apply DFunLike.congr_fun
  apply exterior_ext_separated
  intro C A
  change lastMode_externalBerezin m k
      ((ExteriorAlgebra.map f C * ExteriorAlgebra.map g A) * ExteriorAlgebra.map g B) =
    lastMode_externalBerezin m k (ExteriorAlgebra.map f C * ExteriorAlgebra.map g A) * B
  rw [mul_assoc, ← map_mul, lastMode_externalBerezin_separated, lastMode_externalBerezin_separated,
    smul_mul_assoc]

private theorem lastMode_map_diagonalForm_embedding {n d : ℕ}
    (e : Fin n → Fin d) (a : Fin n → ℂ) :
    ExteriorAlgebra.map (gaussianGeneratorMap e e) (bilinearForm n (Matrix.diagonal a)) =
      ∑ j, a j • pair (e j) (e j) := by
  classical
  have hd : bilinearForm n (Matrix.diagonal a) = ∑ j, a j • pair j j := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [hd, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ExteriorAlgebra.map (gaussianGeneratorMap e e)
    (a j • (ExteriorAlgebra.ι ℂ (blackVector j) * ExteriorAlgebra.ι ℂ (whiteVector j))) = _
  simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, gaussianGeneratorMap_black,
    gaussianGeneratorMap_white]
  rfl

private theorem lastMode_diagonalExp_split {m k : ℕ} (d : Fin (m + k) → ℂ) :
    bilinearExp (m + k) (Matrix.diagonal d) =
      ExteriorAlgebra.map (gaussianGeneratorMap (Fin.castAdd k) (Fin.castAdd k))
        (bilinearExp m (Matrix.diagonal (d ∘ Fin.castAdd k))) *
      ExteriorAlgebra.map (gaussianGeneratorMap (Fin.natAdd m) (Fin.natAdd m))
        (bilinearExp k (Matrix.diagonal (d ∘ Fin.natAdd m))) := by
  classical
  let U := bilinearForm m (Matrix.diagonal (d ∘ Fin.castAdd k))
  let V := bilinearForm k (Matrix.diagonal (d ∘ Fin.natAdd m))
  let f := ExteriorAlgebra.map (gaussianGeneratorMap (Fin.castAdd k : Fin m → _) (Fin.castAdd k))
  let g := ExteriorAlgebra.map (gaussianGeneratorMap (Fin.natAdd m : Fin k → _) (Fin.natAdd m))
  have hform : bilinearForm (m + k) (Matrix.diagonal d) = f U + g V := by
    simp only [f, g, U, V, lastMode_map_diagonalForm_embedding]
    have hd : bilinearForm (m + k) (Matrix.diagonal d) = ∑ j, d j • pair j j := by
      simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
    rw [hd, Fin.sum_univ_add]
    rfl
  have hU : IsNilpotent U := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hV : IsNilpotent V := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hcomm : Commute (f U) (g V) := by
    simp only [f, g, U, V, lastMode_map_diagonalForm_embedding]
    apply Commute.sum_left
    intro i _
    exact (pair_commute _ _ _).smul_left _
  simp only [bipartiteBilinearExp_eq_nilpotent_exp]
  change IsNilpotent.exp (bilinearForm (m + k) (Matrix.diagonal d)) =
    f (IsNilpotent.exp U) * g (IsNilpotent.exp V)
  rw [hform, IsNilpotent.map_exp hU, IsNilpotent.map_exp hV,
    IsNilpotent.exp_add_of_commute hcomm (hU.map f) (hV.map g)]

/-- The diagonal Berezin density integrates only the discarded entries.
The entire retained kinetic exponential stays outside the Gaussian moment,
including when any of its diagonal entries vanish (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_partialBerezin_diagonal {m k : ℕ} (d : Fin (m + k) → ℂ)
    (hd : ∀ j : Fin m, d (Fin.castAdd k j) ≠ 0) (Y : Algebra (m + k)) :
    let K := Matrix.diagonal (d ∘ Fin.castAdd k)
    firstStepFastBerezinPartial m k (Y * bilinearExp (m + k) (Matrix.diagonal d)) =
      K.det • (finiteVolumeShellMoment K⁻¹.transpose
        ((LinearMap.fst ℂ _ _).comp (firstStepJointGeneratorSplit m k))
        ((LinearMap.snd ℂ _ _).comp (firstStepJointGeneratorSplit m k)) Y *
        bilinearExp k (Matrix.diagonal (d ∘ Fin.natAdd m))) := by
  intro K
  have hK : K.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have hfast : Commute
      (ExteriorAlgebra.map (gaussianGeneratorMap (Fin.castAdd k : Fin m → _) (Fin.castAdd k))
        (bilinearExp m K)) Y := by
    have hform := lastMode_map_diagonalForm_embedding (Fin.castAdd k : Fin m → _) (d ∘ Fin.castAdd k)
    change Commute (ExteriorAlgebra.map _ (bilinearExp m (Matrix.diagonal (d ∘ Fin.castAdd k)))) Y
    simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow, hform]
    apply Commute.sum_left
    intro j _
    apply Commute.smul_left
    apply Commute.pow_left
    apply Commute.sum_left
    intro i _
    exact (pair_commute _ _ Y).smul_left _
  rw [lastMode_diagonalExp_split, ← mul_assoc, ← hfast.eq, lastMode_partialBerezin_mul_retained,
    lastMode_partialBerezin_mul_discardedGaussian _ hK, smul_mul_assoc]

end TiltedIsing.Impl.Transfer
