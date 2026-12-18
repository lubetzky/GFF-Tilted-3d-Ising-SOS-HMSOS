-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
public import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-!
# Black-field scaling of finite Grassmann Gaussian expectations

Let `K` be a finite Grassmann kernel with covariance `C = K⁻¹`, and let `K'` be the kernel whose
covariance is `C' = C · diag(μ)`. The Wick rule expresses the Gaussian expectation of a pair word
`ψ_{b₁}ψ̄_{w₁} ⋯ ψ_{b_d}ψ̄_{w_d}` as `det [C (w_j) (b_i)]`. Since `C'(w_j)(b_i) = μ(b_i) C(w_j)(b_i)`,
the expectation under `K'` is the expectation under `K` of the word with every black generator
`ψ_i` multiplied by `μ i` (`referenceLatticeGaussianExpectation_blackScaling`). The black-field
scaling is the algebra endomorphism `referenceLatticeBlackScaling μ` of the exterior algebra, so the
identity extends to the span of all pair words (`referenceLatticePairSpan`), which is closed under
products and contains every finite exponential of its elements.

This is the field-scaling lemma used to compare the interacting reference partition functionals of
two carrier data whose covariances differ by chirality-dependent constants
(`ReferenceLatticeInteractingBridge.lean`).
-/

@[expose] public section

open Classical
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-! ### The black-field scaling endomorphism -/

/-- Generator weights: black generator `i` by `μ i`, white generators fixed. -/
noncomputable def referenceLatticeBlackScalingWeights {n : ℕ} (μ : Fin n → ℂ)
    (a : Fin (2 * n)) : ℂ :=
  if h : a.val < n then μ ⟨a.val, h⟩ else 1

/-- The diagonal linear map on the generator space with the given weights. -/
noncomputable def referenceLatticeGeneratorScaling {n : ℕ} (s : Fin (2 * n) → ℂ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n where
  toFun v := fun a => s a * v a
  map_add' v w := by funext a; simp [mul_add]
  map_smul' c v := by funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The algebra endomorphism multiplying each black generator `ψ_i` by `μ i` and fixing the white
generators. -/
noncomputable def referenceLatticeBlackScaling {n : ℕ} (μ : Fin n → ℂ) :
    Algebra n →ₐ[ℂ] Algebra n :=
  ExteriorAlgebra.map (referenceLatticeGeneratorScaling (referenceLatticeBlackScalingWeights μ))

private theorem referenceLatticeGeneratorScaling_single {n : ℕ} (s : Fin (2 * n) → ℂ)
    (a : Fin (2 * n)) :
    referenceLatticeGeneratorScaling s (Pi.single a 1) = s a • Pi.single a 1 := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [referenceLatticeGeneratorScaling]
  · simp [referenceLatticeGeneratorScaling, hb]

theorem referenceLatticeBlackScaling_psiB {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    referenceLatticeBlackScaling μ (psiB i) = μ i • psiB i := by
  unfold referenceLatticeBlackScaling psiB
  rw [ExteriorAlgebra.map_apply_ι, referenceLatticeGeneratorScaling_single, map_smul]
  congr 1
  simp [referenceLatticeBlackScalingWeights, Fin.castLE]

theorem referenceLatticeBlackScaling_psiW {n : ℕ} (μ : Fin n → ℂ) (j : Fin n) :
    referenceLatticeBlackScaling μ (psiW j) = psiW j := by
  unfold referenceLatticeBlackScaling psiW
  rw [ExteriorAlgebra.map_apply_ι, referenceLatticeGeneratorScaling_single, map_smul]
  simp [referenceLatticeBlackScalingWeights]

theorem referenceLatticeBlackScaling_pair {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) :
    referenceLatticeBlackScaling μ (pair i j) = μ i • pair i j := by
  unfold pair
  rw [map_mul, referenceLatticeBlackScaling_psiB, referenceLatticeBlackScaling_psiW,
    smul_mul_assoc]

theorem referenceLatticeBlackScaling_pairWord {n : ℕ} (μ : Fin n → ℂ) :
    ∀ {d : ℕ} (b w : Fin d → Fin n),
      referenceLatticeBlackScaling μ (List.ofFn fun k => pair (b k) (w k)).prod =
        (∏ k, μ (b k)) • (List.ofFn fun k => pair (b k) (w k)).prod
  | 0, b, w => by simp
  | d + 1, b, w => by
    rw [List.ofFn_succ, List.prod_cons, map_mul, referenceLatticeBlackScaling_pair,
      referenceLatticeBlackScaling_pairWord μ (fun k => b k.succ) (fun k => w k.succ),
      smul_mul_smul_comm, Fin.prod_univ_succ]

/-- The black-field scaling multiplies the rows of a bilinear form. -/
theorem referenceLatticeBlackScaling_bilinearForm {n : ℕ} (μ : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    referenceLatticeBlackScaling μ (bilinearForm n M) =
      bilinearForm n (Matrix.of fun i j => μ i * M i j) := by
  simp only [bilinearForm, map_sum, map_smul, referenceLatticeBlackScaling_pair, smul_smul,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (M i j) (μ i)]

/-- The black-field scaling commutes with the finite exponential. -/
theorem referenceLatticeBlackScaling_finiteExp {n : ℕ} (μ : Fin n → ℂ) (m : ℕ) (x : Algebra n) :
    referenceLatticeBlackScaling μ (finiteExp m x) = finiteExp m (referenceLatticeBlackScaling μ x) :=
  by simp only [finiteExp, map_sum, map_smul, map_pow]

/-- The black-field scaling commutes with the Grassmann exponential. -/
theorem referenceLatticeBlackScaling_grassmannExp {n : ℕ} (μ : Fin n → ℂ) {V W : Algebra n}
    (hV : GrassmannEven V) (hV' : grassmannScalarPart n V = 0) (hW : GrassmannEven W)
    (hW' : grassmannScalarPart n W = 0) (hVW : referenceLatticeBlackScaling μ V = W) :
    referenceLatticeBlackScaling μ (grassmannExp V hV hV') = grassmannExp W hW hW' := by
  simp only [grassmannExp]
  rw [referenceLatticeBlackScaling_finiteExp, hVW]

/-! ### The span of pair words -/

/-- Linear combinations of products of field pairs of any length. -/
def referenceLatticePairSpan (n : ℕ) : Submodule ℂ (Algebra n) :=
  Submodule.span ℂ
    {x | ∃ (d : ℕ) (b w : Fin d → Fin n), x = (List.ofFn fun i => pair (b i) (w i)).prod}

theorem referenceLatticePairSpan_one_mem (n : ℕ) : (1 : Algebra n) ∈ referenceLatticePairSpan n :=
  Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, by simp⟩

theorem referenceLatticePairSpan_pair_mem {n : ℕ} (i j : Fin n) :
    pair i j ∈ referenceLatticePairSpan n :=
  Submodule.subset_span ⟨1, fun _ => i, fun _ => j, by simp⟩

theorem referenceLatticePairSpan_mul_mem {n : ℕ} {x y : Algebra n}
    (hx : x ∈ referenceLatticePairSpan n) (hy : y ∈ referenceLatticePairSpan n) :
    x * y ∈ referenceLatticePairSpan n := by
  have h : referenceLatticePairSpan n * referenceLatticePairSpan n ≤
      referenceLatticePairSpan n := by
    rw [referenceLatticePairSpan, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨d, b, w, rfl⟩, y, ⟨e, b', w', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨d + e, Fin.append b b', Fin.append w w', ?_⟩
    dsimp only
    rw [← List.prod_append, ← List.ofFn_fin_append]
    congr 2
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  exact h (Submodule.mul_mem_mul hx hy)

theorem referenceLatticePairSpan_pow_mem {n : ℕ} {x : Algebra n}
    (hx : x ∈ referenceLatticePairSpan n) (k : ℕ) : x ^ k ∈ referenceLatticePairSpan n := by
  induction k with
  | zero => simpa using referenceLatticePairSpan_one_mem n
  | succ k ih =>
    rw [pow_succ]
    exact referenceLatticePairSpan_mul_mem ih hx

theorem referenceLatticePairSpan_bilinearForm_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n M ∈ referenceLatticePairSpan n :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (referenceLatticePairSpan_pair_mem i j)

theorem referenceLatticePairSpan_finiteExp_mem {n : ℕ} {x : Algebra n}
    (hx : x ∈ referenceLatticePairSpan n) (m : ℕ) : finiteExp m x ∈ referenceLatticePairSpan n :=
  Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (referenceLatticePairSpan_pow_mem hx k)

theorem referenceLatticePairSpan_grassmannExp_mem {n : ℕ} {x : Algebra n}
    (hx : x ∈ referenceLatticePairSpan n) (hE : GrassmannEven x)
    (hS : grassmannScalarPart n x = 0) :
    grassmannExp x hE hS ∈ referenceLatticePairSpan n :=
  referenceLatticePairSpan_finiteExp_mem hx _

/-! ### The field-scaling lemma -/

/-- **Field scaling of Gaussian expectations.** If the covariance of `K'` is the covariance of
`K` with its columns multiplied by `μ`, `K'⁻¹ = K⁻¹ · diag(μ)`, then the `K'`-expectation of any
linear combination of pair words is the `K`-expectation of its black-field scaling by `μ`. -/
theorem referenceLatticeGaussianExpectation_blackScaling {n : ℕ}
    (K K' : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (hK' : K'.det ≠ 0) (μ : Fin n → ℂ)
    (hinv : K'⁻¹ = K⁻¹ * Matrix.diagonal μ) {x : Algebra n}
    (hx : x ∈ referenceLatticePairSpan n) :
    gaussianExpectation K' hK' x =
      gaussianExpectation K hK (referenceLatticeBlackScaling μ x) := by
  rw [← gaussianExpectationLinearMap_apply K' hK', ← gaussianExpectationLinearMap_apply K hK]
  change gaussianExpectationLinearMap K' hK' x =
    ((gaussianExpectationLinearMap K hK).comp (referenceLatticeBlackScaling μ).toLinearMap) x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, b, w, rfl⟩ := hx
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, referenceLatticeBlackScaling_pairWord,
      map_smul, gaussianExpectationLinearMap_apply, gaussianExpectationLinearMap_apply,
      gaussianExpectation_pairWord_wick, gaussianExpectation_pairWord_wick, hinv, smul_eq_mul]
    rw [show (Matrix.of fun i j => (K⁻¹ * Matrix.diagonal μ) (w j) (b i)) =
        Matrix.of fun i j => μ (b i) * K⁻¹ (w j) (b i) by
      ext i j
      simp [Matrix.mul_diagonal, mul_comm]]
    exact Matrix.det_mul_column (fun i => μ (b i)) _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

end TiltedIsing.Impl.RG
