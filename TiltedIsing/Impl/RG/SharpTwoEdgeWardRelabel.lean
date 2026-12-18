-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
public import TiltedIsing.Impl.Grassmann.ExpAdd
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic

/-! # Relabeling the generator pairs of a finite Grassmann algebra

A bijection `e : Fin n ≃ Fin m` of pair labels induces the algebra map `grassmannRelabel e`
sending the black generator `i` to the black generator `e i` and the white generator `j` to the
white generator `e j`. It is the carrier map between two finite Grassmann models whose generator
pairs are enumerated differently.

* `gaussianExpectation_grassmannRelabel_of_mem`: if the two covariances correspond
  (`K'⁻¹ (e a) (e b) = K⁻¹ a b`), the two Gaussian expectations agree on the subalgebra generated
  by the black-white pairs (`grassmannPairSubalgebra`). The proof is the pair-word Wick rule
  (`gaussianExpectation_pairWord_wick`): the Wick determinant of the relabeled word is the
  determinant of the same matrix.
* `grassmannRelabel_grassmannExp`: the map commutes with the finite Grassmann exponential.
* Membership lemmas: pairs, white-black products, finite exponentials.
-/

@[expose] public section

open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

variable {n m : ℕ}

/-- The generator bijection induced by a bijection of pair labels: black `i ↦` black `e i`,
white `j ↦` white `e j`. -/
noncomputable def grassmannGeneratorEquiv (e : Fin n ≃ Fin m) : Fin (2 * n) ≃ Fin (2 * m) :=
  (finCongr (two_mul n)).trans (finSumFinEquiv.symm.trans ((e.sumCongr e).trans
    (finSumFinEquiv.trans (finCongr (two_mul m).symm))))

theorem grassmannGeneratorEquiv_black (e : Fin n ≃ Fin m) (i : Fin n) :
    grassmannGeneratorEquiv e (i.castLE (by omega)) = (e i).castLE (by omega) := by
  have h1 : (finCongr (two_mul n)) (i.castLE (by omega)) = Fin.castAdd n i := Fin.ext rfl
  simp only [grassmannGeneratorEquiv, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
  exact Fin.ext rfl

theorem grassmannGeneratorEquiv_white (e : Fin n ≃ Fin m) (j : Fin n) :
    grassmannGeneratorEquiv e ⟨n + j.val, by omega⟩ = ⟨m + (e j).val, by omega⟩ := by
  have h1 : (finCongr (two_mul n)) ⟨n + j.val, by omega⟩ = Fin.natAdd n j := Fin.ext rfl
  simp only [grassmannGeneratorEquiv, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  exact Fin.ext rfl

/-- The linear map of generator spaces moving the coordinate `a` to
`grassmannGeneratorEquiv e a`. -/
noncomputable def grassmannGeneratorRelabel (e : Fin n ≃ Fin m) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (LinearEquiv.funCongrLeft ℂ ℂ (grassmannGeneratorEquiv e).symm).toLinearMap

theorem grassmannGeneratorRelabel_single (e : Fin n ≃ Fin m) (a : Fin (2 * n)) :
    grassmannGeneratorRelabel e (Pi.single a 1) = Pi.single (grassmannGeneratorEquiv e a) 1 := by
  funext b
  simp only [grassmannGeneratorRelabel, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- **The relabeling map** of the finite Grassmann algebras. -/
noncomputable def grassmannRelabel (e : Fin n ≃ Fin m) : Algebra n →ₐ[ℂ] Algebra m :=
  ExteriorAlgebra.map (grassmannGeneratorRelabel e)

@[simp] theorem grassmannRelabel_psiB (e : Fin n ≃ Fin m) (i : Fin n) :
    grassmannRelabel e (psiB i) = psiB (e i) := by
  unfold grassmannRelabel psiB
  rw [ExteriorAlgebra.map_apply_ι, grassmannGeneratorRelabel_single,
    grassmannGeneratorEquiv_black]

@[simp] theorem grassmannRelabel_psiW (e : Fin n ≃ Fin m) (j : Fin n) :
    grassmannRelabel e (psiW j) = psiW (e j) := by
  unfold grassmannRelabel psiW
  rw [ExteriorAlgebra.map_apply_ι, grassmannGeneratorRelabel_single,
    grassmannGeneratorEquiv_white]

@[simp] theorem grassmannRelabel_pair (e : Fin n ≃ Fin m) (i j : Fin n) :
    grassmannRelabel e (pair i j) = pair (e i) (e j) := by
  unfold pair
  rw [map_mul, grassmannRelabel_psiB, grassmannRelabel_psiW]

theorem grassmannRelabel_pairWord (e : Fin n ≃ Fin m) :
    ∀ {d : ℕ} (b w : Fin d → Fin n),
      grassmannRelabel e (List.ofFn fun k => pair (b k) (w k)).prod =
        (List.ofFn fun k => pair (e (b k)) (e (w k))).prod
  | 0, b, w => by simp
  | d + 1, b, w => by
    rw [List.ofFn_succ, List.prod_cons, map_mul, grassmannRelabel_pair,
      grassmannRelabel_pairWord e (fun k => b k.succ) (fun k => w k.succ), List.ofFn_succ,
      List.prod_cons]

/-- Pair labels are equinumerous, so the two algebras have the same dimension. -/
theorem eq_of_grassmannLabelEquiv (e : Fin n ≃ Fin m) : n = m := by
  simpa using Fintype.card_congr e

theorem grassmannRelabel_finiteExp (e : Fin n ≃ Fin m) (k : ℕ) (x : Algebra n) :
    grassmannRelabel e (finiteExp k x) = finiteExp k (grassmannRelabel e x) := by
  unfold finiteExp
  simp only [map_sum, map_smul, map_pow]

/-- The relabeling commutes with the finite Grassmann exponential. -/
theorem grassmannRelabel_grassmannExp (e : Fin n ≃ Fin m) (V : Algebra n)
    (hE : GrassmannEven V) (hS : grassmannScalarPart n V = 0)
    (hE' : GrassmannEven (grassmannRelabel e V))
    (hS' : grassmannScalarPart m (grassmannRelabel e V) = 0) :
    grassmannRelabel e (grassmannExp V hE hS) = grassmannExp (grassmannRelabel e V) hE' hS' := by
  have hnm := eq_of_grassmannLabelEquiv e
  subst hnm
  unfold grassmannExp
  exact grassmannRelabel_finiteExp e _ V

theorem grassmannRelabel_grassmannExp_of_eq (e : Fin n ≃ Fin m) (V : Algebra n)
    (hE : GrassmannEven V) (hS : grassmannScalarPart n V = 0) {W : Algebra m}
    (hW : grassmannRelabel e V = W) (hE' : GrassmannEven W) (hS' : grassmannScalarPart m W = 0) :
    grassmannRelabel e (grassmannExp V hE hS) = grassmannExp W hE' hS' := by
  subst hW
  exact grassmannRelabel_grassmannExp e V hE hS hE' hS'

/-! ### Invariance of the Gaussian expectation -/

/-- On `d`-pair words the relabeled expectation is the original one. -/
theorem gaussianExpectation_grassmannRelabel_of_mem_pairHomogeneous {d : ℕ}
    (e : Fin n ≃ Fin m) (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (K' : Matrix (Fin m) (Fin m) ℂ) (hK' : K'.det ≠ 0)
    (hinv : ∀ a b, K'⁻¹ (e a) (e b) = K⁻¹ a b) {x : Algebra n}
    (hx : x ∈ pairHomogeneous n d) :
    gaussianExpectation K' hK' (grassmannRelabel e x) = gaussianExpectation K hK x := by
  rw [← gaussianExpectationLinearMap_apply K' hK', ← gaussianExpectationLinearMap_apply K hK]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, w, rfl⟩ := hx
    rw [grassmannRelabel_pairWord, gaussianExpectationLinearMap_apply,
      gaussianExpectationLinearMap_apply, gaussianExpectation_pairWord_wick,
      gaussianExpectation_pairWord_wick]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hinv]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, map_smul]

private theorem list_prod_mem_pairHomogeneous' :
    ∀ l : List (Algebra n), (∀ x ∈ l, ∃ d, x ∈ pairHomogeneous n d) →
      ∃ d, l.prod ∈ pairHomogeneous n d
  | [], _ => ⟨0, by simpa using one_mem_pairHomogeneous n⟩
  | a :: l, h => by
    obtain ⟨d, hd⟩ := h a (by simp)
    obtain ⟨e, he⟩ := list_prod_mem_pairHomogeneous' l fun x hx => h x (by simp [hx])
    exact ⟨d + e, by rw [List.prod_cons]; exact mul_mem_pairHomogeneous hd he⟩

/-- The subalgebra generated by the black-white pairs. -/
noncomputable def grassmannPairSubalgebra (n : ℕ) : Subalgebra ℂ (Algebra n) :=
  Algebra.adjoin ℂ (Set.range fun ij : Fin n × Fin n => pair ij.1 ij.2)

theorem pair_mem_grassmannPairSubalgebra (i j : Fin n) :
    pair i j ∈ grassmannPairSubalgebra n :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

/-- A white-black product is minus a pair. -/
theorem psiW_mul_psiB (j i : Fin n) : psiW j * psiB i = -pair i j := by
  unfold psiW psiB pair
  exact generator_anticommute n _ _

theorem psiW_mul_psiB_mem_grassmannPairSubalgebra (j i : Fin n) :
    psiW j * psiB i ∈ grassmannPairSubalgebra n := by
  rw [psiW_mul_psiB]
  exact Subalgebra.neg_mem _ (pair_mem_grassmannPairSubalgebra i j)

theorem finiteExp_mem_grassmannPairSubalgebra (k : ℕ) {x : Algebra n}
    (hx : x ∈ grassmannPairSubalgebra n) : finiteExp k x ∈ grassmannPairSubalgebra n :=
  Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx j) _

theorem grassmannExp_mem_grassmannPairSubalgebra {V : Algebra n} (hE : GrassmannEven V)
    (hS : grassmannScalarPart n V = 0) (hV : V ∈ grassmannPairSubalgebra n) :
    grassmannExp V hE hS ∈ grassmannPairSubalgebra n :=
  finiteExp_mem_grassmannPairSubalgebra _ hV

/-- **The Gaussian expectations of two relabeled models agree** on the pair subalgebra, when
their covariances correspond under the relabeling. -/
theorem gaussianExpectation_grassmannRelabel_of_mem (e : Fin n ≃ Fin m)
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (K' : Matrix (Fin m) (Fin m) ℂ)
    (hK' : K'.det ≠ 0) (hinv : ∀ a b, K'⁻¹ (e a) (e b) = K⁻¹ a b) {x : Algebra n}
    (hx : x ∈ grassmannPairSubalgebra n) :
    gaussianExpectation K' hK' (grassmannRelabel e x) = gaussianExpectation K hK x := by
  have hx' : x ∈ Submodule.span ℂ (Submonoid.closure
      (Set.range fun ij : Fin n × Fin n => pair ij.1 ij.2) : Set (Algebra n)) := by
    rw [← Algebra.adjoin_eq_span]; exact hx
  clear hx
  let f : Algebra n →ₗ[ℂ] ℂ :=
    (gaussianExpectationLinearMap K' hK').comp (grassmannRelabel e).toLinearMap
  have key : f x = gaussianExpectationLinearMap K hK x := by
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
      obtain ⟨d, hd⟩ := list_prod_mem_pairHomogeneous' l fun z hz => by
        obtain ⟨ij, rfl⟩ := hl z hz
        exact ⟨1, pair_mem_pairHomogeneous ij.1 ij.2⟩
      simp only [f, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        gaussianExpectationLinearMap_apply]
      exact gaussianExpectation_grassmannRelabel_of_mem_pairHomogeneous e K hK K' hK' hinv hd
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  simpa [f, gaussianExpectationLinearMap_apply] using key

/-- Diagonal kernels: the covariance condition is the agreement of the diagonal entries. -/
theorem relabel_inv_diagonal (e : Fin n ≃ Fin m) (c : Fin n → ℂ) (c' : Fin m → ℂ)
    (hc : ∀ a, c' (e a) = c a) (hc0 : ∀ a, c a ≠ 0) (a b : Fin n) :
    (Matrix.diagonal fun i => (c' i)⁻¹)⁻¹ (e a) (e b) =
      (Matrix.diagonal fun i => (c i)⁻¹)⁻¹ a b := by
  have hu : ∀ (k : ℕ) (d : Fin k → ℂ), (∀ i, d i ≠ 0) →
      (Matrix.diagonal fun i => (d i)⁻¹)⁻¹ = Matrix.diagonal d := by
    intro k d hd
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  have hc0' : ∀ i, c' i ≠ 0 := fun i => by
    rw [show i = e (e.symm i) by simp, hc]; exact hc0 _
  rw [hu n c hc0, hu m c' hc0']
  simp only [Matrix.diagonal_apply, e.injective.eq_iff, hc]

end TiltedIsing.Impl.RG
