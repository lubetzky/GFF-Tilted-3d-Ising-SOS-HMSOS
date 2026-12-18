-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-!
# Finite Grassmann and Berezin calculus

This module uses the fully anticommuting exterior algebra convention. The source at
§5.2 [`sec:grassmann-input`], chooses Berezin normalization so the free integral is
`det K`. This is the same free normalization as LL24 v3 Definition 8.4 and Proposition 8.5, while
LL24 lets variables of different colors commute. The conventions differ by the normalization sign
of the top monomial. The convention here fixes products in the order `ψ_b ψ_w`; with this ordering the
one-pair two-point function has sign `+1`.

## Statements

These declarations are infrastructure; they do not register or replace graph nodes.

### Item 1: LL24 v3 Definition 8.4

```lean
theorem berezin_diagonal_pairs (n : ℕ) :
    berezin n (List.ofFn fun i : Fin n => pair i i).prod = 1
```

- Quantifier: `n : ℕ`; both colors use `Fin n`, giving the specified equal cardinalities and
  an explicit identity bijection.
- Normalization: `pair i i` has black-white order, and the complete diagonal product integrates
  to one. `berezin_monomial` gives zero for every other basis monomial.
- Commutation: `generator_anticommute` gives the fully anticommuting convention.
- Finite series: `bilinearExp` is the finite series; `bilinearForm_pow_eq_zero` and
  `bilinearExp_eq_finiteExp` prove its truncation is complete and independent of any longer cutoff.

### Nilpotence and completeness of the quadratic exponential

```lean
theorem bilinearForm_pow_eq_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n K ^ (n + 1) = 0
```

- Quantifiers: every dimension `n` and every complex square kernel `K`, including `n = 0`.
- Hypotheses: none; square-zero row forms and their commutation are proved dependencies.
- Conclusion: power `n + 1` vanishes, so all higher exponential terms vanish as well.
- Completeness: `bilinearExp_eq_finiteExp` identifies the defined exponential with every longer
  finite truncation. This implements the finite-series convention of LL24 v3 Definition 8.4.

### Item 2: LL24 v3 Proposition 8.5; §5.2 [`sec:grassmann-input`]

```lean
theorem berezin_exp_bilinear {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    berezin n (bilinearExp n K) = Matrix.det K
```

- Quantifiers: every `n` and every complex square matrix `K`, with rows black and columns white.
- Hypotheses: none; no invertibility or proof ingredient is added.
- Conclusion: the integral of the finite quadratic exponential is `Matrix.det K`, with sign `+1`.
- Constant scope: no constants are introduced.
- Explicit sign check: `berezin_permuted_pairs` gives `σ.sign` for every complete permutation
  pairing, and `prod_pairs_eq_wedges` derives the sign used in the normalization.
-/

@[expose] public section

namespace TiltedIsing.Impl.Grassmann

/-- The generator space for `n` black and `n` white Grassmann variables. The first `n`
coordinates are black and the last `n` are white. -/
abbrev GeneratorSpace (n : ℕ) := Fin (2 * n) → ℂ

/-- The finite-dimensional exterior algebra on the `2n` color-labelled generators. -/
abbrev Algebra (n : ℕ) := ExteriorAlgebra ℂ (GeneratorSpace n)

/-- The ordered monomial basis of the exterior algebra. -/
noncomputable def monomialBasis (n : ℕ) :
    Module.Basis (Finset (Fin (2 * n))) ℂ (Algebra n) :=
  Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (2 * n)))

/-- The coordinate in the top-degree monomial of the ordered exterior-algebra basis. -/
noncomputable def topCoefficient (n : ℕ) : Algebra n →ₗ[ℂ] ℂ :=
  (monomialBasis n).coord Finset.univ

/-- The sign converting the standard black-then-white top monomial to the pair ordering
`ψ_b₀ ψ_w₀ ⋯ ψ_bₙ₋₁ ψ_wₙ₋₁`. -/
def pairNormalization (n : ℕ) : ℂ := (-1 : ℂ) ^ (n * (n - 1) / 2)

/-- The Berezin integral is the normalized coefficient of the top-degree monomial. The
normalization is chosen so the free quadratic integral equals the determinant. -/
noncomputable def berezin (n : ℕ) : Algebra n →ₗ[ℂ] ℂ :=
  (pairNormalization n) • topCoefficient n

/-- The black generator indexed by `i`. -/
noncomputable def psiB {n : ℕ} (i : Fin n) : Algebra n :=
  ExteriorAlgebra.ι ℂ (Pi.single (i.castLE (by omega)) 1)

/-- The white generator indexed by `j`. -/
noncomputable def psiW {n : ℕ} (j : Fin n) : Algebra n :=
  ExteriorAlgebra.ι ℂ (Pi.single ⟨n + j.val, by omega⟩ 1)

/-- The black-white pair in the fixed order. -/
noncomputable def pair {n : ℕ} (i j : Fin n) : Algebra n := psiB i * psiW j

/-- The quadratic Grassmann form associated with a square matrix, with rows indexed by black
variables and columns by white variables. -/
noncomputable def bilinearForm (n : ℕ) (K : Matrix (Fin n) (Fin n) ℂ) : Algebra n :=
  ∑ i, ∑ j, (K i j) • pair i j

/-- The finite exponential polynomial of a nilpotent element, truncated before `degree`. -/
noncomputable def finiteExp {n : ℕ} (degree : ℕ) (x : Algebra n) : Algebra n :=
  ∑ k ∈ Finset.range degree, ((Nat.factorial k : ℂ)⁻¹) • x ^ k

/-- The finite exponential of the Grassmann bilinear form. Since the form has degree two, the
terms through degree `n` are the complete exponential series. -/
noncomputable def bilinearExp (n : ℕ) (K : Matrix (Fin n) (Fin n) ℂ) : Algebra n :=
  finiteExp (n + 1) (bilinearForm n K)

/-- The Berezin integral of an ordered exterior-algebra basis monomial vanishes unless it is the
unique top monomial. -/
theorem berezin_monomial (n : ℕ) (s : Finset (Fin (2 * n))) :
    berezin n (monomialBasis n s) =
      if s = Finset.univ then pairNormalization n else 0 := by
  simp [berezin, topCoefficient, Module.Basis.coord_apply, Finsupp.single_apply]

/-- Every generator in the exterior model is square-zero. -/
theorem generator_sq_zero (n : ℕ) (v : GeneratorSpace n) :
    ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ v = 0 :=
  ExteriorAlgebra.ι_sq_zero v

/-- The generators anticommute, as required by the fully exterior convention. -/
theorem generator_anticommute (n : ℕ) (v w : GeneratorSpace n) :
    ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w =
      -(ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v) := by
  have h := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (M := GeneratorSpace n) v w
  exact eq_neg_of_add_eq_zero_left h

/-- The sign normalization makes the one-pair Berezin integral positive. -/
theorem berezin_one_pair : berezin 1 (pair 0 0) = 1 := by
  have hOrder : Finset.orderEmbOfFin (Finset.univ : Finset (Fin 2)) (by simp) =
      OrderEmbedding.ofStrictMono id strictMono_id := by
    have hCard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    exact (Finset.orderEmbOfFin_unique' (s := Finset.univ) (k := 2) hCard
      (f := OrderEmbedding.ofStrictMono id strictMono_id) (by simp)).symm
  have hOrderEmb : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (s := (Finset.univ : Finset (Fin 2))) (by simp)) =
      OrderEmbedding.ofStrictMono id strictMono_id := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact hOrder
  have hmon : monomialBasis 1 (Finset.univ : Finset (Fin 2)) =
      ExteriorAlgebra.ιMulti ℂ 2 (fun i : Fin 2 => Pi.single i 1) := by
    change (Pi.basisFun ℂ (Fin 2)).ExteriorAlgebra Finset.univ = _
    rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin 2)) (n := 2) (by simp)]
    rw [ExteriorAlgebra.ιMulti_family, hOrderEmb]
    simp [Pi.basisFun_apply, Matrix.vecTail]
  have hpair : pair (0 : Fin 1) 0 =
      ExteriorAlgebra.ιMulti ℂ 2 (fun i : Fin 2 => Pi.single i 1) := by
    change (ExteriorAlgebra.ι ℂ (Pi.single (0 : Fin 2) 1)) *
      (ExteriorAlgebra.ι ℂ (Pi.single (1 : Fin 2) 1)) = _
    rw [ExteriorAlgebra.ιMulti_apply]
    simp [List.ofFn_succ]
  rw [hpair, ← hmon]
  simp [berezin, topCoefficient, pairNormalization]

/-- An even product of two generators commutes with every generator. -/
theorem generator_pair_commute (n : ℕ) (u v w : GeneratorSpace n) :
    Commute (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v)
      (ExteriorAlgebra.ι ℂ w) := by
  change (_ * _) * _ = _ * (_ * _)
  rw [mul_assoc, generator_anticommute n v w, mul_neg, ← mul_assoc,
    generator_anticommute n u w, neg_mul, neg_neg, mul_assoc]

/-- Even products of two generators commute with each other. -/
theorem generator_pairs_commute (n : ℕ) (u v w z : GeneratorSpace n) :
    Commute (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v)
      (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ z) :=
  (generator_pair_commute n u v w).mul_right (generator_pair_commute n u v z)

/-- A product of two generators is square-zero. -/
theorem generator_pair_sq_zero (n : ℕ) (u v : GeneratorSpace n) :
    (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) ^ 2 = 0 := by
  rw [pow_two, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℂ v),
    generator_anticommute n v u, neg_mul, mul_neg,
    ← mul_assoc, ← mul_assoc, generator_sq_zero, zero_mul, zero_mul, neg_zero]

/-- The white linear combination in row `i` of the quadratic form. -/
noncomputable def rowVector {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : GeneratorSpace n :=
  ∑ j, K i j • Pi.single ⟨n + j.val, by omega⟩ 1

/-- The square-zero row summand in the factorization of the quadratic exponential. -/
noncomputable def rowForm {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : Algebra n :=
  psiB i * ExteriorAlgebra.ι ℂ (rowVector K i)

/-- The row form is the sum of its black-white pairs. -/
theorem rowForm_eq_sum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    rowForm K i = ∑ j, K i j • pair i j := by
  simp [rowForm, rowVector, pair, psiW, map_sum, Finset.mul_sum]

/-- The quadratic form is the sum of the row forms. -/
theorem bilinearForm_eq_sum_rows {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n K = ∑ i, rowForm K i := by
  simp only [bilinearForm, rowForm_eq_sum]

/-- Each row factor is square-zero. -/
theorem rowForm_sq_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    rowForm K i ^ 2 = 0 :=
  generator_pair_sq_zero n _ _

/-- The row factors commute because they have even degree. -/
theorem rowForm_commute {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Commute (rowForm K i) (rowForm K j) :=
  generator_pairs_commute n _ _ _ _

/-- A finite sum of commuting square-zero elements has the expected nilpotence bound. -/
theorem sum_sq_zero_pow {ι A : Type*} [Ring A] (s : Finset ι) (q : ι → A)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (q i) (q j))
    (hs : ∀ i ∈ s, q i ^ 2 = 0) : (∑ i ∈ s, q i) ^ (s.card + 1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    apply Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
      (Commute.sum_right s q (q a) fun j hj => hc a (by simp) j (by simp [hj]))
      (hs a (by simp))
      (ih (fun i hi j hj => hc i (by simp [hi]) j (by simp [hj]))
        (fun i hi => hs i (by simp [hi])))
    omega

/-- The bilinear form vanishes at power `n + 1`; the finite exponential has no omitted terms. -/
theorem bilinearForm_pow_eq_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n K ^ (n + 1) = 0 := by
  rw [bilinearForm_eq_sum_rows]
  simpa using sum_sq_zero_pow Finset.univ (rowForm K)
    (fun i _ j _ => rowForm_commute K i j) (fun i _ => rowForm_sq_zero K i)

/-- The binomial expansion when the second summand is square-zero. -/
theorem add_sq_zero_pow_succ {n : ℕ} (x y : Algebra n) (hc : Commute x y)
    (hy : y ^ 2 = 0) (k : ℕ) :
    (x + y) ^ (k + 1) = x ^ (k + 1) + (k + 1 : ℂ) • (x ^ k * y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x + y), ih]
    have hyx : y * x = x * y := hc.eq.symm
    have hyy : y * y = 0 := by simpa [pow_two] using hy
    simp only [add_mul, mul_add, smul_mul_assoc, mul_assoc, hyx, hyy,
      mul_zero, smul_zero, add_zero]
    rw [← mul_assoc, ← pow_succ, ← pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

/-- Adding the last term of the truncated exponential. -/
theorem finiteExp_succ {n : ℕ} (m : ℕ) (x : Algebra n) :
    finiteExp (m + 1) x = finiteExp m x + ((m.factorial : ℂ)⁻¹) • x ^ m := by
  exact Finset.sum_range_succ _ _

/-- The finite exponential factors when a commuting square-zero summand is added. -/
theorem finiteExp_add_sq_zero {n : ℕ} (m : ℕ) (x y : Algebra n)
    (hc : Commute x y) (hx : x ^ m = 0) (hy : y ^ 2 = 0) :
    finiteExp (m + 1) (x + y) = finiteExp m x * (1 + y) := by
  have hcoeff (k : ℕ) : ((Nat.factorial (k + 1) : ℂ)⁻¹) * (k + 1 : ℂ) =
      (Nat.factorial k : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [mul_assoc, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hk, mul_one]
  have hexpand : finiteExp (m + 1) (x + y) =
      finiteExp (m + 1) x + finiteExp m x * y := by
    unfold finiteExp
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun k =>
      ((Nat.factorial k : ℂ)⁻¹) • x ^ k)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    simp_rw [add_sq_zero_pow_succ x y hc hy, smul_add, smul_smul, hcoeff]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    simp_rw [smul_mul_assoc]
    abel
  rw [hexpand, finiteExp_succ, hx, smul_zero, add_zero, mul_add, mul_one]

/-- The exponential polynomial preserves commutation. -/
theorem finiteExp_commute {n : ℕ} (m : ℕ) (x y : Algebra n) (hc : Commute x y) :
    Commute (finiteExp m x) y := by
  apply Commute.sum_left
  intro k _
  change (((Nat.factorial k : ℂ)⁻¹) • x ^ k) * y =
    y * (((Nat.factorial k : ℂ)⁻¹) • x ^ k)
  simp only [smul_mul_assoc, mul_smul_comm, (hc.pow_left k).eq]

/-- A list version of the nilpotence bound, allowing repeated or zero summands. -/
theorem list_sum_sq_zero_pow {A : Type*} [Ring A] (l : List A)
    (hc : ∀ x ∈ l, ∀ y ∈ l, Commute x y) (hs : ∀ x ∈ l, x ^ 2 = 0) :
    l.sum ^ (l.length + 1) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    apply Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
      (Commute.list_sum_right a l fun b hb => hc a (by simp) b (by simp [hb]))
      (hs a (by simp))
      (ih (fun x hx y hy => hc x (by simp [hx]) y (by simp [hy]))
        (fun x hx => hs x (by simp [hx])))
    omega

/-- The finite exponential of a sum of commuting square-zero elements is the ordered product
of their linear exponentials. This proof uses only finite sums and the square-zero binomial
identity, without analytic exponential theory. -/
theorem finiteExp_list_sum_sq_zero {n : ℕ} (l : List (Algebra n))
    (hc : ∀ x ∈ l, ∀ y ∈ l, Commute x y) (hs : ∀ x ∈ l, x ^ 2 = 0) :
    finiteExp (l.length + 1) l.sum = (l.map fun x => 1 + x).prod := by
  induction l with
  | nil => simp [finiteExp]
  | cons a l ih =>
    have hc' : ∀ x ∈ l, ∀ y ∈ l, Commute x y :=
      fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])
    have hs' : ∀ x ∈ l, x ^ 2 = 0 := fun x hx => hs x (by simp [hx])
    have hcomm : Commute l.sum a :=
      Commute.list_sum_left a l fun x hx => hc x (by simp [hx]) a (by simp)
    simp only [List.length_cons, List.sum_cons, List.map_cons, List.prod_cons]
    rw [add_comm a, finiteExp_add_sq_zero (l.length + 1) l.sum a hcomm
      (list_sum_sq_zero_pow l hc' hs') (hs a (by simp))]
    have hpoly := (finiteExp_commute (l.length + 1) l.sum a hcomm).eq
    rw [mul_add, mul_one, hpoly, add_mul, one_mul, ih hc' hs']

/-- The finite quadratic exponential factors into one linear factor per black row, in the
canonical `Fin n` order. This is the first step of the determinant expansion. -/
theorem bilinearExp_eq_prod_rows {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearExp n K = (List.ofFn fun i => 1 + rowForm K i).prod := by
  have h := finiteExp_list_sum_sq_zero (List.ofFn (rowForm K))
    (by simpa only [List.mem_ofFn] using
      (fun x hx y hy => by
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        exact rowForm_commute K i j))
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact rowForm_sq_zero K i)
  simpa [bilinearExp, bilinearForm_eq_sum_rows, List.sum_ofFn, List.map_ofFn, Function.comp_def] using h

/-- Every black-white pair is central in the full exterior algebra. -/
theorem pair_commute {n : ℕ} (i j : Fin n) (F : Algebra n) : Commute (pair i j) F := by
  induction F using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commute_algebraMap_right r _
  | ι v => exact generator_pair_commute n _ _ v
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

/-- The quadratic form commutes with every insertion, since it has even degree. -/
theorem bilinearForm_commute {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    Commute (bilinearForm n K) F := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  change (K i j • pair i j) * F = F * (K i j • pair i j)
  simp only [smul_mul_assoc, mul_smul_comm, (pair_commute i j F).eq]

/-- The quadratic exponential is central, so rewriting is valid with either multiplication
order for every insertion. -/
theorem bilinearExp_commute {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    Commute (bilinearExp n K) F :=
  finiteExp_commute (n + 1) _ _ (bilinearForm_commute K F)

/-- All homogeneous degrees other than the top degree integrate to zero. -/
theorem berezin_eq_zero_of_mem_exteriorPower {n k : ℕ} (x : Algebra n)
    (hx : x ∈ ⋀[ℂ]^k (GeneratorSpace n)) (hk : k ≠ 2 * n) : berezin n x = 0 := by
  have hcoord : topCoefficient n x = 0 := by
    change (monomialBasis n).repr x Finset.univ = 0
    simp only [monomialBasis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
    apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
    · simpa using hk
    · exact hx
  simp [berezin, hcoord]

/-- A wedge product with the wrong number of generators integrates to zero. -/
theorem berezin_ιMulti_eq_zero {n k : ℕ} (v : Fin k → GeneratorSpace n)
    (hk : k ≠ 2 * n) : berezin n (ExteriorAlgebra.ιMulti ℂ k v) = 0 :=
  berezin_eq_zero_of_mem_exteriorPower _ (ExteriorAlgebra.ιMulti_range ℂ k ⟨v, rfl⟩) hk

/-- The full row product expands into one term for each choice of a white index in each row.
Noninjective choices must subsequently be eliminated by the exterior-algebra relations. -/
theorem prod_rows_eq_sum_functions {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    (List.ofFn (rowForm K)).prod =
      ∑ f : Fin n → Fin n, (∏ i, K i (f i)) • (List.ofFn fun i => pair i (f i)).prod := by
  let p := MultilinearMap.mkPiAlgebraFin ℂ n (Algebra n)
  change p (rowForm K) = ∑ f : Fin n → Fin n, (∏ i, K i (f i)) • p (fun i => pair i (f i))
  simp_rw [funext (rowForm_eq_sum K)]
  rw [p.map_sum]
  simp_rw [p.map_smul_univ]

/-- Extending a truncated exponential beyond a vanishing power does not change it. -/
theorem finiteExp_stable {n : ℕ} (x : Algebra n) {m d : ℕ}
    (hx : x ^ m = 0) (hmd : m ≤ d) : finiteExp d x = finiteExp m x := by
  unfold finiteExp
  symm
  apply Finset.sum_subset (Finset.range_mono hmd)
  intro k _ hk
  have hmk : m ≤ k := Nat.le_of_not_gt (by simpa using hk)
  simp [pow_eq_zero_of_le hmk hx]

/-- Any truncation containing degrees zero through `n` gives the same quadratic exponential. -/
theorem bilinearExp_eq_finiteExp {n d : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hd : n + 1 ≤ d) : bilinearExp n K = finiteExp d (bilinearForm n K) :=
  (finiteExp_stable _ (bilinearForm_pow_eq_zero K) hd).symm

/-- The scalar unit is the empty basis monomial. -/
theorem monomialBasis_empty (n : ℕ) : monomialBasis n ∅ = 1 := by
  change (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra ∅ = 1
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * n)))
    (n := 0) (by simp)]
  exact ExteriorAlgebra.ιMulti_zero_apply _

/-- In positive dimension a scalar cannot contain the top monomial. -/
theorem berezin_one_of_pos {n : ℕ} (hn : 0 < n) : berezin n 1 = 0 := by
  rw [← monomialBasis_empty n, berezin_monomial]
  have hne : (∅ : Finset (Fin (2 * n))) ≠ Finset.univ := by
    intro h
    have he : (0 : ℕ) = 2 * n := by simpa using congrArg Finset.card h
    omega
  simp [hne]

/-- The exponential in the one-pair case, including the constant term. -/
theorem bilinearExp_one (K : Matrix (Fin 1) (Fin 1) ℂ) :
    bilinearExp 1 K = 1 + K 0 0 • pair 0 0 := by
  simp [bilinearExp_eq_prod_rows, rowForm_eq_sum, List.ofFn_succ]

/-- The determinant normalization for a one-pair kernel. This is also the base-case sign
check for the full determinant theorem requested by LL24 v3 Proposition 8.5. -/
theorem berezin_exp_bilinear_one (K : Matrix (Fin 1) (Fin 1) ℂ) :
    berezin 1 (bilinearExp 1 K) = Matrix.det K := by
  rw [bilinearExp_one, map_add, map_smul, berezin_one_of_pos (by omega), berezin_one_pair]
  simp

/-- In the one-pair case, inserting the pair leaves its integral equal to one. -/
theorem berezin_pair_exp_one (K : Matrix (Fin 1) (Fin 1) ℂ) :
    berezin 1 (pair 0 0 * bilinearExp 1 K) = 1 := by
  have hz : pair (0 : Fin 1) 0 * pair 0 0 = 0 := by
    simpa [pow_two, pair, psiB, psiW] using
      generator_pair_sq_zero 1 (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1)
  simp only [bilinearExp_one, mul_add, mul_one, mul_smul_comm, hz, smul_zero, add_zero,
    berezin_one_pair]

/-- The top basis monomial is the wedge of the coordinate basis in its fixed order. -/
theorem monomialBasis_univ (n : ℕ) : monomialBasis n Finset.univ =
    ExteriorAlgebra.ιMulti ℂ (2 * n) (Pi.basisFun ℂ (Fin (2 * n))) := by
  have hOrder : Finset.orderEmbOfFin (Finset.univ : Finset (Fin (2 * n))) (by simp) =
      OrderEmbedding.ofStrictMono id strictMono_id := by
    exact (Finset.orderEmbOfFin_unique' (s := Finset.univ) (k := 2 * n) (by simp)
      (f := OrderEmbedding.ofStrictMono id strictMono_id) (by simp)).symm
  have hOrderEmb : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (s := (Finset.univ : Finset (Fin (2 * n)))) (by simp)) =
      OrderEmbedding.ofStrictMono id strictMono_id := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact hOrder
  change (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra Finset.univ = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * n)))
    (n := 2 * n) (by simp)]
  rw [ExteriorAlgebra.ιMulti_family, hOrderEmb]
  rfl

/-- The coefficient of a top-degree wedge is the determinant of its coordinate vectors. This
reduces the remaining permutation-sign calculation to ordinary matrix determinants. -/
theorem topCoefficient_ιMulti (n : ℕ) (v : Fin (2 * n) → GeneratorSpace n) :
    topCoefficient n (ExteriorAlgebra.ιMulti ℂ (2 * n) v) = Matrix.det v := by
  let f := (topCoefficient n).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ (2 * n))
  have hb : f (Pi.basisFun ℂ (Fin (2 * n))) = 1 := by
    change topCoefficient n (ExteriorAlgebra.ιMulti ℂ (2 * n) _) = 1
    rw [← monomialBasis_univ]
    simp [topCoefficient]
  have hf := f.eq_smul_basis_det (Pi.basisFun ℂ (Fin (2 * n)))
  have hv := congrArg (fun g => g v) hf
  simpa [f, hb, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Pi.basisFun_repr, Matrix.det_transpose, Matrix.det, Pi.smul_apply, smul_eq_mul] using hv

/-- A quadratic row form is homogeneous of exterior degree two. -/
theorem rowForm_mem_exteriorPower {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    rowForm K i ∈ ⋀[ℂ]^2 (GeneratorSpace n) := by
  exact SetLike.mul_mem_graded
    (show psiB i ∈ ⋀[ℂ]^1 (GeneratorSpace n) from by
      simpa only [ExteriorAlgebra.exteriorPower, pow_one, psiB] using LinearMap.mem_range_self
        (ExteriorAlgebra.ι ℂ) (Pi.single (i.castLE (by omega)) 1))
    (show ExteriorAlgebra.ι ℂ (rowVector K i) ∈ ⋀[ℂ]^1 (GeneratorSpace n) from by
      simpa only [ExteriorAlgebra.exteriorPower, pow_one, psiB] using LinearMap.mem_range_self
        (ExteriorAlgebra.ι ℂ) (rowVector K i))

/-- The quadratic form is homogeneous of degree two. -/
theorem bilinearForm_mem_exteriorPower {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n K ∈ ⋀[ℂ]^2 (GeneratorSpace n) := by
  rw [bilinearForm_eq_sum_rows]
  exact Submodule.sum_mem _ fun i _ => rowForm_mem_exteriorPower K i

/-- In the Gaussian exponential only the term of power `n` contributes to the integral. -/
theorem berezin_exp_eq_top_power {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    berezin n (bilinearExp n K) =
      (Nat.factorial n : ℂ)⁻¹ * berezin n (bilinearForm n K ^ n) := by
  rw [bilinearExp, finiteExp, map_sum]
  rw [Finset.sum_eq_single n]
  · exact map_smul _ _ _
  · intro k _ hkn
    rw [map_smul]
    have hmem : bilinearForm n K ^ k ∈ ⋀[ℂ]^(2 * k) (GeneratorSpace n) := by
      simpa [smul_eq_mul, Nat.mul_comm] using
        SetLike.pow_mem_graded k (bilinearForm_mem_exteriorPower K)
    rw [berezin_eq_zero_of_mem_exteriorPower _ hmem (by omega), smul_zero]
  · simp

/-- At the maximal nonvanishing power of a sum of commuting square-zero elements, every
summand occurs once, in `length!` possible orders. -/
theorem list_sum_pow_length {n : ℕ} (l : List (Algebra n))
    (hc : ∀ x ∈ l, ∀ y ∈ l, Commute x y) (hs : ∀ x ∈ l, x ^ 2 = 0) :
    l.sum ^ l.length = (Nat.factorial l.length : ℂ) • l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc' : ∀ x ∈ l, ∀ y ∈ l, Commute x y :=
      fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])
    have hs' : ∀ x ∈ l, x ^ 2 = 0 := fun x hx => hs x (by simp [hx])
    have hcomm : Commute l.sum a :=
      Commute.list_sum_left a l fun x hx => hc x (by simp [hx]) a (by simp)
    have hp : Commute l.prod a :=
      Commute.list_prod_left l a fun x hx => hc x (by simp [hx]) a (by simp)
    simp only [List.sum_cons, List.length_cons, List.prod_cons]
    rw [add_comm a, add_sq_zero_pow_succ l.sum a hcomm (hs a (by simp)),
      list_sum_sq_zero_pow l hc' hs', zero_add, ih hc' hs', smul_mul_assoc, hp.eq,
      smul_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- Degree extraction and the factorial count reduce the free Gaussian integral to the full
ordered row product. The remaining step for the determinant theorem is its top-coefficient sign. -/
theorem berezin_exp_eq_prod_rows {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    berezin n (bilinearExp n K) = berezin n (List.ofFn (rowForm K)).prod := by
  have hpow := list_sum_pow_length (List.ofFn (rowForm K))
    (by
      intro x hx y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact rowForm_commute K i j)
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact rowForm_sq_zero K i)
  simp only [List.sum_ofFn, List.length_ofFn] at hpow
  rw [berezin_exp_eq_top_power, bilinearForm_eq_sum_rows, hpow, map_smul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

/-- Moving one generator across a wedge of `k` generators contributes `(-1)^k`. -/
theorem generator_mul_ιMulti (n k : ℕ) (z : GeneratorSpace n)
    (v : Fin k → GeneratorSpace n) :
    ExteriorAlgebra.ι ℂ z * ExteriorAlgebra.ιMulti ℂ k v =
      (-1 : ℂ) ^ k • (ExteriorAlgebra.ιMulti ℂ k v * ExteriorAlgebra.ι ℂ z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, generator_anticommute n,
      neg_mul, mul_assoc, ih (Matrix.vecTail v)]
    simp [pow_succ, mul_assoc]

/-- The explicit normalization sign obeys the recursion for moving a white generator across
all remaining black generators. -/
theorem pairNormalization_succ (k : ℕ) :
    pairNormalization (k + 1) = pairNormalization k * (-1 : ℂ) ^ k := by
  simp only [pairNormalization, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, pow_add, mul_comm]

/-- Sorting a product of black-white pairs into a black wedge followed by a white wedge
produces exactly the normalization sign. The vectors may be arbitrary linear combinations. -/
theorem prod_pairs_eq_wedges (n k : ℕ) (u v : Fin k → GeneratorSpace n) :
    (List.ofFn fun i => ExteriorAlgebra.ι ℂ (u i) * ExteriorAlgebra.ι ℂ (v i)).prod =
      pairNormalization k •
        (ExteriorAlgebra.ιMulti ℂ k u * ExteriorAlgebra.ιMulti ℂ k v) := by
  induction k with
  | zero => simp [pairNormalization]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => u i.succ) (fun i => v i.succ)]
    rw [mul_smul_comm]
    have hsort : (ExteriorAlgebra.ι ℂ (u 0) * ExteriorAlgebra.ι ℂ (v 0)) *
        (ExteriorAlgebra.ιMulti ℂ k (fun i => u i.succ) *
          ExteriorAlgebra.ιMulti ℂ k (fun i => v i.succ)) =
        (-1 : ℂ) ^ k • ((ExteriorAlgebra.ι ℂ (u 0) *
          ExteriorAlgebra.ιMulti ℂ k (fun i => u i.succ)) *
          (ExteriorAlgebra.ι ℂ (v 0) * ExteriorAlgebra.ιMulti ℂ k (fun i => v i.succ))) := by
      rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℂ (v 0)), generator_mul_ιMulti,
        smul_mul_assoc, mul_smul_comm]
      simp only [mul_assoc]
    rw [hsort, smul_smul, ← pairNormalization_succ]
    simp only [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, Function.comp_def]

/-- The coordinate vectors of the black generators. -/
noncomputable def blackVector {n : ℕ} (i : Fin n) : GeneratorSpace n :=
  Pi.single (i.castLE (by omega)) 1

/-- The coordinate vectors of the white generators. -/
noncomputable def whiteVector {n : ℕ} (j : Fin n) : GeneratorSpace n :=
  Pi.single ⟨n + j.val, by omega⟩ 1

/-- The linear embedding of white coordinates into the full generator space. -/
noncomputable def whiteEmbedding (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] GeneratorSpace n :=
  (Pi.basisFun ℂ (Fin n)).constr ℂ whiteVector

/-- Applying the white embedding to a matrix row gives its white row vector. -/
theorem whiteEmbedding_row {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    whiteEmbedding n (K i) = rowVector K i := by
  simp [whiteEmbedding, Module.Basis.constr_apply_fintype, rowVector, whiteVector]

/-- In the fixed coordinate order the full black wedge followed by the full white wedge is
exactly the top basis monomial. -/
theorem wedges_eq_monomialBasis (n : ℕ) :
    ExteriorAlgebra.ιMulti ℂ n (blackVector (n := n)) *
      ExteriorAlgebra.ιMulti ℂ n (whiteVector (n := n)) = monomialBasis n Finset.univ := by
  symm
  rw [monomialBasis_univ]
  simp only [ExteriorAlgebra.ιMulti_apply]
  conv_lhs => rw [List.ofFn_congr (two_mul n)]
  rw [List.ofFn_add, List.prod_append]
  congr 1 <;> congr 1 <;> congr 1
  · funext i
    congr 1
    simp [blackVector, Pi.basisFun_apply]
  · funext i
    congr 1
    simp only [whiteVector, Pi.basisFun_apply]
    congr 1

/-- The normalization sign is its own inverse. -/
theorem pairNormalization_mul_self (n : ℕ) :
    pairNormalization n * pairNormalization n = 1 := by
  rw [pairNormalization, ← mul_pow]
  simp

/-- The complete product of diagonal pairs has integral one, in every dimension. -/
theorem berezin_diagonal_pairs (n : ℕ) :
    berezin n (List.ofFn fun i : Fin n => pair i i).prod = 1 := by
  change berezin n (List.ofFn fun i =>
    ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)).prod = 1
  rw [prod_pairs_eq_wedges, wedges_eq_monomialBasis, map_smul, berezin_monomial]
  simp only [ite_true, smul_eq_mul, pairNormalization_mul_self]

/-- The scalar alternating map obtained by fixing all black generators and integrating the
white wedge. -/
noncomputable def whiteIntegral (n : ℕ) : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ :=
  ((berezin n).comp (LinearMap.mulLeft ℂ (ExteriorAlgebra.ιMulti ℂ n
    (blackVector (n := n))))).compAlternatingMap
      ((ExteriorAlgebra.ιMulti ℂ n).compLinearMap (whiteEmbedding n))

/-- The white integral evaluated on matrix rows. -/
theorem whiteIntegral_matrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    whiteIntegral n K = berezin n
      (ExteriorAlgebra.ιMulti ℂ n (blackVector (n := n)) *
        ExteriorAlgebra.ιMulti ℂ n (rowVector K)) := by
  change berezin n (ExteriorAlgebra.ιMulti ℂ n blackVector *
    ExteriorAlgebra.ιMulti ℂ n (fun i => whiteEmbedding n (K i))) = _
  simp_rw [whiteEmbedding_row]

/-- Evaluating the alternating white integral on the coordinate basis gives the chosen
normalization sign. -/
theorem whiteIntegral_basis (n : ℕ) :
    whiteIntegral n (Pi.basisFun ℂ (Fin n)) = pairNormalization n := by
  have hemb : (whiteEmbedding n) ∘ (Pi.basisFun ℂ (Fin n)) = whiteVector := by
    funext j
    simp [whiteEmbedding]
  change berezin n (ExteriorAlgebra.ιMulti ℂ n blackVector *
    ExteriorAlgebra.ιMulti ℂ n ((whiteEmbedding n) ∘ (Pi.basisFun ℂ (Fin n)))) = _
  rw [hemb, wedges_eq_monomialBasis, berezin_monomial]
  simp

/-- The alternating white integral is its value on the coordinate basis times the matrix
determinant. -/
theorem whiteIntegral_eq_det {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    whiteIntegral n K = pairNormalization n * Matrix.det K := by
  have h := congrArg (fun f => f K)
    ((whiteIntegral n).eq_smul_basis_det (Pi.basisFun ℂ (Fin n)))
  change whiteIntegral n K = whiteIntegral n (Pi.basisFun ℂ (Fin n)) *
    (Pi.basisFun ℂ (Fin n)).det K at h
  rw [whiteIntegral_basis] at h
  simpa [Module.Basis.det_apply, Module.Basis.toMatrix_apply,
    Pi.basisFun_repr, Matrix.det_transpose, Matrix.det, Pi.smul_apply, smul_eq_mul] using h

/-- The integral of the full row product is the determinant. Pair sorting contributes a
normalization sign, which cancels the sign of the fixed top coefficient. -/
theorem berezin_prod_rows {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    berezin n (List.ofFn (rowForm K)).prod = Matrix.det K := by
  change berezin n (List.ofFn fun i =>
    ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (rowVector K i)).prod = _
  rw [prod_pairs_eq_wedges, map_smul, ← whiteIntegral_matrix, whiteIntegral_eq_det,
    smul_eq_mul, ← mul_assoc, pairNormalization_mul_self, one_mul]

/-- LL24 v3 Proposition 8.5, in the fully anticommuting convention:
the free Gaussian Berezin integral is the determinant, with sign `+1`. Both colors use the
same explicit `Fin n` indexing, fixing the black-white bijection. This is the identity consumed
at §5.2 [`sec:grassmann-input`]. -/
theorem berezin_exp_bilinear {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    berezin n (bilinearExp n K) = Matrix.det K := by
  rw [berezin_exp_eq_prod_rows, berezin_prod_rows]

/-- The quadratic form is additive in the kernel. -/
theorem bilinearForm_add {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n (K + L) = bilinearForm n K + bilinearForm n L := by
  simp [bilinearForm, add_smul, Finset.sum_add_distrib]

/-- A kernel with one unit entry represents one black-white pair. -/
theorem bilinearForm_single {n : ℕ} (b w : Fin n) :
    bilinearForm n (Matrix.of (Pi.single b (Pi.single w 1))) = pair b w := by
  simp [bilinearForm, Pi.single_apply, ite_apply, ite_smul]

/-- Adding a single pair to the quadratic form multiplies its exponential by `1 + pair`.
The extra truncation term vanishes by the proved degree bound. -/
theorem bilinearExp_add_single {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n) :
    bilinearExp n (K + Matrix.of (Pi.single b (Pi.single w 1))) =
      bilinearExp n K * (1 + pair b w) := by
  rw [bilinearExp_eq_finiteExp (d := n + 2) _ (by omega),
    bilinearForm_add, bilinearForm_single]
  exact finiteExp_add_sq_zero (n + 1) _ _ (bilinearForm_commute K _)
    (bilinearForm_pow_eq_zero K) (generator_pair_sq_zero n _ _)

/-- A complete product pairing black index `i` with white index `σ i` has integral `sign σ`.
This explicitly checks that no hidden choice of the black-white bijection changes the sign. -/
theorem berezin_permuted_pairs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    berezin n (List.ofFn fun i => pair i (σ i)).prod = (σ.sign : ℂ) := by
  let K : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id
  have hrow (i : Fin n) : rowForm K i = pair i (σ i) := by
    simp [rowForm_eq_sum, K, Matrix.one_apply, eq_comm]
  have h := berezin_prod_rows K
  rw [show rowForm K = (fun i => pair i (σ i)) from funext hrow] at h
  simpa only [K, Matrix.det_permute, Matrix.det_one, mul_one] using h

end TiltedIsing.Impl.Grassmann
