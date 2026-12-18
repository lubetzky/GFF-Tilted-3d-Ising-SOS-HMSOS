-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
public import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFamily
import Mathlib.Tactic

/-!
# The pure-local step as an RG Gaussian functional

Sub-step (3) of the construction lemma bounds the logarithmic (connected)
coefficients of one integration step,
`log ∫ P_g(dξ) e^{λ X(φ + ξ)} = Σ_n λⁿ c_n`, GMT17 (6.52) and GMT20 (6.49)–(6.52)
(A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1406.7710 and arXiv:1904.07526). The
truncated-expectation (Battle–Brydges–Federbush) machinery of the project lives on the joint
exterior algebra `RG.GaussianExternalAlgebra n d` of integrated and external generators, with the
Gaussian functional `RG.externalCovarianceFunctional C`. This file identifies the two-block
algebra of `GMT17TwoBlockGrassmann` with that setting.

## Statement

* `splitAlg: Alg m →ₐ[ℂ] RG.GaussianExternalAlgebra m m` sends `φ_i` (`i < 2m`) to the external
 generator `i`, and `ξ^-_a ↦ ψ_a` (black), `ξ^+_a ↦ \bar ψ_a` (white) on the integrated side.
 `phiEmbed: Grassmann.Algebra m →ₐ[ℂ] Alg m` sends the external generator `i` back to `φ_i`.
* `partialWick_eq_external` (PROVEN): `partialWick g = phiEmbed ∘ E_{diag g} ∘ splitAlg`, with
 `E_{diag g} = RG.externalCovarianceFunctional (Matrix.diagonal g)`. The diagonal covariance is
 the propagator `∫ P_g(dξ) ξ^-_a ξ^+_b = δ_{ab} g_a` of `partialWick`.
* `stepLogCoefficient_eq_cumulant` (PROVEN): the `n`-th logarithmic coefficient of a step is
 `(n!)⁻¹` times the `n`-fold joint cumulant `RG.gaussianCovarianceJointCumulant` of the split
 exponent, pushed back by `phiEmbed`; this is GMT17 (6.52): `c_n = (1/n!) E^T(X; …; X)`.
* `pureLocalVacuumLogCoefficient_eq_cumulant` (PROVEN): the scalar (vacuum) version, with the
 augmentation `ExteriorAlgebra.algebraMapInv` of the external algebra.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

namespace TwoBlock

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

variable {m : ℕ}

/-! ### The splitting of generators -/

/-- The external component of generator `i`: the external coordinate `i` for `i < 2m`. -/
noncomputable def phiPart (i : Fin (4 * m)) : GeneratorSpace m :=
  if h : i.val < 2 * m then Pi.single ⟨i.val, h⟩ 1 else 0

/-- The pair label `a` of `ξ^∓_a`. -/
def xiLabel (i : Fin (4 * m)) : ℕ := (i.val - 2 * m) / 2

theorem xiLabel_lt (i : Fin (4 * m)) : xiLabel i < m := by
  have := i.isLt; unfold xiLabel; omega

/-- The integrated component of generator `i`: `ξ^-_a ↦ ψ_a`, `ξ^+_a ↦ \bar ψ_a`, zero on `φ`. -/
noncomputable def xiPart (i : Fin (4 * m)) : GeneratorSpace m :=
  if 2 * m ≤ i.val then
    (if (i.val - 2 * m) % 2 = 0 then blackVector ⟨xiLabel i, xiLabel_lt i⟩
      else whiteVector ⟨xiLabel i, xiLabel_lt i⟩)
  else 0

/-- External components of the generators. -/
noncomputable def phiGen : Gen m →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (4 * m))).constr ℂ phiPart

/-- Integrated components of the generators. -/
noncomputable def xiGen : Gen m →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (4 * m))).constr ℂ xiPart

/-- The splitting of the two-block algebra into the joint integrated/external algebra. -/
noncomputable def splitAlg : Alg m →ₐ[ℂ] GaussianExternalAlgebra m m :=
  ExteriorAlgebra.map (LinearMap.prod xiGen phiGen)

/-- External generator `i` as `φ_i`. -/
noncomputable def phiEmbedGen : GeneratorSpace m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (2 * m))).constr ℂ fun i => Pi.single ⟨i.val, by omega⟩ 1

/-- The external algebra as the `φ` subalgebra. -/
noncomputable def phiEmbed : Grassmann.Algebra m →ₐ[ℂ] Alg m :=
  ExteriorAlgebra.map phiEmbedGen

theorem single_eq_basisFun (i : Fin (4 * m)) :
    (Pi.single i (1 : ℂ) : Gen m) = Pi.basisFun ℂ (Fin (4 * m)) i :=
  (Pi.basisFun_apply ℂ (Fin (4 * m)) i).symm

theorem phiGen_single (i : Fin (4 * m)) : phiGen (Pi.single i 1 : Gen m) = phiPart i := by
  rw [single_eq_basisFun, phiGen, Module.Basis.constr_basis]

theorem xiGen_single (i : Fin (4 * m)) : xiGen (Pi.single i 1 : Gen m) = xiPart i := by
  rw [single_eq_basisFun, xiGen, Module.Basis.constr_basis]

theorem phiEmbedGen_phiPart {i : Fin (4 * m)} (hi : i.val < 2 * m) :
    phiEmbedGen (phiPart i) = (Pi.single i 1 : Gen m) := by
  have h : (Pi.single (⟨i.val, hi⟩ : Fin (2 * m)) (1 : ℂ) : GeneratorSpace m) =
      Pi.basisFun ℂ (Fin (2 * m)) ⟨i.val, hi⟩ := (Pi.basisFun_apply ℂ _ _).symm
  rw [phiPart, dif_pos hi, h, phiEmbedGen, Module.Basis.constr_basis]

theorem phiPart_of_le {i : Fin (4 * m)} (hi : 2 * m ≤ i.val) : phiPart i = 0 := by
  rw [phiPart, dif_neg (by omega)]

theorem xiPart_of_lt {i : Fin (4 * m)} (hi : i.val < 2 * m) : xiPart i = 0 := by
  simp only [xiPart, show ¬ 2 * m ≤ i.val by omega, ↓reduceIte]

theorem xiLabel_xiIdx (a : Fin m) (p : Bool) : xiLabel (xiIdx a p) = a.val := by
  unfold xiLabel
  have h : (xiIdx a p).val = 2 * m + 2 * a.val + (if p then 1 else 0) := rfl
  rw [h]
  split_ifs <;> omega

theorem xiPart_xiIdx_false (a : Fin m) : xiPart (xiIdx a false) = blackVector a := by
  have hv : (xiIdx a false).val = 2 * m + 2 * a.val + 0 := rfl
  have h1 : 2 * m ≤ (xiIdx a false).val := by omega
  have h2 : ((xiIdx a false).val - 2 * m) % 2 = 0 := by omega
  simp only [xiPart, h1, h2, ↓reduceIte]
  congr 1
  exact Fin.ext (xiLabel_xiIdx a false)

theorem xiPart_xiIdx_true (a : Fin m) : xiPart (xiIdx a true) = whiteVector a := by
  have hv : (xiIdx a true).val = 2 * m + 2 * a.val + 1 := rfl
  have h1 : 2 * m ≤ (xiIdx a true).val := by omega
  have h2 : ¬((xiIdx a true).val - 2 * m) % 2 = 0 := by omega
  simp only [xiPart, h1, h2, ↓reduceIte]
  congr 1
  exact Fin.ext (xiLabel_xiIdx a true)

theorem eq_xiIdx_of_xiLabel {i : Fin (4 * m)} (hi : 2 * m ≤ i.val) (a : Fin m)
    (hl : xiLabel i = a.val) : i = xiIdx a false ∨ i = xiIdx a true := by
  unfold xiLabel at hl
  rcases Nat.even_or_odd (i.val - 2 * m) with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    apply Fin.ext
    have hv : (xiIdx a false).val = 2 * m + 2 * a.val + 0 := rfl
    rw [hv]; omega
  · right
    apply Fin.ext
    have hv : (xiIdx a true).val = 2 * m + 2 * a.val + 1 := rfl
    rw [hv]; omega

/-! ### Ordered monomials -/

/-- The ordered monomial along any increasing enumeration of its index set. -/
theorem basis_eq_ιMulti {S : Finset (Fin (4 * m))} {n : ℕ} (hcard : S.card = n)
    {f : Fin n → Fin (4 * m)} (hf : StrictMono f) (hfS : ∀ k, f k ∈ S) :
    basis m S = ExteriorAlgebra.ιMulti ℂ n (fun k => (Pi.single (f k) 1 : Gen m)) := by
  have hf' := Finset.orderEmbOfFin_unique hcard hfS hf
  change (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra S = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (4 * m))) hcard,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ n (Pi.basisFun ℂ (Fin (4 * m)) ∘ S.orderEmbOfFin hcard) = _
  congr 1
  funext k
  simp only [Function.comp_apply, hf', Pi.basisFun_apply]

/-- The ordered monomial along its own enumeration. -/
theorem basis_eq_ιMulti_self (S : Finset (Fin (4 * m))) :
    basis m S = ExteriorAlgebra.ιMulti ℂ S.card
      (fun k => (Pi.single (S.orderEmbOfFin rfl k) 1 : Gen m)) :=
  basis_eq_ιMulti rfl (S.orderEmbOfFin rfl).strictMono (fun k => S.orderEmbOfFin_mem rfl k)

/-- Two linear maps that agree on the generators of `S` agree on the monomial of `S`. -/
theorem map_basis_congr {N : Type*} [AddCommGroup N] [Module ℂ N] {f g : Gen m →ₗ[ℂ] N}
    {S : Finset (Fin (4 * m))} (h : ∀ i ∈ S, f (Pi.single i 1) = g (Pi.single i 1)) :
    ExteriorAlgebra.map f (basis m S) = ExteriorAlgebra.map g (basis m S) := by
  rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext k
  exact h _ (S.orderEmbOfFin_mem rfl k)

/-- If every index of `P` precedes every index of `Q`, the monomial of `P ∪ Q` is the product. -/
theorem basis_union_of_lt {P Q : Finset (Fin (4 * m))} (h : ∀ i ∈ P, ∀ j ∈ Q, i < j) :
    basis m (P ∪ Q) = basis m P * basis m Q := by
  have hdisj : Disjoint P Q :=
    Finset.disjoint_left.mpr fun i hi hiQ => lt_irrefl i (h i hi i hiQ)
  have hcard : (P ∪ Q).card = P.card + Q.card := Finset.card_union_of_disjoint hdisj
  let u : Fin P.card → Fin (4 * m) := P.orderEmbOfFin rfl
  let v : Fin Q.card → Fin (4 * m) := Q.orderEmbOfFin rfl
  have hu : StrictMono u := (P.orderEmbOfFin rfl).strictMono
  have hv : StrictMono v := (Q.orderEmbOfFin rfl).strictMono
  have huP : ∀ k, u k ∈ P := fun k => P.orderEmbOfFin_mem rfl k
  have hvQ : ∀ k, v k ∈ Q := fun k => Q.orderEmbOfFin_mem rfl k
  have hmono : StrictMono (Fin.append u v) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hij
        exact hu (Fin.lt_def.mpr hij)
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        exact h _ (huP i) _ (hvQ j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        exfalso
        rw [Fin.lt_def] at hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right j =>
        simp only [Fin.append_right]
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hij
        exact hv (Fin.lt_def.mpr (by omega))
  have hmem : ∀ k, Fin.append u v k ∈ P ∪ Q := by
    intro k
    induction k using Fin.addCases with
    | left k => simp only [Fin.append_left]; exact Finset.mem_union_left _ (huP k)
    | right k => simp only [Fin.append_right]; exact Finset.mem_union_right _ (hvQ k)
  rw [basis_eq_ιMulti hcard hmono hmem, basis_eq_ιMulti rfl hu huP, basis_eq_ιMulti rfl hv hvQ,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext k
  induction k using Fin.addCases with
  | left k => simp
  | right k => simp

theorem basis_singleton (i : Fin (4 * m)) : basis m {i} = gen i := by
  rw [basis_eq_ιMulti (n := 1) (Finset.card_singleton i) (f := fun _ => i)
    (fun a b hab => absurd hab (by simp [Subsingleton.elim a b]))
    (fun _ => Finset.mem_singleton_self i)]
  simp [ExteriorAlgebra.ιMulti_apply, gen]

/-! ### Colour words of single generators -/

theorem ι_black_eq_colourWord (a : Fin m) :
    ExteriorAlgebra.ι ℂ (blackVector a) =
      gaussianColourWord (fun _ : Fin 1 => a) (Fin.elim0 : Fin 0 → Fin m) := by
  simp [gaussianColourWord, ExteriorAlgebra.ιMulti_apply]

theorem ι_white_eq_colourWord (a : Fin m) :
    ExteriorAlgebra.ι ℂ (whiteVector a) =
      gaussianColourWord (Fin.elim0 : Fin 0 → Fin m) (fun _ : Fin 1 => a) := by
  simp [gaussianColourWord, ExteriorAlgebra.ιMulti_apply]

theorem ι_pair_eq_colourWord (a : Fin m) :
    ExteriorAlgebra.ι ℂ (blackVector a) * ExteriorAlgebra.ι ℂ (whiteVector a) =
      gaussianColourWord (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) := by
  simp [gaussianColourWord, ExteriorAlgebra.ιMulti_apply]

theorem gaussianCovarianceFunctional_one' {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    gaussianCovarianceFunctional C 1 = 1 := by
  have h : gaussianColourWord (Fin.elim0 : Fin 0 → Fin n) (Fin.elim0 : Fin 0 → Fin n) = 1 := by
    simp [gaussianColourWord]
  rw [← h, gaussianCovarianceFunctional_colourWord]
  simp [pairNormalization]

theorem map_xiGen_gen (i : Fin (4 * m)) :
    ExteriorAlgebra.map xiGen (gen i) = ExteriorAlgebra.ι ℂ (xiPart i) := by
  rw [gen, ExteriorAlgebra.map_apply_ι, xiGen_single]

/-- The integrated image of an ordered `ξ` monomial lies in the block algebra of its labels. -/
theorem map_xiGen_basis_mem {Q : Finset (Fin (4 * m))} (hQ : ∀ i ∈ Q, 2 * m ≤ i.val)
    (T : Set (Fin m)) (hT : ∀ i ∈ Q, (⟨xiLabel i, xiLabel_lt i⟩ : Fin m) ∈ T) :
    ExteriorAlgebra.map xiGen (basis m Q) ∈ Submodule.span ℂ (gaussianColourWordsOn T) := by
  rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_eq_map]
  apply gaussianColourWordsOn_list_prod T
  have key : ∀ i ∈ Q, ExteriorAlgebra.ι ℂ (xiPart i) ∈
      Submodule.span ℂ (gaussianColourWordsOn T) := by
    intro i hi
    have hmem := hT i hi
    rcases eq_xiIdx_of_xiLabel (hQ i hi) ⟨xiLabel i, xiLabel_lt i⟩ rfl with h | h
    · rw [h, xiPart_xiIdx_false, ι_black_eq_colourWord]
      exact Submodule.subset_span ⟨1, 0, _, _, fun _ => hmem, fun j => j.elim0, rfl⟩
    · rw [h, xiPart_xiIdx_true, ι_white_eq_colourWord]
      exact Submodule.subset_span ⟨0, 1, _, _, fun j => j.elim0, fun _ => hmem, rfl⟩
  intro k _
  simp only [Function.comp_apply, xiGen_single]
  exact key _ (Q.orderEmbOfFin_mem rfl k)

/-! ### The `ξ` blocks -/

/-- The `ξ` indices of `Q` with label `< k`. -/
def xiBelow (Q : Finset (Fin (4 * m))) (k : ℕ) : Finset (Fin (4 * m)) :=
  Q.filter fun i => xiLabel i < k

/-- The `ξ` indices of `Q` with label `k`. -/
def xiAt (Q : Finset (Fin (4 * m))) (k : ℕ) : Finset (Fin (4 * m)) :=
  Q.filter fun i => xiLabel i = k

/-- The value of the Gaussian functional on one pair block. -/
noncomputable def xiBlockValue (Q : Finset (Fin (4 * m))) (g : Fin m → ℂ) (a : Fin m) : ℂ :=
  if xiIdx a false ∈ Q then (if xiIdx a true ∈ Q then g a else 0)
  else (if xiIdx a true ∈ Q then 0 else 1)

theorem xiAt_eq {Q : Finset (Fin (4 * m))} (hQ : ∀ i ∈ Q, 2 * m ≤ i.val) (a : Fin m) :
    xiAt Q a.val = Q.filter fun i => i = xiIdx a false ∨ i = xiIdx a true := by
  ext i
  simp only [xiAt, Finset.mem_filter]
  constructor
  · rintro ⟨hi, hl⟩
    exact ⟨hi, eq_xiIdx_of_xiLabel (hQ i hi) a hl⟩
  · rintro ⟨hi, h | h⟩ <;> subst h <;> exact ⟨hi, xiLabel_xiIdx _ _⟩

theorem gaussianCovarianceFunctional_xiAt (g : Fin m → ℂ) {Q : Finset (Fin (4 * m))}
    (hQ : ∀ i ∈ Q, 2 * m ≤ i.val) (a : Fin m) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map xiGen (basis m (xiAt Q a.val))) = xiBlockValue Q g a ∧
      ((xiIdx a false ∈ Q ↔ xiIdx a true ∈ Q) → Even (xiAt Q a.val).card) := by
  rw [xiAt_eq hQ a]
  have hne : xiIdx a false ≠ xiIdx a true := (xiIdx_false_lt_true a).ne
  by_cases hx : xiIdx a false ∈ Q <;> by_cases hy : xiIdx a true ∈ Q
  · have hset : (Q.filter fun i => i = xiIdx a false ∨ i = xiIdx a true) =
        {xiIdx a false, xiIdx a true} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (h | h) <;> subst h <;> simp [hx, hy]
    rw [hset, basis_pair (xiIdx_false_lt_true a), map_mul, map_xiGen_gen, map_xiGen_gen,
      xiPart_xiIdx_false, xiPart_xiIdx_true, ι_pair_eq_colourWord,
      gaussianCovarianceFunctional_colourWord, Finset.card_pair hne]
    refine ⟨?_, fun _ => even_two⟩
    simp [xiBlockValue, hx, hy, pairNormalization, Matrix.det_unique]
  · have hset : (Q.filter fun i => i = xiIdx a false ∨ i = xiIdx a true) = {xiIdx a false} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, h | h⟩
        · exact h
        · subst h; exact absurd hi hy
      · rintro rfl; exact ⟨hx, Or.inl rfl⟩
    rw [hset, basis_singleton, map_xiGen_gen, xiPart_xiIdx_false, ι_black_eq_colourWord,
      gaussianCovarianceFunctional_unbalanced _ _ _ (by norm_num)]
    exact ⟨by simp [xiBlockValue, hx, hy], fun h => absurd (h.mp hx) hy⟩
  · have hset : (Q.filter fun i => i = xiIdx a false ∨ i = xiIdx a true) = {xiIdx a true} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, h | h⟩
        · subst h; exact absurd hi hx
        · exact h
      · rintro rfl; exact ⟨hy, Or.inr rfl⟩
    rw [hset, basis_singleton, map_xiGen_gen, xiPart_xiIdx_true, ι_white_eq_colourWord,
      gaussianCovarianceFunctional_unbalanced _ _ _ (by norm_num)]
    exact ⟨by simp [xiBlockValue, hx, hy], fun h => absurd (h.mpr hy) hx⟩
  · have hset : (Q.filter fun i => i = xiIdx a false ∨ i = xiIdx a true) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hi (h | h) <;> subst h <;> contradiction
    rw [hset, basis_empty, map_one, gaussianCovarianceFunctional_one']
    exact ⟨by simp [xiBlockValue, hx, hy], fun _ => by simp⟩

/-- The Gaussian functional of an ordered `ξ` monomial factors over the pair labels. -/
theorem gaussianCovarianceFunctional_xiBelow (g : Fin m → ℂ) {Q : Finset (Fin (4 * m))}
    (hQ : ∀ i ∈ Q, 2 * m ≤ i.val) (k : ℕ) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map xiGen (basis m (xiBelow Q k))) =
      ∏ j ∈ Finset.range k, gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map xiGen (basis m (xiAt Q j))) := by
  induction k with
  | zero =>
    have h : xiBelow Q 0 = ∅ := by
      ext i; simp [xiBelow]
    rw [h, basis_empty, map_one, gaussianCovarianceFunctional_one', Finset.prod_range_zero]
  | succ k ih =>
    have hU : xiBelow Q (k + 1) = xiBelow Q k ∪ xiAt Q k := by
      ext i
      simp only [xiBelow, xiAt, Finset.mem_union, Finset.mem_filter]
      by_cases hi : i ∈ Q
      · simp only [hi, true_and]; omega
      · simp [hi]
    have hlt : ∀ i ∈ xiBelow Q k, ∀ j ∈ xiAt Q k, i < j := by
      intro i hi j hj
      simp only [xiBelow, xiAt, Finset.mem_filter] at hi hj
      have h1 := hQ i hi.1
      have h2 := hQ j hj.1
      have h3 := hi.2
      have h4 := hj.2
      unfold xiLabel at h3 h4
      rw [Fin.lt_def]; omega
    rw [hU, basis_union_of_lt hlt, map_mul, gaussianCovarianceFunctional_supported_mul
      (Matrix.diagonal g) {a | a.val < k} {a | a.val = k}, ih, Finset.prod_range_succ]
    · intro a ha b hb
      have hab : a ≠ b := fun h => by
        simp only [Set.mem_ofPred_eq] at ha hb; subst h; omega
      exact ⟨Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab.symm⟩
    · refine map_xiGen_basis_mem (fun i hi => hQ i (Finset.mem_filter.mp hi).1) _ ?_
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    · refine map_xiGen_basis_mem (fun i hi => hQ i (Finset.mem_filter.mp hi).1) _ ?_
      intro i hi
      exact (Finset.mem_filter.mp hi).2

/-- The `ξ` part of an index set. -/
def xiSet (S : Finset (Fin (4 * m))) : Finset (Fin (4 * m)) := S.filter fun i => ¬ InPhiBlock i

theorem xiSet_ge (S : Finset (Fin (4 * m))) : ∀ i ∈ xiSet S, 2 * m ≤ i.val := by
  intro i hi
  have := (Finset.mem_filter.mp hi).2
  simp only [InPhiBlock] at this
  omega

theorem xiIdx_mem_xiSet {S : Finset (Fin (4 * m))} (a : Fin m) (p : Bool) :
    xiIdx a p ∈ xiSet S ↔ xiIdx a p ∈ S := by
  have hv : 2 * m ≤ (xiIdx a p).val := by
    have h : (xiIdx a p).val = 2 * m + 2 * a.val + (if p then 1 else 0) := rfl
    omega
  rw [xiSet, Finset.mem_filter]
  simp only [InPhiBlock]
  exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩

/-- The Gaussian functional of the `ξ` part of a monomial is the Wick value of `partialWick`. -/
theorem gaussianCovarianceFunctional_xiSet (g : Fin m → ℂ) (S : Finset (Fin (4 * m))) :
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.map xiGen (basis m (xiSet S))) =
      (if XiPairClosed S then ∏ a ∈ xiPairs S, g a else 0) ∧
      (XiPairClosed S → Even (xiSet S).card) := by
  have hQ := xiSet_ge S
  have hbelow : xiBelow (xiSet S) m = xiSet S := by
    ext i
    simp only [xiBelow, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun _ => xiLabel_lt i
  have hblock (a : Fin m) := gaussianCovarianceFunctional_xiAt g hQ a
  constructor
  · rw [← hbelow, gaussianCovarianceFunctional_xiBelow g hQ m, Finset.prod_range]
    simp only [fun a : Fin m => (hblock a).1]
    split_ifs with hc
    · rw [xiPairs, Finset.prod_filter]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hc' := hc a
      simp only [xiBlockValue, xiIdx_mem_xiSet]
      by_cases hx : xiIdx a false ∈ S
      · simp [hx, hc'.mp hx]
      · simp [hx, mt hc'.mpr hx]
    · simp only [XiPairClosed, not_forall] at hc
      obtain ⟨a, ha⟩ := hc
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp only [xiBlockValue, xiIdx_mem_xiSet]
      by_cases hx : xiIdx a false ∈ S
      · have hy : xiIdx a true ∉ S := fun hy => ha ⟨fun _ => hy, fun _ => hx⟩
        simp [hx, hy]
      · have hy : xiIdx a true ∈ S := by
          by_contra hy; exact ha ⟨fun h => absurd h hx, fun h => absurd h hy⟩
        simp [hx, hy]
  · intro hc
    rw [Finset.card_eq_sum_card_fiberwise (f := xiLabel) (t := Finset.range m)
      (fun i _ => Finset.mem_range.mpr (xiLabel_lt i))]
    refine Finset.even_sum _ fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have := (hblock ⟨j, hj'⟩).2
      (by simpa only [xiIdx_mem_xiSet] using hc ⟨j, hj'⟩)
    simpa [xiAt] using this

/-! ### The step as an external Gaussian functional -/

theorem splitAlg_basis_phi {P : Finset (Fin (4 * m))} (hP : ∀ i ∈ P, i.val < 2 * m) :
    splitAlg (basis m P) = ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m)
      (GeneratorSpace m)) (ExteriorAlgebra.map phiGen (basis m P)) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, splitAlg]
  refine map_basis_congr fun i hi => ?_
  change (xiGen (Pi.single i 1), phiGen (Pi.single i 1)) =
    ((0 : GeneratorSpace m), phiGen (Pi.single i 1))
  rw [xiGen_single, xiPart_of_lt (hP i hi)]

theorem splitAlg_basis_xi {Q : Finset (Fin (4 * m))} (hQ : ∀ i ∈ Q, 2 * m ≤ i.val) :
    splitAlg (basis m Q) = ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m)
      (GeneratorSpace m)) (ExteriorAlgebra.map xiGen (basis m Q)) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, splitAlg]
  refine map_basis_congr fun i hi => ?_
  change (xiGen (Pi.single i 1), phiGen (Pi.single i 1)) =
    (xiGen (Pi.single i 1), (0 : GeneratorSpace m))
  rw [phiGen_single, phiPart_of_le (hQ i hi)]

theorem phiEmbed_map_phiGen_basis {P : Finset (Fin (4 * m))} (hP : ∀ i ∈ P, i.val < 2 * m) :
    phiEmbed (ExteriorAlgebra.map phiGen (basis m P)) = basis m P := by
  rw [phiEmbed, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have h : ExteriorAlgebra.map (phiEmbedGen.comp phiGen) (basis m P) =
      ExteriorAlgebra.map (LinearMap.id) (basis m P) := by
    refine map_basis_congr fun i hi => ?_
    rw [LinearMap.comp_apply, phiGen_single, phiEmbedGen_phiPart (hP i hi), LinearMap.id_apply]
  rw [h, ExteriorAlgebra.map_id, AlgHom.id_apply]

theorem map_inr_mul_map_inl_ιMulti {p q : ℕ} (a : Fin p → GeneratorSpace m)
    (b : Fin q → GeneratorSpace m) :
    ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
        (ExteriorAlgebra.ιMulti ℂ p a) *
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace m))
        (ExteriorAlgebra.ιMulti ℂ q b) =
    ((-1 : ℤˣ) ^ (q * p)) •
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace m))
          (ExteriorAlgebra.ιMulti ℂ q b) *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
          (ExteriorAlgebra.ιMulti ℂ p a)) := by
  simp only [ExteriorAlgebra.map_apply_ιMulti]
  exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℂ _ _

theorem map_basis_eq_ιMulti {N : Type*} [AddCommGroup N] [Module ℂ N] (f : Gen m →ₗ[ℂ] N)
    (S : Finset (Fin (4 * m))) :
    ExteriorAlgebra.map f (basis m S) = ExteriorAlgebra.ιMulti ℂ S.card
      (fun k => f (Pi.single (S.orderEmbOfFin rfl k) 1)) := by
  rw [basis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
  rfl

/-- On ordered monomials, `partialWick` is the external Gaussian functional of the split. -/
theorem partialWick_basis_eq_external (g : Fin m → ℂ) (S : Finset (Fin (4 * m))) :
    phiEmbed (externalCovarianceFunctional (Matrix.diagonal g) (splitAlg (basis m S))) =
      partialWick g (basis m S) := by
  set P := S.filter InPhiBlock with hPdef
  set Q := xiSet S with hQdef
  have hPφ : ∀ i ∈ P, i.val < 2 * m := fun i hi => (Finset.mem_filter.mp hi).2
  have hQξ : ∀ i ∈ Q, 2 * m ≤ i.val := xiSet_ge S
  have hS : S = P ∪ Q := (Finset.filter_union_filter_not_eq InPhiBlock S).symm
  have hlt : ∀ i ∈ P, ∀ j ∈ Q, i < j := fun i hi j hj => by
    have h1 := hPφ i hi
    have h2 := hQξ j hj
    rw [Fin.lt_def]; omega
  obtain ⟨hval, heven⟩ := gaussianCovarianceFunctional_xiSet g S
  have hswap : ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
        (ExteriorAlgebra.map phiGen (basis m P)) *
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace m))
        (ExteriorAlgebra.map xiGen (basis m Q)) =
      ((-1 : ℤˣ) ^ (Q.card * P.card)) •
        (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace m))
          (ExteriorAlgebra.map xiGen (basis m Q)) *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
          (ExteriorAlgebra.map phiGen (basis m P))) := by
    rw [map_basis_eq_ιMulti phiGen P, map_basis_eq_ιMulti xiGen Q]
    exact map_inr_mul_map_inl_ιMulti _ _
  rw [partialWick, Module.Basis.constr_basis]
  conv_lhs => rw [hS, basis_union_of_lt hlt, map_mul, splitAlg_basis_phi hPφ,
    splitAlg_basis_xi hQξ, hswap, Units.smul_def, map_zsmul, map_zsmul,
    externalCovarianceFunctional_separated, map_smul, phiEmbed_map_phiGen_basis hPφ]
  rw [hval]
  split_ifs with hc
  · rw [((heven hc).mul_right P.card).neg_one_pow, Units.val_one, one_smul]
  · rw [zero_smul, smul_zero]

/-- **The step functional** (PROVEN): `partialWick g = phiEmbed ∘ E_{diag g} ∘ splitAlg`. -/
theorem partialWick_eq_external (g : Fin m → ℂ) :
    partialWick g = (phiEmbed.toLinearMap ∘ₗ externalCovarianceFunctional (Matrix.diagonal g)) ∘ₗ
      splitAlg.toLinearMap :=
  (basis m).ext fun S => (partialWick_basis_eq_external g S).symm

/-! ### Logarithmic coefficients as joint cumulants -/

theorem ordinaryLogCoefficient_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (f : PowerSeries A) (n : ℕ) :
    firstSourceOrdinaryLogCoefficient (PowerSeries.map (φ : A →+* B) f) n =
      φ (firstSourceOrdinaryLogCoefficient f n) := by
  unfold firstSourceOrdinaryLogCoefficient
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, ← map_one (PowerSeries.map (φ : A →+* B)), ← map_sub, ← map_pow,
    PowerSeries.coeff_map]
  rfl

theorem externalMomentSeries_comp {A A' B B' : Type*} [Ring A] [Algebra ℂ A] [Ring A']
    [Algebra ℂ A'] [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    (Ψ : A' →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (φ : B →ₐ[ℂ] B') (X : A') :
    firstSourceExternalMomentSeries ((φ.toLinearMap ∘ₗ E) ∘ₗ Ψ.toLinearMap) X =
      PowerSeries.map (φ : B →+* B') (firstSourceExternalMomentSeries E (Ψ X)) := by
  ext n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow]
  rw [AlgHom.coe_toRingHom, map_smul]

/-- **Connected coefficients as cumulants** (PROVEN), GMT17 (6.52): the `n`-th logarithmic
coefficient of a step is `(1/n!)` times the `n`-fold joint cumulant of the split exponent. -/
theorem stepLogCoefficient_eq_cumulant (g : Fin m → ℂ) (X : Alg m) (n : ℕ) :
    stepLogCoefficient g X n = phiEmbed (((n.factorial : ℂ)⁻¹) •
      gaussianCovarianceJointCumulant (Matrix.diagonal g) (fun _ : Fin n => splitAlg X)) := by
  unfold stepLogCoefficient
  rw [partialWick_eq_external, externalMomentSeries_comp, ordinaryLogCoefficient_map,
    firstSourceGaussianRepeatedCumulant_log_coefficient, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem algebraMapInv_phiEmbed (y : Grassmann.Algebra m) :
    ExteriorAlgebra.algebraMapInv (phiEmbed y) = ExteriorAlgebra.algebraMapInv y := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
  simp [phiEmbed, ExteriorAlgebra.algebraMapInv]

theorem scalarPart_phiEmbed (y : Grassmann.Algebra m) :
    scalarPart (phiEmbed y) = ExteriorAlgebra.algebraMapInv y := by
  rw [scalarPart_apply, algebraMapInv_phiEmbed]

/-- The scalar logarithmic coefficients of the moment series of `scalarPart ∘ partialWick g`. -/
theorem vacuumLogCoefficient_eq_cumulant (g : Fin m → ℂ) (X : Alg m) (n : ℕ) :
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (scalarPart ∘ₗ partialWick g) X) n =
      ((n.factorial : ℂ)⁻¹) * ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant (Matrix.diagonal g) (fun _ : Fin n => splitAlg X)) := by
  have hφ : (scalarPart : Alg m →ₗ[ℂ] ℂ) ∘ₗ partialWick g =
      ((ExteriorAlgebra.algebraMapInv.comp phiEmbed).toLinearMap ∘ₗ
        externalCovarianceFunctional (Matrix.diagonal g)) ∘ₗ splitAlg.toLinearMap := by
    rw [partialWick_eq_external]
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    exact scalarPart_apply _
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hφ, externalMomentSeries_comp, ordinaryLogCoefficient_map, AlgHom.comp_apply,
    algebraMapInv_phiEmbed, firstSourceGaussianRepeatedCumulant_log_coefficient, map_smul,
    smul_eq_mul, inv_mul_cancel_left₀ hn]

/-! ### Summability from a geometric cumulant bound -/

/-- A linear functional of the external algebra is controlled by the coordinates. -/
theorem norm_linearFunctional_le {M : ℕ} (f : Grassmann.Algebra M →ₗ[ℂ] ℂ)
    (y : Grassmann.Algebra M) :
    ‖f y‖ ≤ ∑ T, ‖f (monomialBasis M T)‖ * ‖(monomialBasis M).coord T y‖ := by
  have hy : y = ∑ T, (monomialBasis M).equivFun y T • monomialBasis M T :=
    ((monomialBasis M).sum_equivFun y).symm
  conv_lhs => rw [hy]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun T _ => ?_))
  rw [map_smul, smul_eq_mul, norm_mul, mul_comm, Module.Basis.equivFun_apply,
    Module.Basis.coord_apply]

/-- **Summability of logarithmic coefficients from a cumulant bound** (PROVEN). If every
coordinate of the `n`-fold joint cumulant is bounded by `K n! rⁿ` with `0 ≤ r < 1`, then every
linear functional of the `n`-th logarithmic coefficient is absolutely summable in `n`. -/
theorem summable_functional_logCoefficient_of_cumulant_bound {M : ℕ} (g : Fin M → ℂ) (X : Alg M)
    (f : Grassmann.Algebra M →ₗ[ℂ] ℂ) {K r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ n T, ‖(monomialBasis M).coord T (gaussianCovarianceJointCumulant (Matrix.diagonal g)
      (fun _ : Fin n => splitAlg X))‖ ≤ K * n.factorial * r ^ n) :
    Summable fun n => ‖f (((n.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant
      (Matrix.diagonal g) (fun _ : Fin n => splitAlg X))‖ := by
  set c : ℝ := ∑ T, ‖f (monomialBasis M T)‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one hr0 hr).mul_left (c * K))
  have hn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine (norm_linearFunctional_le f _).trans ?_
  calc ∑ T, ‖f (monomialBasis M T)‖ * ‖(monomialBasis M).coord T (((n.factorial : ℂ)⁻¹) •
          gaussianCovarianceJointCumulant (Matrix.diagonal g) (fun _ : Fin n => splitAlg X))‖
      ≤ ∑ T, ‖f (monomialBasis M T)‖ * (K * r ^ n) := by
        refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
        rw [inv_mul_le_iff₀ hn]
        calc _ ≤ K * n.factorial * r ^ n := h n T
          _ = (n.factorial : ℝ) * (K * r ^ n) := by ring
    _ = c * K * r ^ n := by rw [← Finset.sum_mul]; ring

/-- The scalar (vacuum) coefficients are summable under the cumulant bound. -/
theorem summable_vacuumLogCoefficient_of_cumulant_bound {M : ℕ} (g : Fin M → ℂ) (X : Alg M)
    {K r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ n T, ‖(monomialBasis M).coord T (gaussianCovarianceJointCumulant (Matrix.diagonal g)
      (fun _ : Fin n => splitAlg X))‖ ≤ K * n.factorial * r ^ n) :
    Summable fun n => ‖firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (scalarPart ∘ₗ partialWick g) X) n‖ := by
  have hs := summable_functional_logCoefficient_of_cumulant_bound g X
    (ExteriorAlgebra.algebraMapInv : Grassmann.Algebra M →ₐ[ℂ] ℂ).toLinearMap hr0 hr h
  refine hs.congr fun n => ?_
  rw [vacuumLogCoefficient_eq_cumulant, AlgHom.toLinearMap_apply, map_smul, smul_eq_mul]

/-- Every coordinate of the logarithmic coefficients is summable under the cumulant bound. -/
theorem summable_coord_stepLogCoefficient_of_cumulant_bound {M : ℕ} (g : Fin M → ℂ) (X : Alg M)
    {K r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ n T, ‖(monomialBasis M).coord T (gaussianCovarianceJointCumulant (Matrix.diagonal g)
      (fun _ : Fin n => splitAlg X))‖ ≤ K * n.factorial * r ^ n)
    (U : Finset (Fin (4 * M))) :
    Summable fun n => ‖(basis M).coord U (stepLogCoefficient g X n)‖ := by
  have hs := summable_functional_logCoefficient_of_cumulant_bound g X
    ((basis M).coord U ∘ₗ phiEmbed.toLinearMap) hr0 hr h
  refine hs.congr fun n => ?_
  rw [stepLogCoefficient_eq_cumulant, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

end TwoBlock

namespace GMT20Parameters

open TwoBlock RG Grassmann

variable (P : GMT20Parameters) (c0 : ℝ)

/-- **Vacuum coefficients of the pure-local step as cumulants** (PROVEN): at step `J` and
volume `L`, the `n`-th scalar logarithmic coefficient is `(1/n!)` times the augmentation of the
`n`-fold joint cumulant of the split exponent, with the diagonal covariance of the step. -/
theorem pureLocalVacuumLogCoefficient_eq_cumulant (t : ℝ) (j : ℕ) (L : ℝ) (n : ℕ) :
    P.pureLocalVacuumLogCoefficient c0 t j L n =
      ((n.factorial : ℂ)⁻¹) * ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant (Matrix.diagonal (P.pureLocalStepCovariance c0 t j L))
          (fun _ : Fin n => splitAlg (P.pureLocalStepExponent c0 t j L))) :=
  vacuumLogCoefficient_eq_cumulant _ _ n

/-- The coordinate cumulant bound of step `J` at volume `L` (the cluster bound, GMT17 (6.52),
GMT20 Lemma B-type tree bound): every coordinate of the `n`-fold joint cumulant of the split
exponent is at most `K n! rⁿ` with `0 ≤ r < 1`. -/
def PureLocalCumulantBound (t : ℝ) (j : ℕ) (L : ℝ) : Prop :=
  ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (T : Finset (Fin (2 * irDim c0 L))),
    ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
      (Matrix.diagonal (P.pureLocalStepCovariance c0 t j L))
      (fun _ : Fin n => splitAlg (P.pureLocalStepExponent c0 t j L)))‖ ≤
      K * n.factorial * r ^ n

/-- The cumulant bound gives the scalar summability of sub-step (3)(a). -/
theorem summable_pureLocalVacuumLogCoefficient_of_cumulantBound {t : ℝ} {j : ℕ} {L : ℝ}
    (h : P.PureLocalCumulantBound c0 t j L) :
    Summable fun n => ‖P.pureLocalVacuumLogCoefficient c0 t j L n‖ := by
  obtain ⟨K, r, hr0, hr, hb⟩ := h
  exact summable_vacuumLogCoefficient_of_cumulant_bound _ _ hr0 hr hb

/-- The cumulant bound gives the coordinatewise summability of sub-step (3)(b). -/
theorem summable_coord_pureLocalStepLogCoefficient_of_cumulantBound {t : ℝ} {j : ℕ} {L : ℝ}
    (h : P.PureLocalCumulantBound c0 t j L) (U : Finset (Fin (4 * irDim c0 L))) :
    Summable fun n => ‖(basis _).coord U (stepLogCoefficient
      (P.pureLocalStepCovariance c0 t j L) (P.pureLocalStepExponent c0 t j L) n)‖ := by
  obtain ⟨K, r, hr0, hr, hb⟩ := h
  exact summable_coord_stepLogCoefficient_of_cumulant_bound _ _ hr0 hr hb U

/-- **Construction-lemma vacuum clause from the cumulant bound** (conditional helper): if on
one interval `|t| < ε` the cumulant bound holds at every step for all large `L`, then the vacuum
factor of every step is eventually nonzero. -/
theorem pureLocal_vacuum_of_cumulantBound {t : ℝ}
    (h : ∀ J, ∀ᶠ L in Filter.atTop, P.PureLocalCumulantBound c0 t J L) (J : ℕ) :
    ∀ᶠ L in Filter.atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 :=
  P.pureLocal_vacuum_of_summable c0
    (fun J => (h J).mono fun _ hL => P.summable_pureLocalVacuumLogCoefficient_of_cumulantBound c0 hL) J

/-- The local values of the initial (zero) potential. -/
theorem limitLocalValues_pureLocalPotential_zero (t : ℝ) :
    limitLocalValues c0 (P.pureLocalPotential c0 t 0) = ⟨0, 0, 0⟩ := by
  have hfin (L : ℝ) : finiteLocalValues c0 L (P.pureLocalPotential c0 t 0 L) = ⟨0, 0, 0⟩ :=
    finiteLocalValues_zero' c0 L
  simp only [limitLocalValues, hfin]
  congr 1
  · funext w; exact tendsto_const_nhds.limUnder_eq
  · funext w
    exact Prod.ext tendsto_const_nhds.limUnder_eq tendsto_const_nhds.limUnder_eq
  · exact tendsto_const_nhds.limUnder_eq

/-- **The first step** (PROVEN): at `J = 0` the exponent is `t F(φ + ξ)`. -/
theorem pureLocalStepExponent_zero (t : ℝ) (L : ℝ) :
    P.pureLocalStepExponent c0 t 0 L = (t : ℂ) • substitute (localQuartic c0 L) := by
  have hq : localQuadratic c0 L 0 0 = 0 := by
    unfold localQuadratic; simp
  simp only [pureLocalStepExponent, P.limitLocalValues_pureLocalPotential_zero c0 t]
  have h0 : P.pureLocalPotential c0 t 0 L = 0 := rfl
  rw [h0]
  change substitute ((t : ℂ) • localQuartic c0 L + rescaleEven _
    (0 - localQuadratic c0 L 0 0 - (0 : ℂ) • localQuartic c0 L)) = _
  rw [hq, zero_smul, sub_zero, sub_zero, map_zero, add_zero, map_smul]

/-- At `J = 0` the covariance is the unabsorbed first shell (`z_0 = 0`). -/
theorem pureLocalStepCovariance_zero (t : ℝ) (L : ℝ) :
    P.pureLocalStepCovariance c0 t 0 L = P.shellCovariance c0 L 0 0 := by
  rw [pureLocalStepCovariance, (P.pureLocalConstruction_clauses_zero c0 t).2]

end GMT20Parameters

end TiltedIsing.Impl.Reference
