-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Wick
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic

/-!
# Exponential addition for Grassmann interactions

The interaction in §5.2 [`sec:grassmann-input`], is an even Grassmann element with
zero scalar part. Such elements form the domain of `grassmannExp`; they are nilpotent because
they are finite sums of positive-degree even basis monomials. This module converts the existing
`F`-form Berezin rewriting into the source's exponential form.
-/

@[expose] public section

namespace TiltedIsing.Impl.Grassmann

/-- Restrict the complex scalar action to the rationals for Mathlib's nilpotent exponential. -/
noncomputable instance grassmannRatModule {n : ℕ} : Module ℚ (Algebra n) :=
  Module.compHom (Algebra n) (algebraMap ℚ ℂ)

/-- The restricted rational action is the scalar tower used by the finite exponential series. -/
noncomputable instance grassmannRatScalarTower {n : ℕ} :
    IsScalarTower ℚ ℂ (Algebra n) :=
  IsScalarTower.of_compHom ℚ ℂ (Algebra n)

/-- The rational algebra map into the complex scalars is the usual cast. -/
theorem grassmann_rat_algebraMap_eq_cast (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := rfl

/-- Rational scalar multiplication on the exterior algebra agrees with complex scalar
multiplication through the usual embedding. -/
theorem grassmann_rat_smul {n : ℕ} (q : ℚ) (x : Algebra n) :
    (q : ℂ) • x = q • x := by
  calc
    (q : ℂ) • x = algebraMap ℚ ℂ q • x := by rw [grassmann_rat_algebraMap_eq_cast]
    _ = q • x :=
      IsScalarTower.algebraMap_smul (R := ℚ) (A := ℂ) (M := Algebra n) q x

/-- The scalar coefficient of a Grassmann element in the ordered exterior-algebra basis.
This is the constant term of the interaction polynomial in §5.2 [`sec:grassmann-input`]. -/
noncomputable def grassmannScalarPart (n : ℕ) : Algebra n →ₗ[ℂ] ℂ :=
  (monomialBasis n).coord ∅

/-- Evenness in the exterior algebra: all odd-cardinality basis coefficients vanish.
The basis is the ordered monomial basis from `Berezin.lean`; this is the parity convention for
the even interaction `V(ψ)` in §5.2 [`sec:grassmann-input`]. -/
def GrassmannEven {n : ℕ} (V : Algebra n) : Prop :=
  ∀ s : Finset (Fin (2 * n)), ¬ Even s.card → (monomialBasis n).repr V s = 0

/-- The finite set of nonempty even-degree monomials in the ordered basis. -/
def grassmannEvenPositiveSupports (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  Finset.univ.filter fun s => 0 < s.card ∧ Even s.card

/-- A basis coefficient vanishes when its exterior degree differs from the homogeneous degree. -/
theorem monomialBasis_repr_eq_zero_of_mem_exteriorPower {n k : ℕ} (x : Algebra n)
    (hx : x ∈ ⋀[ℂ]^k (GeneratorSpace n)) (s : Finset (Fin (2 * n)))
    (hks : k ≠ s.card) : (monomialBasis n).repr x s = 0 := by
  simp only [monomialBasis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
  apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
  · simpa using hks
  · exact hx

/-- The quadratic form has even parity. -/
theorem bilinearForm_even {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    GrassmannEven (bilinearForm n K) := by
  intro s hs
  apply monomialBasis_repr_eq_zero_of_mem_exteriorPower (bilinearForm n K)
    (bilinearForm_mem_exteriorPower K) s
  intro hcard
  exact hs (hcard ▸ (show Even 2 from ⟨1, by omega⟩))

/-- The quadratic form has zero scalar part. -/
theorem grassmannScalarPart_bilinearForm_eq_zero {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) : grassmannScalarPart n (bilinearForm n K) = 0 := by
  change (monomialBasis n).repr (bilinearForm n K) ∅ = 0
  exact monomialBasis_repr_eq_zero_of_mem_exteriorPower (bilinearForm n K)
    (bilinearForm_mem_exteriorPower K) ∅ (by simp)

/-- Evenness is preserved by addition. -/
theorem GrassmannEven.add {n : ℕ} {x y : Algebra n}
    (hx : GrassmannEven x) (hy : GrassmannEven y) : GrassmannEven (x + y) := by
  intro s hs
  rw [map_add, Finsupp.add_apply, hx s hs, hy s hs]
  simp

/-- Vanishing scalar part is preserved by addition. -/
theorem grassmannScalarPart_add_eq_zero {n : ℕ} {x y : Algebra n}
    (hx : grassmannScalarPart n x = 0) (hy : grassmannScalarPart n y = 0) :
    grassmannScalarPart n (x + y) = 0 := by
  rw [map_add, hx, hy]
  simp

/-- Even basis monomials commute in the fully anticommuting exterior convention. -/
theorem monomialBasis_commute_of_even_card {n : ℕ}
    (s t : Finset (Fin (2 * n))) (hs : Even s.card) :
    Commute (monomialBasis n s) (monomialBasis n t) := by
  change (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s *
      (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra t =
    (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra t *
      (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s
  let s' : Set.powersetCard (Fin (2 * n)) s.card := Set.powersetCard.ofCard (s := s) rfl
  let t' : Set.powersetCard (Fin (2 * n)) t.card := Set.powersetCard.ofCard (s := t) rfl
  have hs' : (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s =
      (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s' := rfl
  have ht' : (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra t =
      (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra t' := rfl
  simp only [hs', ht', ExteriorAlgebra.basis_apply_powersetCard]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
  have hsign : Even (t.card * s.card) := hs.mul_left t.card
  rw [hsign.neg_one_pow]
  simp

/-- A positive-degree basis monomial has square zero. -/
theorem monomialBasis_sq_zero_of_card_pos {n : ℕ} (s : Finset (Fin (2 * n)))
    (hs : 0 < s.card) : (monomialBasis n s) ^ 2 = 0 := by
  change ((Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s) ^ 2 = 0
  rw [pow_two]
  let s' : Set.powersetCard (Fin (2 * n)) s.card := Set.powersetCard.ofCard (s := s) rfl
  have hnot : ¬ Disjoint s s := by
    intro hdisj
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hs
    exact (Finset.disjoint_left.mp hdisj) hi hi
  have hmul := ExteriorAlgebra.basis_mul_of_not_disjoint
    (b := Pi.basisFun ℂ (Fin (2 * n))) (s := s') (t := s') (by simpa [s'] using hnot)
  have hbasis : (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s =
      (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s' := rfl
  rw [hbasis]
  exact hmul

/-- The scalar-free even ideal has an explicit nilpotence bound. Its basis expansion contains
only nonempty even monomials; each squares to zero and the monomials commute pairwise. -/
theorem grassmannEven_zeroScalar_pow {n : ℕ} (V : Algebra n)
    (hEven : GrassmannEven V) (hScalar : grassmannScalarPart n V = 0) :
    V ^ ((grassmannEvenPositiveSupports n).card + 1) = 0 := by
  classical
  let S := grassmannEvenPositiveSupports n
  let c : Finset (Fin (2 * n)) → ℂ := fun s => (monomialBasis n).repr V s
  have hscalar : c ∅ = 0 := by
    simpa [c, grassmannScalarPart, Module.Basis.coord_apply] using hScalar
  have hrepr : (∑ s : Finset (Fin (2 * n)), c s • monomialBasis n s) = V := by
    exact (monomialBasis n).sum_repr V
  have hfilter : (∑ s ∈ S, c s • monomialBasis n s) =
      ∑ s : Finset (Fin (2 * n)), c s • monomialBasis n s := by
    apply Finset.sum_subset S.subset_univ
    intro s hs hnot
    by_cases hcard : s.card = 0
    · have hEmpty : s = ∅ := Finset.card_eq_zero.mp hcard
      subst s
      simp [hscalar]
    · have hpos : 0 < s.card := by omega
      have hneven : ¬ Even s.card := by
        intro he
        apply hnot
        change s ∈ Finset.univ.filter (fun s => 0 < s.card ∧ Even s.card)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hpos, he⟩⟩
      have hc : c s = 0 := by
        dsimp [c]
        exact hEven s hneven
      simp [hc]
  have hexp : V = ∑ s ∈ S, c s • monomialBasis n s := by
    rw [hfilter, hrepr]
  have hp : V ^ (S.card + 1) = 0 := by
    rw [hexp]
    apply sum_sq_zero_pow S (fun s => c s • monomialBasis n s)
    · intro s hs t ht
      have hsEven : Even s.card := (Finset.mem_filter.mp hs).2.2
      have hcomm := monomialBasis_commute_of_even_card s t hsEven
      exact calc
        (c s • monomialBasis n s) * (c t • monomialBasis n t) =
            (c s * c t) • (monomialBasis n s * monomialBasis n t) := by
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_comm (c t) (c s)]
        _ = (c t * c s) • (monomialBasis n t * monomialBasis n s) := by
              rw [mul_comm (c s) (c t), hcomm.eq]
        _ = (c t • monomialBasis n t) * (c s • monomialBasis n s) := by
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_comm (c t) (c s)]
    · intro s hs
      have hspos : 0 < s.card := (Finset.mem_filter.mp hs).2.1
      have hsq := monomialBasis_sq_zero_of_card_pos s hspos
      have hterm : (c s • monomialBasis n s) ^ 2 = 0 := by
        rw [pow_two]
        calc
          (c s • monomialBasis n s) * (c s • monomialBasis n s) =
              (c s * c s) • (monomialBasis n s * monomialBasis n s) := by
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = 0 := by
                have hbase : monomialBasis n s * monomialBasis n s = 0 := by
                  simpa only [pow_two] using hsq
                rw [hbase]
                simp
      exact hterm
  simpa [S] using hp

/-- Every even Grassmann element with zero scalar part is nilpotent. -/
theorem grassmannEven_zeroScalar_isNilpotent {n : ℕ} (V : Algebra n)
    (hEven : GrassmannEven V) (hScalar : grassmannScalarPart n V = 0) : IsNilpotent V := by
  exact ⟨_, grassmannEven_zeroScalar_pow V hEven hScalar⟩

/-- The finite Grassmann exponential on the even, scalar-free interaction domain. The cutoff
uses the finite ordered-monomial basis size, and `grassmannEven_zeroScalar_isNilpotent` proves
that this is an exact exponential series on the entire declared domain. -/
noncomputable def grassmannExp {n : ℕ} (V : Algebra n)
    (_hEven : GrassmannEven V) (_hScalar : grassmannScalarPart n V = 0) : Algebra n :=
  finiteExp ((Finset.univ : Finset (Finset (Fin (2 * n)))).card + 1) V

/-- The finite Grassmann exponential agrees with the nilpotent exponential. -/
theorem grassmannExp_eq_nilpotent_exp {n : ℕ} (V : Algebra n)
    (hEven : GrassmannEven V) (hScalar : grassmannScalarPart n V = 0) :
    grassmannExp V hEven hScalar = IsNilpotent.exp V := by
  let S := grassmannEvenPositiveSupports n
  have hpow : V ^ (S.card + 1) = 0 :=
    grassmannEven_zeroScalar_pow V hEven hScalar
  have hS : S.card ≤ (Finset.univ : Finset (Finset (Fin (2 * n)))).card :=
    Finset.card_le_card S.subset_univ
  have hbig : V ^ ((Finset.univ : Finset (Finset (Fin (2 * n)))).card + 1) = 0 :=
    pow_eq_zero_of_le (by omega) hpow
  rw [grassmannExp, IsNilpotent.exp_eq_sum hbig]
  unfold finiteExp
  apply Finset.sum_congr rfl
  intro k hk
  calc
    ((Nat.factorial k : ℂ)⁻¹) • V ^ k =
        (((Nat.factorial k : ℚ)⁻¹ : ℂ) • V ^ k) := by
          congr 1
    _ = ((Nat.factorial k : ℚ)⁻¹) • V ^ k := by
      rw [← Rat.cast_inv]
      exact grassmann_rat_smul _ _

/-- Exponential addition for commuting even, scalar-free Grassmann elements. -/
theorem grassmannExp_add_of_commute {n : ℕ} (x y : Algebra n)
    (hxEven : GrassmannEven x) (hxScalar : grassmannScalarPart n x = 0)
    (hyEven : GrassmannEven y) (hyScalar : grassmannScalarPart n y = 0)
    (hxy : Commute x y) :
    grassmannExp (x + y) (GrassmannEven.add hxEven hyEven)
        (grassmannScalarPart_add_eq_zero hxScalar hyScalar) =
      grassmannExp x hxEven hxScalar * grassmannExp y hyEven hyScalar := by
  rw [grassmannExp_eq_nilpotent_exp, grassmannExp_eq_nilpotent_exp,
    grassmannExp_eq_nilpotent_exp]
  exact IsNilpotent.exp_add_of_commute hxy
    (grassmannEven_zeroScalar_isNilpotent x hxEven hxScalar)
    (grassmannEven_zeroScalar_isNilpotent y hyEven hyScalar)

/-- The quadratic form commutes with an even interaction; in fact `bilinearForm_commute`
establishes this for every insertion in the exterior algebra. -/
theorem bilinearForm_commute_with_even {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (V : Algebra n) (_hEven : GrassmannEven V) :
    Commute (bilinearForm n K) V :=
  bilinearForm_commute K V

/-- Exponential form of the LL24 v3 Proposition 8.11 rewriting, corresponding to
§5.2 [`sec:grassmann-input`]. The interaction is even and has zero scalar part; the
kernel assumption is exactly invertibility, inherited from the `F`-form rewriting. -/
theorem berezin_exp_add_rewriting {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Matrix.det K ≠ 0) (V : Algebra n)
    (hEven : GrassmannEven V) (hScalar : grassmannScalarPart n V = 0) :
    berezin n (grassmannExp (bilinearForm n K + V)
      (GrassmannEven.add (bilinearForm_even K) hEven)
      (grassmannScalarPart_add_eq_zero (grassmannScalarPart_bilinearForm_eq_zero K) hScalar)) =
      Matrix.det K * gaussianExpectation K hK (grassmannExp V hEven hScalar) := by
  rw [grassmannExp_add_of_commute (bilinearForm n K) V
    (bilinearForm_even K) (grassmannScalarPart_bilinearForm_eq_zero K)
    hEven hScalar (bilinearForm_commute_with_even K V hEven)]
  have hfree : grassmannExp (bilinearForm n K) (bilinearForm_even K)
      (grassmannScalarPart_bilinearForm_eq_zero K) = bilinearExp n K := by
    rw [grassmannExp_eq_nilpotent_exp]
    rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
    unfold bilinearExp finiteExp
    apply Finset.sum_congr rfl
    intro k hk
    symm
    calc
      ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
          (((Nat.factorial k : ℚ)⁻¹ : ℂ) • bilinearForm n K ^ k) := by
            congr 1
      _ = ((Nat.factorial k : ℚ)⁻¹) • bilinearForm n K ^ k := by
        rw [← Rat.cast_inv]
        exact grassmann_rat_smul _ _
  rw [hfree]
  exact berezin_rewriting_exp_left K hK (grassmannExp V hEven hScalar)

end TiltedIsing.Impl.Grassmann
