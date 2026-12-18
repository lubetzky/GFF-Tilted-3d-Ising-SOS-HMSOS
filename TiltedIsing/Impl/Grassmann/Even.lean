-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-! # The even subalgebra of the finite exterior algebra -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Grassmann

/-- The ordered monomial has homogeneous degree equal to its support size. -/
theorem monomialBasis_mem_exteriorPower {n : ℕ} (s : Finset (Fin (2 * n))) :
    monomialBasis n s ∈ ⋀[ℂ]^s.card (GeneratorSpace n) := by
  let s' : Set.powersetCard (Fin (2 * n)) s.card := Set.powersetCard.ofCard (s := s) rfl
  change (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra s' ∈ _
  rw [ExteriorAlgebra.basis_eq_coe_basis]
  exact Subtype.property _

/-- Every element of even homogeneous degree has even parity. -/
theorem grassmannEven_of_mem_exteriorPower {n k : ℕ} {x : Algebra n}
    (hk : Even k) (hx : x ∈ ⋀[ℂ]^k (GeneratorSpace n)) : GrassmannEven x := by
  intro s hs
  exact monomialBasis_repr_eq_zero_of_mem_exteriorPower x hx s
    (fun h => hs (h ▸ hk))

/-- A linear combination of even elements is even. -/
theorem GrassmannEven.smul {n : ℕ} {x : Algebra n} (hx : GrassmannEven x)
    (c : ℂ) : GrassmannEven (c • x) := by
  intro s hs
  simp [hx s hs]

/-- A finite sum of even elements is even. -/
theorem grassmannEven_sum {n : ℕ} {ι : Type*} (S : Finset ι) (x : ι → Algebra n)
    (h : ∀ i ∈ S, GrassmannEven (x i)) : GrassmannEven (∑ i ∈ S, x i) := by
  intro s hs
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi s hs

private theorem sum_even_monomials {n : ℕ} (x : Algebra n) (hx : GrassmannEven x) :
    ∑ s ∈ (Finset.univ.filter fun s : Finset (Fin (2 * n)) => Even s.card),
      (monomialBasis n).repr x s • monomialBasis n s = x := by
  classical
  conv_rhs => rw [← (monomialBasis n).sum_repr x]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s _ hs
  rw [hx s (fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_smul]

/-- An even element commutes with every element of the exterior algebra. -/
theorem GrassmannEven.commute {n : ℕ} {x : Algebra n} (hx : GrassmannEven x)
    (y : Algebra n) : Commute x y := by
  classical
  rw [← sum_even_monomials x hx]
  conv in y => rw [← (monomialBasis n).sum_repr y]
  exact Commute.sum_left _ _ _ fun s hs =>
    Commute.sum_right _ _ _ fun t _ =>
      ((monomialBasis_commute_of_even_card s t (Finset.mem_filter.mp hs).2).smul_left
        ((monomialBasis n).repr x s)).smul_right ((monomialBasis n).repr y t)

/-- The product of two even elements is even by the exterior grading. -/
theorem GrassmannEven.mul {n : ℕ} {x y : Algebra n} (hx : GrassmannEven x)
    (hy : GrassmannEven y) : GrassmannEven (x * y) := by
  classical
  rw [← sum_even_monomials x hx, ← sum_even_monomials y hy, Finset.sum_mul]
  refine grassmannEven_sum _ _ fun s hs => ?_
  rw [Finset.mul_sum]
  refine grassmannEven_sum _ _ fun t ht => ?_
  simp only [smul_mul_assoc, mul_smul_comm]
  apply GrassmannEven.smul
  apply GrassmannEven.smul
  exact grassmannEven_of_mem_exteriorPower
    ((Finset.mem_filter.mp hs).2.add (Finset.mem_filter.mp ht).2)
    (SetLike.GradedMul.mul_mem (monomialBasis_mem_exteriorPower s)
      (monomialBasis_mem_exteriorPower t))

/-- Scalar elements, including the unit, have even parity. -/
theorem grassmannEven_algebraMap (n : ℕ) (c : ℂ) :
    GrassmannEven (algebraMap ℂ (Algebra n) c) := by
  apply grassmannEven_of_mem_exteriorPower (k := 0) (by simp)
  exact SetLike.algebraMap_mem_graded (fun k : ℕ => ⋀[ℂ]^k (GeneratorSpace n)) c

/-- The parity involution negates every exterior generator. -/
@[expose] def parityMap (M : Type*) [AddCommGroup M] [Module ℂ M] :
    ExteriorAlgebra ℂ M →ₐ[ℂ] ExteriorAlgebra ℂ M :=
  ExteriorAlgebra.map (-LinearMap.id)

/-- The involution multiplies a homogeneous word by its parity sign. -/
theorem parityMap_ιMulti {M : Type*} [AddCommGroup M] [Module ℂ M]
    {k : ℕ} (v : Fin k → M) :
    parityMap M (ExteriorAlgebra.ιMulti ℂ k v) =
      (-1 : ℂ) ^ k • ExteriorAlgebra.ιMulti ℂ k v := by
  rw [parityMap, ExteriorAlgebra.map_apply_ιMulti]
  simpa [Function.comp_def] using (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap.map_smul_univ
    (fun _ => (-1 : ℂ)) v

/-- The parity sign is constant on the whole homogeneous component. -/
theorem parityMap_of_mem_exteriorPower {M : Type*} [AddCommGroup M] [Module ℂ M]
    {k : ℕ} {x : ExteriorAlgebra ℂ M} (hx : x ∈ ⋀[ℂ]^k M) :
    parityMap M x = (-1 : ℂ) ^ k • x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, rfl⟩ := hv
    exact parityMap_ιMulti v
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, smul_add]
  | smul c x _ hx => simp [hx, smul_comm c ((-1 : ℂ) ^ k) x]

/-- The parity involution fixes exactly the even subalgebra. -/
theorem grassmannEven_iff_parityMap {n : ℕ} (x : Algebra n) :
    GrassmannEven x ↔ parityMap (GeneratorSpace n) x = x := by
  constructor
  · intro hx
    rw [← sum_even_monomials x hx, map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [map_smul, parityMap_of_mem_exteriorPower (monomialBasis_mem_exteriorPower s),
      (Finset.mem_filter.mp hs).2.neg_one_pow, one_smul]
  · intro hx s hs
    have hcoeff : (monomialBasis n).repr (parityMap (GeneratorSpace n) x) s =
        (-1 : ℂ) ^ s.card * (monomialBasis n).repr x s := by
      have hsum : parityMap (GeneratorSpace n) x =
          ∑ t, (monomialBasis n).repr x t • ((-1 : ℂ) ^ t.card • monomialBasis n t) := by
        conv_lhs => rw [← (monomialBasis n).sum_repr x]
        simp only [map_sum, map_smul,
          parityMap_of_mem_exteriorPower (monomialBasis_mem_exteriorPower _)]
      rw [hsum]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      classical
      rw [Finset.sum_eq_single s]
      · simp [mul_comm]
      · intro t _ hts
        simp [hts]
      · simp
    rw [hx, (Nat.not_even_iff_odd.mp hs).neg_one_pow, neg_one_mul] at hcoeff
    linear_combination (1 / 2 : ℂ) * hcoeff

/-- The complex subalgebra supported on even exterior degrees. -/
@[expose] def Algebra.even (n : ℕ) : Subalgebra ℂ (Algebra n) where
  carrier := {x | GrassmannEven x}
  mul_mem' := GrassmannEven.mul
  add_mem' := GrassmannEven.add
  algebraMap_mem' := grassmannEven_algebraMap n

/-- Multiplication in the even subalgebra is commutative. -/
instance (n : ℕ) : CommRing (Algebra.even n) where
  __ := (Algebra.even n).toRing
  mul_comm a b := Subtype.ext (GrassmannEven.commute a.property (b : Algebra n)).eq

end TiltedIsing.Impl.Grassmann
