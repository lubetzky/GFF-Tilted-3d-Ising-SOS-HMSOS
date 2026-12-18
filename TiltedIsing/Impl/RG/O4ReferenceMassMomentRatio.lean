-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import all TiltedIsing.Impl.RG.O4ReferenceMassConnectedReadout
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # The degree-two projection of the S5 mass logarithm

In the centered two-leg coefficient the normalized logarithm reduces to the
marked Wick moment divided by the ordinary vacuum. This identity holds at
finite period and cutoff and retains the signed ordered source readout.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

private theorem negChargeWeight {m : ℕ} (i : Fin (4*m)) :
    chargeWeight (fun _ => (-1 : ℂ)) i = -1 := by
  rcases gen_cases i with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩
  · rw [chargeWeight_phi]
    split <;> norm_num
  · rw [chargeWeight_xi]
    split <;> norm_num

private def O4Even {m : ℕ} (X : Alg m) : Prop :=
  torus (chargeWeight (fun _ => (-1 : ℂ))) X = X

private theorem o4Even_coeff {m : ℕ} {X : Alg m} (h : O4Even X)
    (S : Finset (Fin (4*m))) (hS : ¬ Even S.card) :
    (basis m).repr X S = 0 := by
  have hrepr := repr_torus (chargeWeight (fun _ => (-1 : ℂ))) X S
  change torus (chargeWeight (fun _ => (-1 : ℂ))) X = X at h
  rw [h] at hrepr
  simp only [negChargeWeight, Finset.prod_const, (Nat.not_even_iff_odd.mp hS).neg_one_pow,
    neg_one_mul] at hrepr
  linear_combination (1/2 : ℂ) * hrepr

private theorem O4Even.smul {m : ℕ} {X : Alg m} (h : O4Even X) (t : ℂ) : O4Even (t • X) := by
  unfold O4Even at *
  rw [map_smul, h]

private theorem O4Even.sub {m : ℕ} {X Y : Alg m} (hX : O4Even X) (hY : O4Even Y) :
    O4Even (X - Y) := by
  unfold O4Even at *
  rw [map_sub, hX, hY]

private theorem O4Even.mul {m : ℕ} {X Y : Alg m} (hX : O4Even X) (hY : O4Even Y) :
    O4Even (X * Y) := by
  unfold O4Even at *
  rw [map_mul, hX, hY]

private theorem O4Even.pow {m : ℕ} {X : Alg m} (h : O4Even X) (n : ℕ) :
    O4Even (X ^ n) := by
  unfold O4Even at *
  rw [map_pow, h]

private theorem o4Even_one (m : ℕ) : O4Even (1 : Alg m) := map_one _

private theorem o4Sum_even_monomials {m : ℕ} (X : Alg m) (hX : O4Even X) :
    ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin (4*m)) => Even S.card),
      (basis m).repr X S • basis m S = X := by
  classical
  conv_rhs => rw [← (basis m).sum_repr X]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S _ hS
  rw [o4Even_coeff hX S (fun he => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)),
    zero_smul]

private theorem o4Basis_homogeneous {m : ℕ} (S : Finset (Fin (4*m))) :
    basis m S ∈ ⋀[ℂ]^S.card (Gen m) := by
  let T : Set.powersetCard (Fin (4*m)) S.card := Set.powersetCard.ofCard rfl
  change (Pi.basisFun ℂ (Fin (4*m))).ExteriorAlgebra T ∈ _
  rw [ExteriorAlgebra.basis_eq_coe_basis]
  exact Subtype.property _

private theorem o4Repr_eq_zero_of_mem_exteriorPower {m k : ℕ} (X : Alg m)
    (hX : X ∈ ⋀[ℂ]^k (Gen m)) (S : Finset (Fin (4*m))) (hS : k ≠ S.card) :
    (basis m).repr X S = 0 := by
  simp only [basis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
  apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
  · simpa using hS
  · exact hX

private theorem o4SourceWeight_zero_even
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (a : O4SourceLabel) (L : ℝ) :
    O4Even (o4GaussianSourceWeight D g N a 0 L).fst ∧
    O4Even (o4GaussianSourceWeight D g N a 0 L).snd := by
  let b := o4UVRadius D N
  let u : Fin (irDim b L) → ℂ := fun _ => -1
  let T := torus (chargeWeight u)
  have hmode (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      T (phiMode b L p n w) = -phiMode b L p n w := by
    unfold phiMode
    split
    · simp only [T, u, phi, torus_gen, negChargeWeight, neg_one_smul]
    · rw [map_zero, neg_zero]
  have hbare : T (o4GaussianVertex D g N L) = o4GaussianVertex D g N L := by
    simp only [o4GaussianVertex, b, map_smul, map_sum, map_mul, hmode, mul_neg, neg_mul, neg_neg]
  have hmark : T (o4UnitBilinear b L a) = o4UnitBilinear b L a := by
    simp only [o4UnitBilinear, map_smul, map_sum, map_mul, hmode, neg_mul_neg]
  let X : O4OneSource (irDim b L) :=
    TrivSqZeroExt.inl (o4GaussianVertex D g N L) + TrivSqZeroExt.inr (o4UnitBilinear b L a)
  have hX : chargePair u 1 X = X := by
    apply TrivSqZeroExt.ext
    · change T (o4GaussianVertex D g N L + 0) = o4GaussianVertex D g N L + 0
      rw [add_zero, hbare]
    · change 1 • T (0 + o4UnitBilinear b L a) = 0 + o4UnitBilinear b L a
      simp only [one_smul, zero_add, hmark]
  have hW : chargePair u 1 (o4GaussianSourceWeight D g N a 0 L) =
      o4GaussianSourceWeight D g N a 0 L := by
    unfold o4GaussianSourceWeight
    change chargePair u 1 (o4IntegrateOneSource _ X) = o4IntegrateOneSource _ X
    rw [charge_integrate u (fun _ => by norm_num [u]), hX]
  refine ⟨congrArg TrivSqZeroExt.fst hW, ?_⟩
  have h := congrArg TrivSqZeroExt.snd hW
  change 1 • T (o4GaussianSourceWeight D g N a 0 L).snd =
    (o4GaussianSourceWeight D g N a 0 L).snd at h
  rw [one_smul] at h
  exact h

private theorem coord_mul_eq_zero_of_even_of_scalarPart_eq_zero {m : ℕ} (X Y : Alg m)
    (hX : O4Even X) (hY : O4Even Y)
    (sX : scalarPart X = 0) (sY : scalarPart Y = 0)
    (S : Finset (Fin (4*m))) (hS : S.card = 2) :
    (basis m).coord S (X * Y) = 0 := by
  classical
  rw [← o4Sum_even_monomials X hX, ← o4Sum_even_monomials Y hY, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun U hU => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun V hV => ?_
  by_cases h₁ : U = ∅
  · subst U
    rw [show (basis m).repr X ∅ = 0 from sX, zero_smul, zero_mul, map_zero]
  by_cases h₂ : V = ∅
  · subst V
    rw [show (basis m).repr Y ∅ = 0 from sY, zero_smul, mul_zero, map_zero]
  have hp (T : Finset (Fin (4*m))) (ht : T ≠ ∅) (he : Even T.card) : 2 ≤ T.card := by
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    obtain ⟨i, hi⟩ := he
    omega
  have hU' := hp U h₁ (Finset.mem_filter.mp hU).2
  have hV' := hp V h₂ (Finset.mem_filter.mp hV).2
  simp only [smul_mul_assoc, mul_smul_comm, map_smul]
  rw [Module.Basis.coord_apply, o4Repr_eq_zero_of_mem_exteriorPower _
    (SetLike.GradedMul.mul_mem (o4Basis_homogeneous U)
      (o4Basis_homogeneous V)) _ (by omega), smul_zero, smul_zero]

private theorem o4ModeFunctional_mul_eq_zero (b L : ℝ) (a : O4SourceLabel)
    (X Y : Alg (irDim b L))
    (hX : O4Even X) (hY : O4Even Y)
    (sX : scalarPart X = 0) (sY : scalarPart Y = 0) (p : ℤ × ℤ) :
    o4BilinearModeFunctional b L p a (X * Y) = 0 := by
  classical
  unfold o4BilinearModeFunctional
  split
  · rename_i hp
    let i := phiIdx (irEquiv b L (⟨p, hp⟩, a.1)) true
    let k := phiIdx (irEquiv b L (⟨p, hp⟩, a.2)) false
    have hik : i ≠ k := fun h => by
      have hh := (phiIdx_inj.mp h).2
      contradiction
    change (_ : ℂ) * (basis _).coord {i, k} (X * Y) = 0
    rw [coord_mul_eq_zero_of_even_of_scalarPart_eq_zero X Y hX hY sX sY _
      (Finset.card_pair hik), mul_zero]
  · rfl

private theorem o4CenteredFunctional_mul_eq_zero (b L : ℝ) (a : O4SourceLabel)
    (X Y : Alg (irDim b L))
    (hX : O4Even X) (hY : O4Even Y)
    (sX : scalarPart X = 0) (sY : scalarPart Y = 0) :
    o4CenteredBilinearFunctional b L a (X * Y) = 0 := by
  simp only [o4CenteredBilinearFunctional, LinearMap.add_apply, LinearMap.smul_apply,
    o4ModeFunctional_mul_eq_zero b L a X Y hX hY sX sY, add_zero, smul_zero]

/-- At the matching scale the actual centered mass jet is the signed
two-leg projection of the single-insertion moment divided by the ordinary
vacuum. Every product of two scalar-free even terms has zero two-leg
projection, so all higher terms of the normalized logarithm drop out. -/
theorem o4GaussianFiniteSourceJet_zero_mass_eq_moment_div
    (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) (L : ℝ)
    (a : O4SourceLabel) (ha : a.1 ≠ a.2)
    (hv : scalarPart (o4GaussianWeight D g N 0 L) ≠ 0) :
    o4GaussianFiniteSourceJet D g N 0 a a L =
      o4CenteredBilinearFunctional (o4UVRadius D N) L a
        (o4GaussianSourceWeight D g N a 0 L).snd /
        scalarPart (o4GaussianWeight D g N 0 L) := by
  classical
  let b := o4UVRadius D N
  let X := o4GaussianSourceWeight D g N a 0 L
  let s := scalarPart X.fst
  let u := s⁻¹ • X.fst - 1
  let v := s⁻¹ • X.snd
  let R := o4CenteredBilinearFunctional b L a
  have hfst : X.fst = o4GaussianWeight D g N 0 L := o4GaussianSourceWeight_fst D g N a 0 L
  have hs : s ≠ 0 := by simpa only [s, hfst] using hv
  have hX := o4SourceWeight_zero_even D g N a L
  have heu : O4Even u := by
    exact (hX.1.smul s⁻¹).sub (o4Even_one _)
  have hev : O4Even v := hX.2.smul s⁻¹
  have hsu : scalarPart u = 0 := by
    change scalarPart (s⁻¹ • X.fst - 1) = 0
    rw [map_sub, map_smul, scalarPart_one, smul_eq_mul, show scalarPart X.fst = s from rfl,
      inv_mul_cancel₀ hs, sub_self]
  have hsv : scalarPart v = 0 := by
    simp only [v, map_smul, X, o4GaussianSourceWeight_mass_scalarPart_eq_zero D g N 0 L a ha, smul_zero]
  rw [o4GaussianFiniteSourceJet_zero_mass_eq_logSum D g N L a ha]
  change (∑ k ∈ Finset.range (4 * irDim b L + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
    R ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum) = _
  rw [Finset.sum_eq_single 0]
  · simp only [List.range_one, List.map_cons, List.map_nil, Nat.sub_zero, pow_zero, one_mul,
      mul_one, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.cast_one, div_one]
    change R (s⁻¹ • X.snd) = _
    rw [map_smul, smul_eq_mul, div_eq_mul_inv, ← hfst, mul_comm]
  · intro k _ hk
    suffices h : R ((List.range (k+1)).map fun i => u ^ (k-i) * v * u ^ i).sum = 0 by
      rw [h, mul_zero]
    rw [map_list_sum, List.map_map]
    refine List.sum_eq_zero ?_
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simp only [Function.comp_apply]
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero, pow_zero, mul_one]
      exact o4CenteredFunctional_mul_eq_zero b L a _ _ (heu.pow k) hev
        (by rw [scalarPart_pow, hsu, zero_pow hk]) hsv
    · exact o4CenteredFunctional_mul_eq_zero b L a _ _ ((heu.pow _).mul hev)
        (heu.pow i) (by rw [scalarPart_mul, hsv, mul_zero])
        (by rw [scalarPart_pow, hsu, zero_pow hi0])
  · simp

end TiltedIsing.Impl.RG
