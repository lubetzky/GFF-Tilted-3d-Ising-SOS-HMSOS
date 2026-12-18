-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeLinkedCluster
public import TiltedIsing.Impl.RG.ReferenceDensityTorusCoefficient
public import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Taylor coefficients of the two-density connected function

§5.7.3 [`sec:height-gaussianity`]. The order-`r` two-source polarized coefficient of the
finite torus reference model is the `r`-th Taylor coefficient, in the
coupling, of the connected two-density function
`W(AB)/W(1) - W(A)W(B)/W(1)²`, `W(Y) = E[exp(g V) Y]` (as formal power
series at fixed `L, N`). The `1/r!` of the exponential matches the
factorial polarization of the `r` labelled interaction copies.
-/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG

/-- Moments of two even sources and a repeated even interaction, as products
in the commutative even subalgebra. -/
noncomputable def twoSourceEvenMoment {d : ℕ} (E : Grassmann.Algebra d →ₗ[ℂ] ℂ)
    (xs : Fin 2 → Grassmann.Algebra.even d) (V : Grassmann.Algebra.even d)
    (A : Finset (Fin 2)) (n : ℕ) : ℂ :=
  E (((∏ i ∈ A, xs i) * V ^ n : Grassmann.Algebra.even d) : Grassmann.Algebra d)

/-- A sorted product of commuting even insertions is the commutative product. -/
theorem sortedProduct_even {d : ℕ} {U : Type*} [LinearOrder U] (S : Finset U)
    (X : U → Grassmann.Algebra.even d) :
    (((S.sort (· ≤ ·)).map (fun v => (X v : Grassmann.Algebra d))).prod) =
      ((∏ v ∈ S, X v : Grassmann.Algebra.even d) : Grassmann.Algebra d) := by
  have h := map_list_prod (Grassmann.Algebra.even d).val ((S.sort (· ≤ ·)).map X)
  rw [List.map_map] at h
  change _ = (Grassmann.Algebra.even d).val _
  rw [show (∏ v ∈ S, X v) = ((S.sort (· ≤ ·)).map X).prod by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq (s := S) (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe], h]
  rfl

/-- The labelled log coefficient over the ordered labels with sorted insertion
products equals the one over plain labels with moments depending only on the
sources present and the number of interaction labels. -/
theorem twoSourceLogMoment_eq {d r : ℕ} (E : Grassmann.Algebra d →ₗ[ℂ] ℂ)
    (xs : Fin 2 → Grassmann.Algebra.even d) (V : Grassmann.Algebra.even d) :
    (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin 2 ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map
        (Sum.elim (fun i => (xs i : Grassmann.Algebra d))
          (fun _ : Fin r => (V : Grassmann.Algebra d)))).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ₗ Fin r))) =
      (firstSourceExternalLogMomentPolynomial
        (fun S : Finset (Fin 2 ⊕ Fin r) =>
          twoSourceEvenMoment E xs V S.toLeft S.toRight.card)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r))) := by
  let Xe : Fin 2 ⊕ₗ Fin r → Grassmann.Algebra.even d := Sum.elim xs (fun _ => V)
  have hX : (Sum.elim (fun i => (xs i : Grassmann.Algebra d))
      (fun _ : Fin r => (V : Grassmann.Algebra d)) : Fin 2 ⊕ₗ Fin r → _) =
      fun v => (Xe v : Grassmann.Algebra d) := by
    funext v
    change Fin 2 ⊕ Fin r at v
    cases v <;> rfl
  have hM (S : Finset (Fin 2 ⊕ₗ Fin r)) :
      E ((S.sort (· ≤ ·)).map (fun v => (Xe v : Grassmann.Algebra d))).prod =
        twoSourceEvenMoment E xs V (Finset.toLeft (S : Finset (Fin 2 ⊕ Fin r)))
          (Finset.toRight (S : Finset (Fin 2 ⊕ Fin r))).card := by
    rw [sortedProduct_even]
    unfold twoSourceEvenMoment
    congr 2
    have hp : (∏ v ∈ S, Xe v) =
        ∏ v ∈ (S : Finset (Fin 2 ⊕ Fin r)), (Sum.elim xs (fun _ => V) : Fin 2 ⊕ Fin r → _) v := rfl
    rw [hp]
    set T : Finset (Fin 2 ⊕ Fin r) := S
    calc (∏ v ∈ T, (Sum.elim xs (fun _ => V) : Fin 2 ⊕ Fin r → _) v)
        = ∏ v ∈ T.toLeft.disjSum T.toRight, (Sum.elim xs (fun _ => V) : Fin 2 ⊕ Fin r → _) v := by
          rw [Finset.toLeft_disjSum_toRight]
      _ = _ := Finset.prod_disjSum _ _ _
      _ = _ := by simp
  rw [hX]
  exact congrArg (fun M : Finset (Fin 2 ⊕ Fin r) → ℂ =>
    (firstSourceExternalLogMomentPolynomial (V := Fin 2 ⊕ Fin r) M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r)))) (funext hM)

/-- The two reference density sources and the unit interaction as even elements. -/
noncomputable def referenceTwoSourceEvenInsertions (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : Fin 2 → ReferenceDensityTorusSource) :
    Fin 2 → Grassmann.Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  fun i => ⟨referenceDensityTorusSourceInsertion L hL N (J i),
    (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N (J i)).1⟩

/-- The unit-coupling interaction as an even element. -/
noncomputable def referenceUnitInteractionEven (L : ℝ) (hL : 0 < L) (N : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) :
    Grassmann.Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  ⟨referenceDensityTorusInteraction L hL N 1 vHat,
    (referenceDensityTorusInteraction_even_zeroScalar L hL N 1 vHat).1⟩

/-- The order-`r` two-source polarized coefficient is the `r`-th Taylor
coefficient of the connected two-density series of the reference model. -/
theorem referenceDensityTorusPolarizedCoefficient_two_eq_taylor (L : ℝ) (hL : 0 < L) (N : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (J : Fin 2 → ReferenceDensityTorusSource) (r : ℕ) :
    let E := gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
      (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let w := LinkedCluster.momentSeries (twoSourceEvenMoment E
      (referenceTwoSourceEvenInsertions L hL N J) (referenceUnitInteractionEven L hL N vHat))
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      PowerSeries.coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) := by
  intro E w
  have h0 : twoSourceEvenMoment E (referenceTwoSourceEvenInsertions L hL N J)
      (referenceUnitInteractionEven L hL N vHat) ∅ 0 = 1 := by
    simp only [twoSourceEvenMoment, Finset.prod_empty, pow_zero, mul_one]
    change E 1 = 1
    simp only [E, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  have hL := twoSourceLogMoment_eq (r := r) E (referenceTwoSourceEvenInsertions L hL N J)
    (referenceUnitInteractionEven L hL N vHat)
  rw [LinkedCluster.logMomentPolynomial_coeff_eq_connectedSeries _ h0] at hL
  unfold referenceDensityTorusPolarizedCoefficient
  dsimp only
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  refine (congrArg (fun z => (r.factorial : ℂ)⁻¹ * z) hL).trans ?_
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

end TiltedIsing.Impl.RG
