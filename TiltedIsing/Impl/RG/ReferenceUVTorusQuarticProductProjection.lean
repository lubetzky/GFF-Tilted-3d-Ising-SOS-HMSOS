-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedProductLabels
public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedScalarVanishing
import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Tactic

/-! # Contributing exterior degrees of the quartic product -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The projection onto one monomial degree in the external algebra. -/
@[expose] noncomputable def referenceUV_exteriorComponent {d : ℕ} (f : ℕ) (A : Algebra d) : Algebra d :=
  ∑ i : {i : Finset (Fin (2*d)) // i.card = f}, (monomialBasis d).coord i.val A • (monomialBasis d) i.val

private theorem exteriorComponent_eq_sum_ite {d : ℕ} (f : ℕ) (A : Algebra d) :
    referenceUV_exteriorComponent f A =
      ∑ i : Finset (Fin (2*d)), if i.card = f then (monomialBasis d).coord i A • (monomialBasis d) i else 0 := by
  classical
  let g (i : Finset (Fin (2*d))) := (monomialBasis d).coord i A • (monomialBasis d) i
  change (∑ i : {i : Finset (Fin (2*d)) // i.card = f}, g i.val) =
    ∑ i, if i.card = f then g i else 0
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]

private theorem coordinate_zero_of_card_lt_two {d : ℕ} (A : Algebra d)
    (hA : GrassmannEven A) (ha : (monomialBasis d).coord ∅ A = 0)
    (s : Finset (Fin (2*d))) (hs : s.card < 2) :
    (monomialBasis d).coord s A = 0 := by
  by_cases hu : s.card = 0
  · rwa [Finset.card_eq_zero.mp hu]
  · have he : ¬ Even s.card := by
      rintro ⟨k,hk⟩
      omega
    exact hA s he

/-- At degree four, the product of two even polynomials with no
scalar components uses exactly the degree-two component of each. -/
theorem referenceUV_quarticCoord_mul_eq_quadraticComponents
    {d : ℕ} (A B : Algebra d) (hA : GrassmannEven A) (hB : GrassmannEven B)
    (a : (monomialBasis d).coord ∅ A = 0) (b : (monomialBasis d).coord ∅ B = 0)
    (u : Finset (Fin (2*d))) (hu : u.card = 4) :
    (monomialBasis d).coord u (A*B) =
      (monomialBasis d).coord u (referenceUV_exteriorComponent 2 A * referenceUV_exteriorComponent 2 B) := by
  classical
  conv_lhs => rw [← (monomialBasis d).sum_repr A, ← (monomialBasis d).sum_repr B]
  rw [exteriorComponent_eq_sum_ite, exteriorComponent_eq_sum_ite]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  let C := monomialBasis d
  change C.coord u ((C.coord s A • C s) * (C.coord t B • C t)) =
    C.coord u ((if s.card = 2 then C.coord s A • C s else 0) *
      (if t.card = 2 then C.coord t B • C t else 0))
  by_cases hboth : s.card = 2 ∧ t.card = 2
  · simp only [hboth.1, hboth.2, ite_true]
  have hr : C.coord u ((if s.card = 2 then C.coord s A • C s else 0) *
      (if t.card = 2 then C.coord t B • C t else 0)) = 0 := by
    rcases not_and_or.mp hboth with hs | ht
    · simp only [ite_eq_right hs, zero_mul, map_zero]
    · simp only [ite_eq_right ht, mul_zero, map_zero]
  rw [hr]
  by_cases hs' : s.card < 2
  · rw [show C.coord s A = 0 from coordinate_zero_of_card_lt_two A hA a s hs', zero_smul, zero_mul, map_zero]
  by_cases ht' : t.card < 2
  · rw [show C.coord t B = 0 from coordinate_zero_of_card_lt_two B hB b t ht', zero_smul, mul_zero, map_zero]
  have hm : C s * C t ∈ ⋀[ℂ]^(s.card+t.card) (GeneratorSpace d) :=
    SetLike.GradedMul.mul_mem (monomialBasis_mem_exteriorPower s) (monomialBasis_mem_exteriorPower t)
  have hz : C.coord u (C s * C t) = 0 :=
    monomialBasis_repr_eq_zero_of_mem_exteriorPower _ hm u (by omega)
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hz, smul_zero, smul_zero]

/-- The marked cumulant retains even parity after the Gaussian integration. -/
theorem referenceUV_torusOneMarkedCumulant_even
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (z : ReferenceUVSquareTorus L) :
    GrassmannEven (referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω z) := by
  let D := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let A : Fin ((r+q)+1) → Algebra D :=
    Fin.lastCases (motive := fun _ => Algebra D) (referenceUV_densityOnTorus L hL M ω z)
      (referenceUV_torusIntegratedBareWord L hL M v χ φ)
  have he (i : Fin ((r+q)+1)) : GrassmannEven (A i) := by
    refine Fin.lastCases (n := r+q) (motive := fun i => GrassmannEven (A i)) ?_ ?_ i
    · simp only [A, Fin.lastCases_last]
      exact referenceUV_densityOnTorus_even L hL M ω z
    · intro j
      simp only [A, Fin.lastCases_castSucc]
      exact referenceUV_torusIntegratedBareWord_even L hL M v hv hev χ φ hφ j
  have HH := referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant L hL h (h+(n : ℤ)) M P A he
  rw [referenceUV_torusOneMarkedCumulant_eq_lastCases L hL M h n v hv hev χ φ
    (fun i => (hφ i).measurable) P ω z]
  have hext : (fun i => referenceUV_externalSubstitution P (A i)) =
    Fin.lastCases (referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z))
      (fun i : Fin (r+q) => referenceUV_externalSubstitution P
        (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) := by
    funext i
    refine Fin.lastCases (n := r+q) (motive := fun i =>
      referenceUV_externalSubstitution P (A i) =
        Fin.lastCases (referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z))
          (fun i : Fin (r+q) => referenceUV_externalSubstitution P
            (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) i) ?_ ?_ i
    · simp only [A, Fin.lastCases_last]
    · intro j; simp only [A, Fin.lastCases_castSucc]
  rw [← hext, ← HH]
  exact Subtype.property _

/-- With just the one distinguished source, the marked cumulant's
scalar part vanishes pointwise on the cell. -/
theorem referenceUV_torusOneMarkedCumulant_scalar_zero
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    (monomialBasis d).coord ∅ (referenceUV_torusOneMarkedCumulant (r := r)
      L hL M h n v (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) P ω z) = 0 :=
  referenceUV_torusMarkedOneSource_scalar_eq_zero r L hL M h n hM v hv hev P ω z

end TiltedIsing.Impl.RG
