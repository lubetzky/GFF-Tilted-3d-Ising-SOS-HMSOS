-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import Mathlib.Tactic

/-!
# Naturality of Gaussian cumulants in the external generators, and continuity in the covariance

Two finite-dimensional facts used to pass to the infinite-volume limit of the first pure-local step
(clause (i) of the construction lemma; GMT20 App. B, A. Giuliani, V. Mastropietro,
F. L. Toninelli, arXiv:1904.07526).

* The Gaussian functional acts on the integrated generators only, so a linear map of the external
 generators commutes with it and with every joint cumulant.
* For a fixed insertion, every coordinate of the joint cumulant is a polynomial in the entries of
 the covariance (Wick determinants), hence continuous in the covariance.

## Statement

* `externalCovarianceFunctional_map_external`, `gaussianCovarianceJointCumulant_map_external`
 (PROVEN): `κ_C(map (id × M) ∘ X) = map M (κ_C X)` for every linear `M` of external generators.
* `CoordContinuous f`: every monomial coordinate of `f: α → Grassmann.Algebra d` is continuous;
 closed under sums, scalar multiples by continuous functions, products and ordered products.
* `coordContinuous_jointCumulant` (PROVEN): `C ↦ κ_C(X)` is `CoordContinuous` for fixed `X`.
* `coordContinuous_ιMulti` (PROVEN): `a ↦ ιMulti (v a)` is `CoordContinuous` for continuous `v`.
* `coord_map_eq_sum` (PROVEN): `coord_T (map M y) = Σ_S coord_S y · coord_T (map M (b S))`.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-! ### External naturality -/

/-- The Gaussian functional commutes with external linear maps (PROVEN). -/
theorem externalCovarianceFunctional_map_external {n d d' : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (M : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d') (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap M) X) =
      ExteriorAlgebra.map M (externalCovarianceFunctional C X) := by
  let g := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap M
  have hL : g.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d') := by
    apply LinearMap.ext
    intro x
    ext <;> simp [g]
  have hR : g.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d')).comp M := by
    apply LinearMap.ext
    intro x
    ext <;> simp [g]
  change ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map g).toLinearMap) X =
    ((ExteriorAlgebra.map M).toLinearMap.comp (externalCovarianceFunctional C)) X
  apply DFunLike.congr_fun
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro Y ⟨r, s, t, b, w, e, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hL, hR]
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, externalCovarianceFunctional_separated,
    externalCovarianceFunctional_separated, map_smul, ExteriorAlgebra.map_apply_ιMulti]

/-- **Joint cumulants commute with external linear maps** (PROVEN). -/
theorem gaussianCovarianceJointCumulant_map_external {n d d' : ℕ} {V : Type*} [Fintype V]
    [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ) (M : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d')
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.map
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap M) (X i)) =
      ExteriorAlgebra.map M (gaussianCovarianceJointCumulant C X) := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (fun i => ExteriorAlgebra.map
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap M) (X i))).prod =
        ExteriorAlgebra.map M (externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod) := by
    rw [show (fun i => ExteriorAlgebra.map
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap M) (X i)) =
        ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap M) ∘
          X from rfl, ← List.map_map, ← map_list_prod]
    exact externalCovarianceFunctional_map_external C M _
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment, hm, map_sum, map_smul, apply_ite (ExteriorAlgebra.map M),
    map_zero, map_list_prod, List.map_ofFn, Function.comp_def]

/-! ### Coordinatewise continuity -/

/-- Every monomial coordinate of `f` is continuous. -/
def CoordContinuous {α : Type*} [TopologicalSpace α] {d : ℕ} (f : α → Grassmann.Algebra d) :
    Prop :=
  ∀ U, Continuous fun a => (monomialBasis d).coord U (f a)

section CoordContinuous

variable {α : Type*} [TopologicalSpace α] {d : ℕ}

theorem coordContinuous_const (x : Grassmann.Algebra d) :
    CoordContinuous (fun _ : α => x) := fun _ => continuous_const

theorem CoordContinuous.add {f g : α → Grassmann.Algebra d} (hf : CoordContinuous f)
    (hg : CoordContinuous g) : CoordContinuous (fun a => f a + g a) := fun U => by
  simp only [map_add]
  exact (hf U).add (hg U)

theorem CoordContinuous.smul {c : α → ℂ} {f : α → Grassmann.Algebra d} (hc : Continuous c)
    (hf : CoordContinuous f) : CoordContinuous (fun a => c a • f a) := fun U => by
  simp only [map_smul, smul_eq_mul]
  exact hc.mul (hf U)

theorem CoordContinuous.const_smul (c : ℂ) {f : α → Grassmann.Algebra d}
    (hf : CoordContinuous f) : CoordContinuous (fun a => c • f a) :=
  CoordContinuous.smul continuous_const hf

theorem coordContinuous_sum {ι : Type*} (s : Finset ι) {f : ι → α → Grassmann.Algebra d}
    (hf : ∀ i ∈ s, CoordContinuous (f i)) : CoordContinuous (fun a => ∑ i ∈ s, f i a) := by
  intro U
  simp only [map_sum]
  exact continuous_finsetSum _ fun i hi => hf i hi U

/-- The coordinates of a product, by bilinearity. -/
theorem coord_mul_eq (x y : Grassmann.Algebra d) (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (x * y) = ∑ V, ∑ W, (monomialBasis d).coord V x *
      (monomialBasis d).coord W y *
        (monomialBasis d).coord U (monomialBasis d V * monomialBasis d W) := by
  conv_lhs => rw [← (monomialBasis d).sum_repr x, ← (monomialBasis d).sum_repr y]
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  simp only [Module.Basis.coord_apply]

theorem CoordContinuous.mul {f g : α → Grassmann.Algebra d} (hf : CoordContinuous f)
    (hg : CoordContinuous g) : CoordContinuous (fun a => f a * g a) := fun U => by
  rw [show (fun a => (monomialBasis d).coord U (f a * g a)) = fun a => ∑ V, ∑ W,
      (monomialBasis d).coord V (f a) * (monomialBasis d).coord W (g a) *
        (monomialBasis d).coord U (monomialBasis d V * monomialBasis d W) from
    funext fun a => coord_mul_eq _ _ _]
  exact continuous_finsetSum _ fun V _ => continuous_finsetSum _ fun W _ =>
    ((hf V).mul (hg W)).mul continuous_const

theorem coordContinuous_list_prod_ofFn {k : ℕ} {g : Fin k → α → Grassmann.Algebra d}
    (hg : ∀ j, CoordContinuous (g j)) :
    CoordContinuous (fun a => (List.ofFn fun j => g j a).prod) := by
  induction k with
  | zero => simpa using coordContinuous_const (α := α) (1 : Grassmann.Algebra d)
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hg 0).mul (ih (g := fun j => g j.succ) fun j => hg j.succ)

/-- The generator inclusion has continuous coordinates. -/
theorem coordContinuous_ι {u : α → GeneratorSpace d} (hu : Continuous u) :
    CoordContinuous (fun a => ExteriorAlgebra.ι ℂ (u a)) := fun U =>
  (((monomialBasis d).coord U ∘ₗ ExteriorAlgebra.ι ℂ).continuous_of_finiteDimensional).comp hu

/-- Wedge products of continuous vectors have continuous coordinates. -/
theorem coordContinuous_ιMulti {k : ℕ} {v : α → Fin k → GeneratorSpace d}
    (hv : ∀ i, Continuous fun a => v a i) :
    CoordContinuous (fun a => ExteriorAlgebra.ιMulti ℂ k (v a)) := by
  induction k with
  | zero =>
    simpa [ExteriorAlgebra.ιMulti_zero_apply] using
      coordContinuous_const (α := α) (1 : Grassmann.Algebra d)
  | succ k ih =>
    simp only [ExteriorAlgebra.ιMulti_succ_apply]
    exact (coordContinuous_ι (hv 0)).mul (ih (v := fun a i => v a i.succ) fun i => hv i.succ)

end CoordContinuous

/-! ### Continuity in the covariance -/

/-- A fixed integrated insertion has a polynomial Gaussian moment (Wick determinants). -/
theorem continuous_gaussianCovarianceFunctional {n : ℕ} (F : Grassmann.Algebra n) :
    Continuous (fun C : Matrix (Fin n) (Fin n) ℂ => gaussianCovarianceFunctional C F) := by
  have hF : F ∈ Submodule.span ℂ (gaussianColourWords n) := by
    rw [gaussianColourWords_span]
    trivial
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨⟨r, s, b, w⟩, rfl⟩ := hF
    by_cases h : r = s
    · subst s
      simp only [gaussianCovarianceFunctional_colourWord]
      fun_prop
    · simp only [gaussianCovarianceFunctional_unbalanced _ _ _ h]
      exact continuous_const
  | zero => simpa only [map_zero] using
      (continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => (0 : ℂ)))
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul c x _ hx =>
    simp only [map_smul, smul_eq_mul]
    exact continuous_const.mul hx

/-- The external-valued Gaussian functional has continuous coordinates in the covariance. -/
theorem coordContinuous_externalCovarianceFunctional {n d : ℕ}
    (X : GaussianExternalAlgebra n d) :
    CoordContinuous (fun C : Matrix (Fin n) (Fin n) ℂ => externalCovarianceFunctional C X) := by
  have hX : X ∈ Submodule.span ℂ (gaussianExternalWordsOn (n := n) (d := d) Set.univ) := by
    rw [gaussianExternalWordsOn_univ_span]
    trivial
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨r, s, t, b, w, e, _, _, rfl⟩ := hX
    simp only [externalCovarianceFunctional_word]
    exact CoordContinuous.smul (continuous_gaussianCovarianceFunctional _)
      (coordContinuous_const _)
  | zero =>
    simp only [map_zero]
    exact coordContinuous_const _
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul c x _ hx =>
    simp only [map_smul]
    exact hx.const_smul c

/-- **Joint cumulants have continuous coordinates in the covariance** (PROVEN). -/
theorem coordContinuous_jointCumulant {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (X : V → GaussianExternalAlgebra n d) :
    CoordContinuous (fun C : Matrix (Fin n) (Fin n) ℂ => gaussianCovarianceJointCumulant C X) := by
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment]
  refine coordContinuous_sum _ fun r _ => CoordContinuous.const_smul _ ?_
  refine coordContinuous_sum _ fun f _ => ?_
  split_ifs
  · exact coordContinuous_list_prod_ofFn fun j => coordContinuous_externalCovarianceFunctional _
  · exact coordContinuous_const _

/-- Coordinates of an external image, expanded in the monomial basis. -/
theorem coord_map_eq_sum {d d' : ℕ} (M : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d')
    (y : Grassmann.Algebra d) (T : Finset (Fin (2 * d'))) :
    (monomialBasis d').coord T (ExteriorAlgebra.map M y) =
      ∑ S, (monomialBasis d).coord S y *
        (monomialBasis d').coord T (ExteriorAlgebra.map M (monomialBasis d S)) := by
  conv_lhs => rw [← (monomialBasis d).sum_repr y]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  simp only [Module.Basis.coord_apply]

end TiltedIsing.Impl.Reference
