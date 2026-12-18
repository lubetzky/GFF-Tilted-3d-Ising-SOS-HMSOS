-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
public import TiltedIsing.Impl.Grassmann.Even
public import TiltedIsing.Impl.Grassmann.Wick
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# GMT20 §4: the finite exterior algebra and the Wick functional

GMT20 = A. Giuliani, V. Mastropietro, F. L. Toninelli, *Non-integrable dimers: universal
fluctuations of tilted height profiles*, 2020, arXiv:1904.07526, §4, Eqs. (4.2), (4.3), (4.7),
(4.8), (4.10) and footnote 6. 

Project closure: besides Mathlib, only the neutral finite Grassmann primitives
`TiltedIsing.Impl.Grassmann.{Berezin, Wick, ExpAdd, Even}` (all Mathlib-only) are imported.

## The generators

* Source: GMT20 (4.3) and the sentence after (4.5): the variables `ψ̂^±_{k,ω}`, `k ∈ 𝒦`,
 `ω = ±`, of which only those with `χ_N(k) ≠ 0` are nonzero.
* Lean: the generators are indexed by `ModeIndex P L N = (active mode) × ℤˣ`, enumerated by
 `modeEquiv`; `psiHat P L N false n ω = ψ̂^-_{n,ω}` and `psiHat P L N true n ω = ψ̂^+_{n,ω}` are
 the black and white generators of the finite exterior algebra `Algebra (dim P L N)`, and are
 `0` for inactive `n`. This is the source's own reading ("we effectively have only a finite
 number of non-zero Grassmann variables").

## The Wick functional, GMT20 (4.3) and footnote 6

* Source: footnote 6 and (4.2): the Grassmann Gaussian integration with propagator `g` is the
 linear map with `∫ P_g(dψ) ψ^-_{x₁}ψ^+_{y₁}⋯ψ^-_{xₙ}ψ^+_{yₙ} = det[g(x_i,y_j)]`; for nonsingular
 `g` it equals `det(g) ∫ Dψ e^{-ψ^+ g^{-1} ψ^-}`. The propagator is (4.3).
* Lean: `wick P L N: Algebra (dim P L N) →ₗ[ℂ] ℂ` is the normalized Berezin integral against
 `exp(Σ K ψ^-ψ^+)` with the diagonal kernel `K = diag(1/modeCovariance)`, divided by `det K`.
 `wick_eq_gaussianExpectation` identifies it with the project's `gaussianExpectation`, whose
 determinant (Wick) rule is `gaussianExpectation_wick`.
* Checks proved here: `wick_one` (normalization), `wick_psiHat_pair` (exactly (4.3), for all
 `n, n' ∈ ℤ²` and chiralities), and `wick_field_pair` (exactly (4.8)).
* Hypotheses: `0 < L` only.

## Position fields and bilinears, GMT20 (4.7), (4.10)

* Lean: `field P L N plus ω x = L^{-2} Σ_n e^{± i k(n)·x} ψ̂^±_{n,ω}`, with the sum over the
 active modes (the remaining terms vanish); `rho1 = ψ^+_{x,ω} ψ^-_{x,ω}` and
 `rho2 = ψ^+_{x,ω} ψ^-_{x,-ω}` in this order.
-/

@[expose] public section

open TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

namespace GMT20Parameters

variable (P : GMT20Parameters) (L : ℝ) (N : ℤ)

/-- Index set of the pairs of Grassmann generators: an active mode and a chirality. -/
abbrev ModeIndex : Type := {n : ℤ × ℤ // n ∈ P.activeModes L N} × ℤˣ

/-- The number of generator pairs. -/
noncomputable def dim : ℕ := Fintype.card (P.ModeIndex L N)

/-- A fixed enumeration of the generator pairs. -/
noncomputable def modeEquiv : P.ModeIndex L N ≃ Fin (P.dim L N) := Fintype.equivFin _

/-- The Grassmann generators `ψ̂^-_{n,ω}` (`plus = false`, black) and `ψ̂^+_{n,ω}`
(`plus = true`, white) of (4.3); zero for inactive modes. -/
noncomputable def psiHat (plus : Bool) (n : ℤ × ℤ) (w : ℤˣ) : Algebra (P.dim L N) := by
  classical
  exact if h : n ∈ P.activeModes L N then
      (if plus then psiW (P.modeEquiv L N (⟨n, h⟩, w)) else psiB (P.modeEquiv L N (⟨n, h⟩, w)))
    else 0

/-- The diagonal Gaussian kernel: the inverse of the covariance (4.3). -/
noncomputable def wickKernel : Matrix (Fin (P.dim L N)) (Fin (P.dim L N)) ℂ :=
  Matrix.diagonal fun i =>
    (P.modeCovariance L N ((P.modeEquiv L N).symm i).1.1 ((P.modeEquiv L N).symm i).2)⁻¹

variable {L}

theorem wickKernel_det_ne_zero (hL : 0 < L) : (P.wickKernel L N).det ≠ 0 := by
  rw [wickKernel, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (P.modeCovariance_ne_zero hL N ((P.modeEquiv L N).symm i).1.2 _)

variable (L)

/-- The Grassmann Gaussian integration `∫ P_Z^{[≤N]}(dψ) ·` of (4.3), as a linear functional. -/
noncomputable def wick : Algebra (P.dim L N) →ₗ[ℂ] ℂ :=
  ((P.wickKernel L N).det)⁻¹ •
    ((berezin (P.dim L N)).comp (LinearMap.mulRight ℂ (bilinearExp (P.dim L N) (P.wickKernel L N))))

theorem wick_apply (F : Algebra (P.dim L N)) (hK : (P.wickKernel L N).det ≠ 0) :
    P.wick L N F = gaussianExpectation (P.wickKernel L N) hK F := by
  simp [wick, gaussianExpectation, div_eq_inv_mul]

variable {L}

/-- Normalization of the Wick functional. -/
theorem wick_one (hL : 0 < L) : P.wick L N 1 = 1 := by
  rw [P.wick_apply L N 1 (P.wickKernel_det_ne_zero N hL), gaussianExpectation_one]

private theorem wickKernel_inv (hL : 0 < L) :
    (P.wickKernel L N)⁻¹ = Matrix.diagonal fun i =>
      P.modeCovariance L N ((P.modeEquiv L N).symm i).1.1 ((P.modeEquiv L N).symm i).2 := by
  apply Matrix.inv_eq_left_inv
  rw [wickKernel, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (P.modeCovariance_ne_zero hL N ((P.modeEquiv L N).symm i).1.2 _)

private theorem wick_pair_index (hL : 0 < L) (i j : Fin (P.dim L N)) :
    P.wick L N (pair i j) =
      if i = j then P.modeCovariance L N ((P.modeEquiv L N).symm i).1.1
        ((P.modeEquiv L N).symm i).2 else 0 := by
  rw [P.wick_apply L N _ (P.wickKernel_det_ne_zero N hL), gaussianExpectation_pair,
    P.wickKernel_inv N hL]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Matrix.diagonal_apply_eq]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- GMT20 (4.3): `∫ P(dψ) ψ̂^-_{k,ω} ψ̂^+_{k',ω'} = δ_{ω,ω'} δ_{k,k'} L² χ_N(k)/(Z D̄_ω(k))`, for
every pair of antiperiodic modes, active or not. -/
theorem wick_psiHat_pair (hL : 0 < L) (n n' : ℤ × ℤ) (w w' : ℤˣ) :
    P.wick L N (P.psiHat L N false n w * P.psiHat L N true n' w') =
      if n = n' ∧ w = w' then P.modeCovariance L N n w else 0 := by
  classical
  by_cases hn : n ∈ P.activeModes L N
  · by_cases hn' : n' ∈ P.activeModes L N
    · simp only [psiHat, dif_pos hn, dif_pos hn', Bool.false_eq_true, if_false, if_true]
      change P.wick L N (pair _ _) = _
      rw [P.wick_pair_index N hL]
      simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        Subtype.mk.injEq]
    · have hne : ¬ (n = n' ∧ w = w') := fun h => hn' (h.1 ▸ hn)
      simp [psiHat, dif_neg hn', hne]
  · simp only [psiHat, dif_neg hn, zero_mul, map_zero]
    split_ifs with h
    · exact (P.modeCovariance_eq_zero hL N hn w).symm
    · rfl

variable (L)

/-- The phase `e^{± i k(n)·x}` of the mode `n` at the position `x`. -/
noncomputable def modePhase (plus : Bool) (n : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp ((if plus then Complex.I else -Complex.I) * (dot (P.modeMomentum L n) x : ℂ))

/-- GMT20 (4.7): `ψ^±_{x,ω} = L^{-2} Σ_{k∈𝒦} e^{± i k x} ψ̂^±_{k,ω}`; only active modes contribute. -/
noncomputable def field (plus : Bool) (w : ℤˣ) (x : ℝ × ℝ) : Algebra (P.dim L N) :=
  ((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ P.activeModes L N, P.modePhase L plus n x • P.psiHat L N plus n w

/-- GMT20 (4.10): `ρ^{(1)}_{x,ω} = ψ^+_{x,ω} ψ^-_{x,ω}`. -/
noncomputable def rho1 (w : ℤˣ) (x : ℝ × ℝ) : Algebra (P.dim L N) :=
  P.field L N true w x * P.field L N false w x

/-- GMT20 (4.10): `ρ^{(2)}_{x,ω} = ψ^+_{x,ω} ψ^-_{x,-ω}`. -/
noncomputable def rho2 (w : ℤˣ) (x : ℝ × ℝ) : Algebra (P.dim L N) :=
  P.field L N true w x * P.field L N false (-w) x

/-- The two bilinears of (4.10), indexed by `j ∈ {1, 2}` (`j = 1` density, `j = 2` mass). -/
noncomputable def rho (j : Fin 2) (w : ℤˣ) (x : ℝ × ℝ) : Algebra (P.dim L N) :=
  if j = 0 then P.rho1 L N w x else P.rho2 L N w x

/-! ### Homogeneity -/

private theorem exteriorPower_one_eq (d : ℕ) :
    ⋀[ℂ]^1 (GeneratorSpace d) = LinearMap.range (ExteriorAlgebra.ι ℂ) := pow_one _

theorem psiHat_mem_one (plus : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    P.psiHat L N plus n w ∈ ⋀[ℂ]^1 (GeneratorSpace (P.dim L N)) := by
  classical
  rw [exteriorPower_one_eq]
  unfold psiHat
  split_ifs
  · exact LinearMap.mem_range_self _ _
  · exact LinearMap.mem_range_self _ _
  · exact Submodule.zero_mem _

theorem field_mem_one (plus : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    P.field L N plus w x ∈ ⋀[ℂ]^1 (GeneratorSpace (P.dim L N)) := by
  unfold field
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ => ?_)
  exact Submodule.smul_mem _ _ (P.psiHat_mem_one L N plus n w)

/-- A product of two fields is homogeneous of degree two. -/
theorem field_mul_mem_two (p₁ p₂ : Bool) (w₁ w₂ : ℤˣ) (x₁ x₂ : ℝ × ℝ) :
    P.field L N p₁ w₁ x₁ * P.field L N p₂ w₂ x₂ ∈ ⋀[ℂ]^2 (GeneratorSpace (P.dim L N)) := by
  have h := SetLike.mul_mem_graded (A := fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace (P.dim L N)))
    (P.field_mem_one L N p₁ w₁ x₁) (P.field_mem_one L N p₂ w₂ x₂)
  simpa using h

theorem rho_mem_two (j : Fin 2) (w : ℤˣ) (x : ℝ × ℝ) :
    P.rho L N j w x ∈ ⋀[ℂ]^2 (GeneratorSpace (P.dim L N)) := by
  unfold rho rho1 rho2
  split_ifs
  · exact P.field_mul_mem_two L N true false w w x x
  · exact P.field_mul_mem_two L N true false w (-w) x x

/-- Bilinear expansion of the Wick functional on two finite linear combinations. -/
theorem wick_sum_mul_sum {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (X : ι → Algebra (P.dim L N)) (Y : κ → Algebra (P.dim L N)) :
    P.wick L N ((∑ i ∈ S, a i • X i) * (∑ j ∈ T, b j • Y j)) =
      ∑ i ∈ S, ∑ j ∈ T, a i * b j * P.wick L N (X i * Y j) := by
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]

/-! ### The free two-point function, GMT20 (4.8) -/

variable {L}

/-- GMT20 (4.8): `∫ P(dψ) ψ^-_{x,ω} ψ^+_{y,ω} = (Z L²)^{-1} Σ_k e^{-ik(x-y)} χ_N(k)/D̄_ω(k)`. -/
theorem wick_field_pair (hL : 0 < L) (w : ℤˣ) (x y : ℝ × ℝ) :
    P.wick L N (P.field L N false w x * P.field L N true w y) =
      ((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹ * ∑ n ∈ P.activeModes L N,
        Complex.exp (-Complex.I * (dot (P.modeMomentum L n) x - dot (P.modeMomentum L n) y : ℝ)) *
          ((P.uvCutoff L N n : ℂ) / P.dispersion w (P.modeMomentum L n)) := by
  classical
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hZ : (P.Z : ℂ) ≠ 0 := by exact_mod_cast P.Z_pos.ne'
  unfold field
  rw [smul_mul_smul_comm, map_smul, P.wick_sum_mul_sum, smul_eq_mul]
  simp_rw [P.wick_psiHat_pair N hL, and_true, mul_ite, mul_zero, Finset.sum_ite_eq]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [if_pos hn]
  unfold modePhase modeCovariance
  have hD := P.dispersion_modeMomentum_ne_zero hL w n
  have hexp : Complex.exp (-Complex.I *
      ((dot (P.modeMomentum L n) x - dot (P.modeMomentum L n) y : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (dot (P.modeMomentum L n) x : ℂ)) *
        Complex.exp (Complex.I * (dot (P.modeMomentum L n) y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  push_cast
  field_simp

end GMT20Parameters

end TiltedIsing.Impl.Reference
