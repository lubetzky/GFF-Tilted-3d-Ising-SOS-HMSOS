-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import TiltedIsing.Impl.RG.FirstSourcesFormalExponential
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic

/-!
# Construction lemma, sub-step (1): nilpotency and the exact exponential and logarithm

The step of the
pure-local recursion (`GMT20Parameters.pureLocalStep`) uses the truncated series `expTrunc` and
`logNormalized` on the finite exterior algebra `Alg m`. This file proves that on the relevant
elements both truncations are exact.

* `ExteriorNilpotent.pow_finrank_succ_eq_zero`, `ExteriorNilpotent.list_prod_eq_zero`: in the
 exterior algebra of a finite-dimensional vector space `M` over a field, a product of more than
 `dim M` elements of zero augmentation vanishes (the augmentation ideal is nilpotent). The proof
 uses the filtration `F_n = ⨆_i ⋀^{n+i} M`, with `F_a F_b ≤ F_{a+b}`, `F_n = 0` for
 `n > dim M` (an alternating map vanishes on linearly dependent families) and
 `x - ε(x) ∈ F_1`.
* `TwoBlock.scalarPart_eq_algebraMapInv`: the scalar coefficient of `Alg m` is the augmentation.
 Hence `scalarPart` is multiplicative and `pow_eq_zero_of_scalarPart_eq_zero`:
 `scalarPart x = 0 → x ^ (4m+1) = 0`.
* `expTrunc_eq_exp`: on zero scalar part, `expTrunc` is the exponential `IsNilpotent.exp`;
 `expTrunc_add_of_commute` is the addition formula.
* `expTrunc_logNormalized`: `scalarPart y ≠ 0 → expTrunc (logNormalized y) = (scalarPart y)⁻¹ • y`,
 from the power series identity `exp(log(1+X)) = 1+X` (Mathlib `PowerSeries.subst_exp_log`, in
 the finite Taylor form `RG.firstSourceUniversalExpLog_coefficient`).
* `logNormalized_expTrunc`: `scalarPart w = 0 → logNormalized (expTrunc w) = w`.
* `scalarPart_substitute`, `scalarPart_rescaleEven`, `scalarPart_logNormalized`: the operations
 of the step preserve the scalar part, resp. produce zero scalar part.

Project closure: Mathlib, `Reference/GMT20FiniteModelParameters`, `Reference/GMT17TwoBlockGrassmann`,
`Reference/GMT17PureLocalBeta`, `RG/FirstSourcesFormalExponential` (all Mathlib-only).
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

/-! ### The augmentation ideal of a finite exterior algebra is nilpotent -/

namespace ExteriorNilpotent

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Exterior powers above the dimension vanish. -/
theorem exteriorPower_eq_bot [FiniteDimensional K M] {n : ℕ} (hn : Module.finrank K M < n) : ⋀[K]^n M = ⊥ := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree, Submodule.span_eq_bot]
  rintro _ ⟨v, rfl⟩
  apply AlternatingMap.map_linearDependent
  intro hli
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

variable (K M) in
/-- The augmentation filtration `F_n = ⨆_i ⋀^{n+i} M`. -/
noncomputable def augmentationFiltration (n : ℕ) : Submodule K (ExteriorAlgebra K M) :=
  ⨆ i : ℕ, ⋀[K]^(n + i) M

theorem augmentationFiltration_mul_le (a b : ℕ) :
    augmentationFiltration K M a * augmentationFiltration K M b ≤
      augmentationFiltration K M (a + b) := by
  unfold augmentationFiltration
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => le_iSup_of_le (i + j) (le_of_eq ?_)
  rw [← pow_add, show a + i + (b + j) = a + b + (i + j) by ring]

theorem augmentationFiltration_anti {a b : ℕ} (h : a ≤ b) :
    augmentationFiltration K M b ≤ augmentationFiltration K M a := by
  refine iSup_le fun i => le_iSup_of_le (b - a + i) (le_of_eq ?_)
  rw [show a + (b - a + i) = b + i by omega]

theorem augmentationFiltration_eq_bot [FiniteDimensional K M] {n : ℕ} (hn : Module.finrank K M < n) :
    augmentationFiltration K M n = ⊥ :=
  eq_bot_iff.mpr (iSup_le fun _ => (exteriorPower_eq_bot (by omega)).le)

theorem one_mem_augmentationFiltration_zero : (1 : ExteriorAlgebra K M) ∈
    augmentationFiltration K M 0 := by
  refine (le_iSup (fun i : ℕ => ⋀[K]^(0 + i) M) 0) ?_
  simp only [add_zero, pow_zero]
  exact Submodule.mem_one.mpr ⟨1, map_one _⟩

theorem ι_mem_augmentationFiltration_one (v : M) :
    ExteriorAlgebra.ι K v ∈ augmentationFiltration K M 1 := by
  refine (le_iSup (fun i : ℕ => ⋀[K]^(1 + i) M) 0) ?_
  simp only [add_zero, pow_one]
  exact LinearMap.mem_range_self _ _

/-- The augmentation kills the first filtration step. -/
theorem algebraMapInv_eq_zero_of_mem {x : ExteriorAlgebra K M}
    (hx : x ∈ augmentationFiltration K M 1) : ExteriorAlgebra.algebraMapInv x = 0 := by
  have hle : augmentationFiltration K M 1 ≤
      LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := K) (M := M)).toLinearMap := by
    refine iSup_le fun i => ?_
    change LinearMap.range (ExteriorAlgebra.ι K (M := M)) ^ (1 + i) ≤ _
    rw [add_comm, pow_succ]
    refine Submodule.mul_le.mpr fun a _ b hb => ?_
    obtain ⟨v, rfl⟩ := hb
    simp [ExteriorAlgebra.algebraMapInv]
  simpa using hle hx

/-- `x - ε(x) ∈ F_1`. -/
theorem sub_algebraMap_mem (x : ExteriorAlgebra K M) :
    x - algebraMap K _ (ExteriorAlgebra.algebraMapInv x) ∈ augmentationFiltration K M 1 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [ExteriorAlgebra.algebraMap_leftInverse M r, sub_self]
    exact Submodule.zero_mem _
  | ι v =>
    have h0 : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι K v) = 0 :=
      algebraMapInv_eq_zero_of_mem (ι_mem_augmentationFiltration_one v)
    rw [h0, map_zero, sub_zero]
    exact ι_mem_augmentationFiltration_one v
  | mul a b ha hb =>
    set r := ExteriorAlgebra.algebraMapInv a
    set s := ExteriorAlgebra.algebraMapInv b
    have hkey : a * b - algebraMap K _ (ExteriorAlgebra.algebraMapInv (a * b)) =
        (a - algebraMap K _ r) * (b - algebraMap K _ s) + r • (b - algebraMap K _ s) +
          s • (a - algebraMap K _ r) := by
      rw [map_mul, map_mul]
      simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, smul_sub, smul_smul]
      rw [mul_comm s r]
      abel
    rw [hkey]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hb))
      (Submodule.smul_mem _ _ ha)
    exact augmentationFiltration_anti (by norm_num)
      (augmentationFiltration_mul_le 1 1 (Submodule.mul_mem_mul ha hb))
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb

theorem mem_augmentationFiltration_one {x : ExteriorAlgebra K M}
    (hx : ExteriorAlgebra.algebraMapInv x = 0) : x ∈ augmentationFiltration K M 1 := by
  simpa [hx] using sub_algebraMap_mem x

theorem pow_mem_augmentationFiltration {x : ExteriorAlgebra K M}
    (hx : x ∈ augmentationFiltration K M 1) (n : ℕ) : x ^ n ∈ augmentationFiltration K M n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_augmentationFiltration_zero
  | succ n ih => rw [pow_succ]; exact augmentationFiltration_mul_le n 1 (Submodule.mul_mem_mul ih hx)

theorem list_prod_mem_augmentationFiltration (l : List (ExteriorAlgebra K M))
    (hl : ∀ x ∈ l, ExteriorAlgebra.algebraMapInv x = 0) :
    l.prod ∈ augmentationFiltration K M l.length := by
  induction l with
  | nil => exact one_mem_augmentationFiltration_zero
  | cons x l ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    exact augmentationFiltration_mul_le 1 l.length (Submodule.mul_mem_mul
      (mem_augmentationFiltration_one (hl x List.mem_cons_self))
      (ih fun y hy => hl y (List.mem_cons_of_mem x hy)))

/-- A product of more than `dim M` elements of zero augmentation vanishes. -/
theorem list_prod_eq_zero [FiniteDimensional K M] (l : List (ExteriorAlgebra K M))
    (hl : ∀ x ∈ l, ExteriorAlgebra.algebraMapInv x = 0) (hlen : Module.finrank K M < l.length) :
    l.prod = 0 := by
  have h := list_prod_mem_augmentationFiltration l hl
  rwa [augmentationFiltration_eq_bot hlen, Submodule.mem_bot] at h

/-- The augmentation ideal is nilpotent: `x ^ (dim M + 1) = 0` when `ε(x) = 0`. -/
theorem pow_finrank_succ_eq_zero [FiniteDimensional K M] {x : ExteriorAlgebra K M}
    (hx : ExteriorAlgebra.algebraMapInv x = 0) : x ^ (Module.finrank K M + 1) = 0 := by
  have h := pow_mem_augmentationFiltration (mem_augmentationFiltration_one hx)
    (Module.finrank K M + 1)
  rwa [augmentationFiltration_eq_bot (by omega), Submodule.mem_bot] at h

end ExteriorNilpotent

/-! ### The two-block algebra -/

namespace TwoBlock

variable {m : ℕ}

/-- The scalar coefficient of `Alg m` is the augmentation of the exterior algebra. -/
theorem scalarPart_eq_algebraMapInv :
    (scalarPart : Alg m →ₗ[ℂ] ℂ) =
      (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toLinearMap := by
  apply (basis m).ext
  intro U
  by_cases hU : U = ∅
  · subst U
    change (basis m).coord ∅ (basis m ∅) = ExteriorAlgebra.algebraMapInv (basis m ∅)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, basis_empty,
      map_one]
  · have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    have haug : ExteriorAlgebra.algebraMapInv (basis m U) = (0 : ℂ) := by
      change ExteriorAlgebra.algebraMapInv ((Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra U) = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (4 * m)))
        (n := U.card) rfl, ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
        map_list_prod]
      simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
        ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
      exact zero_pow hpos.ne'
    simpa [scalarPart, Module.Basis.coord_apply, hU, Ne.symm hU] using haug.symm

theorem scalarPart_apply (x : Alg m) :
    scalarPart x = ExteriorAlgebra.algebraMapInv x := by
  rw [scalarPart_eq_algebraMapInv]; rfl

theorem scalarPart_mul (x y : Alg m) : scalarPart (x * y) = scalarPart x * scalarPart y := by
  simp only [scalarPart_apply, map_mul]

theorem scalarPart_pow (x : Alg m) (n : ℕ) : scalarPart (x ^ n) = scalarPart x ^ n := by
  simp only [scalarPart_apply, map_pow]

theorem scalarPart_algebraMap (c : ℂ) : scalarPart (algebraMap ℂ (Alg m) c) = c := by
  rw [scalarPart_apply]; exact ExteriorAlgebra.algebraMap_leftInverse _ c

theorem finrank_gen : Module.finrank ℂ (Gen m) = 4 * m := Module.finrank_fin_fun ℂ

/-- Nilpotency of the scalar-free part of `Alg m`: `x ^ (4m+1) = 0`. -/
theorem pow_eq_zero_of_scalarPart_eq_zero {x : Alg m} (hx : scalarPart x = 0) :
    x ^ (4 * m + 1) = 0 := by
  have h := ExteriorNilpotent.pow_finrank_succ_eq_zero (K := ℂ) (M := Gen m) (x := x)
    (by rwa [← scalarPart_apply])
  rwa [finrank_gen] at h

theorem pow_eq_zero_of_scalarPart_eq_zero_of_le {x : Alg m} (hx : scalarPart x = 0) {n : ℕ}
    (hn : 4 * m + 1 ≤ n) : x ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_eq_zero_of_scalarPart_eq_zero hx, zero_mul]

/-- A product of more than `4m` scalar-free elements of `Alg m` vanishes. -/
theorem list_prod_eq_zero_of_scalarPart (l : List (Alg m)) (hl : ∀ x ∈ l, scalarPart x = 0)
    (hlen : 4 * m < l.length) : l.prod = 0 :=
  ExteriorNilpotent.list_prod_eq_zero l (fun x hx => by rw [← scalarPart_apply]; exact hl x hx)
    (by rwa [finrank_gen])

/-! ### Scalar parts of the operations of the step -/

/-- The substitution `F(φ) ↦ F(φ + ξ)` preserves the scalar part. -/
theorem scalarPart_substitute (x : Alg m) : scalarPart (substitute x) = scalarPart x := by
  have h : (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).comp substitute =
      ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp [substitute, ExteriorAlgebra.algebraMapInv]
  rw [scalarPart_apply, scalarPart_apply, ← AlgHom.comp_apply, h]

/-- `rescaleEven` preserves the scalar part. -/
theorem scalarPart_rescaleEven (c : ℂ) (x : Alg m) :
    scalarPart (rescaleEven c x) = scalarPart x := by
  have h : scalarPart ∘ₗ rescaleEven c = (scalarPart : Alg m →ₗ[ℂ] ℂ) := by
    apply (basis m).ext
    intro U
    simp only [LinearMap.comp_apply, rescaleEven, Module.Basis.constr_basis, map_smul,
      scalarPart, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases hU : U = ∅
    · subst hU; simp
    · simp [hU]
  exact LinearMap.congr_fun h x

theorem scalarPart_expTrunc (x : Alg m) :
    scalarPart (expTrunc x) =
      ∑ k ∈ Finset.range (4 * m + 2), ((k.factorial : ℂ)⁻¹) * scalarPart x ^ k := by
  simp [expTrunc, map_sum, scalarPart_pow]

theorem scalarPart_expTrunc_of_scalarPart_eq_zero {x : Alg m} (hx : scalarPart x = 0) :
    scalarPart (expTrunc x) = 1 := by
  rw [scalarPart_expTrunc, hx, Finset.sum_range_succ']
  simp

/-- The normalized logarithm has zero scalar part when the vacuum factor is nonzero. -/
theorem scalarPart_logNormalized {y : Alg m} (hy : scalarPart y ≠ 0) :
    scalarPart (logNormalized y) = 0 := by
  have hu : scalarPart ((scalarPart y)⁻¹ • y - 1) = 0 := by
    rw [map_sub, map_smul, scalarPart_one, smul_eq_mul, inv_mul_cancel₀ hy, sub_self]
  simp [logNormalized, map_sum, scalarPart_pow, hu]

/-! ### The exponential -/

/-- On scalar-free elements `expTrunc` is the exponential `IsNilpotent.exp`. -/
theorem expTrunc_eq_exp {x : Alg m} (hx : scalarPart x = 0) :
    expTrunc x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_scalarPart_eq_zero_of_le hx (n := 4 * m + 2)
    (by omega)), expTrunc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← algebraMap_smul ℂ ((k.factorial : ℚ)⁻¹) (x ^ k)]
  congr 1
  simp

/-- Truncation independence: any truncation beyond degree `4m` gives `expTrunc`. -/
theorem expTrunc_eq_sum_range {x : Alg m} (hx : scalarPart x = 0) {N : ℕ} (hN : 4 * m + 1 ≤ N) :
    expTrunc x = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • x ^ k := by
  have hsplit : ∀ N', 4 * m + 1 ≤ N' →
      ∑ k ∈ Finset.range N', ((k.factorial : ℂ)⁻¹) • x ^ k =
        ∑ k ∈ Finset.range (4 * m + 1), ((k.factorial : ℂ)⁻¹) • x ^ k := by
    intro N' hN'
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN') fun k hk hk' => ?_).symm
    simp only [Finset.mem_range, not_lt] at hk'
    rw [pow_eq_zero_of_scalarPart_eq_zero_of_le hx hk', smul_zero]
  rw [expTrunc, hsplit _ (by omega), hsplit _ hN]

theorem isNilpotent_of_scalarPart_eq_zero {x : Alg m} (hx : scalarPart x = 0) : IsNilpotent x :=
  ⟨_, pow_eq_zero_of_scalarPart_eq_zero hx⟩

/-- The addition formula for commuting scalar-free elements. -/
theorem expTrunc_add_of_commute {x y : Alg m} (hxy : Commute x y) (hx : scalarPart x = 0)
    (hy : scalarPart y = 0) : expTrunc (x + y) = expTrunc x * expTrunc y := by
  have hxy0 : scalarPart (x + y) = 0 := by rw [map_add, hx, hy, add_zero]
  rw [expTrunc_eq_exp hxy0, expTrunc_eq_exp hx, expTrunc_eq_exp hy]
  exact IsNilpotent.exp_add_of_commute hxy (isNilpotent_of_scalarPart_eq_zero hx)
    (isNilpotent_of_scalarPart_eq_zero hy)

/-! ### The logarithm -/

/-- The finite exp/log identity at one element with vanishing high powers (the projection-free
form of `RG.firstSourceUniversalExpLog_project_of_high_powers`). -/
theorem aeval_universalExpLog_of_pow_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] (a : A) (n : ℕ)
    (hhigh : ∀ r, n < r → a ^ r = 0) :
    Polynomial.aeval a (RG.firstSourceUniversalExpLog n) = 1 + a := by
  let P := RG.firstSourceUniversalExpLog n - (1 + Polynomial.X)
  have hp (r : ℕ) (hr : r ≤ n) : P.coeff r = 0 := by
    simp only [P, Polynomial.coeff_sub, RG.firstSourceUniversalExpLog_coefficient n r hr, sub_self]
  have hz : Polynomial.aeval a P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h : r ≤ n
    · rw [hp r h, map_zero, zero_mul]
    · rw [hhigh r (by omega), mul_zero]
  have he : Polynomial.aeval a P = Polynomial.aeval a (RG.firstSourceUniversalExpLog n) - (1 + a) := by
    simp [P]
  rwa [he, sub_eq_zero] at hz

/-- `logNormalized y` is the evaluation of the Taylor polynomial of `log(1+X)` at
`u = y/y₀ - 1`. -/
theorem logNormalized_eq_aeval (y : Alg m) :
    logNormalized y = Polynomial.aeval ((scalarPart y)⁻¹ • y - 1)
      (RG.firstSourceUniversalLog (4 * m + 2)) := by
  set u := (scalarPart y)⁻¹ • y - 1
  rw [RG.firstSourceUniversalLog, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    Finset.sum_range_succ', logNormalized]
  simp only [PowerSeries.coeff_log, ite_true, Nat.add_one_ne_zero, ite_false, map_zero, zero_mul,
    add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  congr 1
  simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
  ring

/-- Exactness of the normalized logarithm: `exp(log(y/y₀)) = y/y₀`. -/
theorem expTrunc_logNormalized {y : Alg m} (hy : scalarPart y ≠ 0) :
    expTrunc (logNormalized y) = (scalarPart y)⁻¹ • y := by
  set u := (scalarPart y)⁻¹ • y - 1 with hu_def
  have hu : scalarPart u = 0 := by
    rw [hu_def, map_sub, map_smul, scalarPart_one, smul_eq_mul, inv_mul_cancel₀ hy, sub_self]
  have hw := scalarPart_logNormalized hy
  have hhigh : ∀ r, 4 * m + 2 < r → u ^ r = 0 :=
    fun r hr => pow_eq_zero_of_scalarPart_eq_zero_of_le hu (by omega)
  have h1 := aeval_universalExpLog_of_pow_eq_zero u (4 * m + 2) hhigh
  rw [RG.firstSourceUniversalExpLog, map_sum] at h1
  have hlog : Polynomial.aeval u (RG.firstSourceUniversalLog (4 * m + 2)) = logNormalized y :=
    (logNormalized_eq_aeval y).symm
  simp only [map_mul, map_pow, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, hlog] at h1
  rw [expTrunc_eq_sum_range hw (N := 4 * m + 2 + 1) (by omega), h1, hu_def]
  abel

/-- `logNormalized` is invariant under nonzero rescaling. -/
theorem logNormalized_smul {c : ℂ} (hc : c ≠ 0) (y : Alg m) :
    logNormalized (c • y) = logNormalized y := by
  by_cases hy : scalarPart y = 0
  · simp [logNormalized, hy]
  · simp only [logNormalized, map_smul, smul_eq_mul, mul_inv, smul_smul]
    rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- A scalar-free element with trivial exponential is zero. -/
theorem eq_zero_of_expTrunc_eq_one {w : Alg m} (hw : scalarPart w = 0) (h : expTrunc w = 1) :
    w = 0 := by
  set q : Alg m := ∑ k ∈ Finset.range (4 * m + 1), (((k + 1).factorial : ℂ)⁻¹) • w ^ k
  have hfac : expTrunc w - 1 = w * q := by
    rw [expTrunc_eq_sum_range hw (N := 4 * m + 1 + 1) (by omega), Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, pow_succ']
  have hq : IsUnit q := by
    have hq1 : q - 1 = w * ∑ k ∈ Finset.range (4 * m), (((k + 2).factorial : ℂ)⁻¹) • w ^ k := by
      simp only [q]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, pow_succ']
    have hnil : IsNilpotent (q - 1) := by
      rw [hq1]
      refine (Commute.isNilpotent_mul_right ?_ (isNilpotent_of_scalarPart_eq_zero hw))
      exact Commute.sum_right _ _ _ fun k _ => (Commute.pow_right (Commute.refl w) k).smul_right _
    have := hnil.isUnit_one_add
    rwa [add_sub_cancel] at this
  rw [h, sub_self] at hfac
  exact hq.mul_left_eq_zero.mp hfac.symm

/-- Exactness of the logarithm on exponentials: `log(exp w) = w` for scalar-free `w`. -/
theorem logNormalized_expTrunc {w : Alg m} (hw : scalarPart w = 0) :
    logNormalized (expTrunc w) = w := by
  set y := expTrunc w with hy_def
  have hy0 : scalarPart y = 1 := scalarPart_expTrunc_of_scalarPart_eq_zero hw
  set w' := logNormalized y with hw'_def
  have hw' : scalarPart w' = 0 := scalarPart_logNormalized (by rw [hy0]; exact one_ne_zero)
  have hexp : expTrunc w' = y := by
    rw [hw'_def, expTrunc_logNormalized (by rw [hy0]; exact one_ne_zero), hy0, inv_one, one_smul]
  -- `w'` is a polynomial in `w`
  have hcomm : Commute w' (-w) := by
    have hyw : Commute y w := by
      rw [hy_def, expTrunc]
      exact Commute.sum_left _ _ _ fun k _ => (Commute.pow_left (Commute.refl w) k).smul_left _
    have huw : Commute ((scalarPart y)⁻¹ • y - 1) w :=
      (hyw.smul_left _).sub_left (Commute.one_left w)
    rw [hw'_def, logNormalized]
    refine Commute.neg_right ?_
    exact Commute.sum_left _ _ _ fun k _ => (huw.pow_left _).smul_left _
  have hneg : scalarPart (-w) = 0 := by rw [map_neg, hw, neg_zero]
  have hone : expTrunc (w' + -w) = 1 := by
    rw [expTrunc_add_of_commute hcomm hw' hneg, hexp, hy_def,
      ← expTrunc_add_of_commute (Commute.neg_right (Commute.refl w)) hw hneg, add_neg_cancel,
      expTrunc_zero]
  have h0 := eq_zero_of_expTrunc_eq_one (by rw [map_add, hw', hneg, add_zero]) hone
  rwa [← sub_eq_add_neg, sub_eq_zero] at h0

end TwoBlock

end TiltedIsing.Impl.Reference
