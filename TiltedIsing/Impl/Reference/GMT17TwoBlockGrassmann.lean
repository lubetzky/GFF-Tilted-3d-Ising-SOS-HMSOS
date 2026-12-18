-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two-block finite Grassmann algebra for one multiscale integration step

One step of the multiscale integration of GMT17 §6.1 (A. Giuliani, V. Mastropietro,
F. L. Toninelli, *Height fluctuations in interacting dimers*, 2017, arXiv:1406.7710, (6.42)–(6.52))
and GMT20 §6.2.3 (arXiv:1904.07526, (6.47)–(6.54)) integrates a single-scale field `ξ` with a
diagonal covariance and keeps the remaining field `φ` external:
`e^{V'(φ)} ∝ ∫ P_g(dξ) e^{V̂(φ + ξ)}`. This file supplies, for `m` generator pairs, the finite
exterior algebra on the `4m` generators `φ^∓_a, ξ^∓_a` and the three operations used there.

Only Mathlib is imported.

## Statement

* Generators: `Fin (4m)`, `φ^-_a = 2a`, `φ^+_a = 2a + 1`, `ξ^-_a = 2m + 2a`, `ξ^+_a = 2m + 2a + 1`.
  The ordered monomial basis `basis m S` is the product of the generators of `S` in increasing
  index order (`Module.Basis.ExteriorAlgebra`), so every `φ` precedes every `ξ`, and each pair
  `ξ^-_a ξ^+_a` is adjacent.
* `partialWick g` is the Grassmann Gaussian integration over the `ξ` block with propagator
  `∫ P_g(dξ) ξ^-_a ξ^+_b = δ_{ab} g_a` (GMT20 footnote 6 with a diagonal propagator), acting
  as the identity on `φ`: on `e_S = e_{S_φ} e_{S_ξ}` it returns `(∏_{a} g_a) e_{S_φ}` when `S_ξ`
  is a union of complete pairs `{ξ^-_a, ξ^+_a}` (whose ordered product is `∏_a ξ^-_a ξ^+_a`, of
  Wick value `∏_a g_a`), and `0` otherwise. Checks: `partialWick_one`,
  `partialWick_xi_pair` (the propagator `δ_{ab} g_a`); `basis_pair`, `basis_quad` (ordered
  monomials are increasing products of generators).
* `torus lam` rescales generator `i` by `lam i`; `repr_torus` gives the homogeneity of
  coefficients, used to extract coefficients of products of generators.
* `substitute` is the algebra map `φ_i ↦ φ_i + ξ_i`, `ξ_i ↦ 0`, i.e. `F(φ) ↦ F(φ + ξ)`.
* `rescaleEven c` multiplies the degree-`2k` part by `c^k`: on even elements it is the
  substitution `φ ↦ c^{1/2} φ`.
* `expTrunc` and `logNormalized` are the exponential and `log(y/y₀)` (`y₀` the scalar part)
  series truncated after degree `4m + 1`; on elements of zero scalar part, resp. scalar part
  `y₀ ≠ 0`, the truncation is exact because a product of `4m + 1` elements of positive degree
  vanishes.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.TwoBlock

variable (m : ℕ)

/-- The generator space. -/
abbrev Gen : Type := Fin (4 * m) → ℂ

/-- The finite exterior algebra on the `4m` generators. -/
abbrev Alg : Type := ExteriorAlgebra ℂ (Gen m)

/-- The ordered monomial basis. -/
noncomputable def basis : Module.Basis (Finset (Fin (4 * m))) ℂ (Alg m) :=
  Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4 * m)))

variable {m}

/-- Index of `φ^-_a` (`plus = false`) or `φ^+_a` (`plus = true`). -/
def phiIdx (a : Fin m) (plus : Bool) : Fin (4 * m) :=
  ⟨2 * a.val + (if plus then 1 else 0), by have := a.isLt; split_ifs <;> omega⟩

/-- Index of `ξ^-_a` (`plus = false`) or `ξ^+_a` (`plus = true`). -/
def xiIdx (a : Fin m) (plus : Bool) : Fin (4 * m) :=
  ⟨2 * m + 2 * a.val + (if plus then 1 else 0), by have := a.isLt; split_ifs <;> omega⟩

/-- The generator with index `i`. -/
noncomputable def gen (i : Fin (4 * m)) : Alg m := ExteriorAlgebra.ι ℂ (Pi.single i 1)

/-- The external field generators `φ^∓_a`. -/
noncomputable def phi (plus : Bool) (a : Fin m) : Alg m := gen (phiIdx a plus)

/-- The integrated field generators `ξ^∓_a`. -/
noncomputable def xi (plus : Bool) (a : Fin m) : Alg m := gen (xiIdx a plus)

/-- The `φ` block. -/
def InPhiBlock (i : Fin (4 * m)) : Prop := i.val < 2 * m

instance : DecidablePred (InPhiBlock (m := m)) := fun i => Nat.decLt _ _

/-- The `ξ` pairs `a` with `ξ^-_a ∈ S`. -/
def xiPairs (S : Finset (Fin (4 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun a => xiIdx a false ∈ S

/-- `S ∩ ξ` is a union of complete pairs `{ξ^-_a, ξ^+_a}`. -/
def XiPairClosed (S : Finset (Fin (4 * m))) : Prop :=
  ∀ a : Fin m, xiIdx a false ∈ S ↔ xiIdx a true ∈ S

instance (S : Finset (Fin (4 * m))) : Decidable (XiPairClosed S) := by
  unfold XiPairClosed; infer_instance

/-- Grassmann Gaussian integration over the `ξ` block with diagonal propagator `g`. -/
noncomputable def partialWick (g : Fin m → ℂ) : Alg m →ₗ[ℂ] Alg m :=
  (basis m).constr ℂ fun S =>
    if XiPairClosed S then (∏ a ∈ xiPairs S, g a) • basis m (S.filter InPhiBlock) else 0

/-- The linear map on generators `φ_i ↦ φ_i + ξ_i`, `ξ_i ↦ 0`. -/
noncomputable def shiftGen : Gen m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (4 * m))).constr ℂ fun i =>
    if h : i.val < 2 * m then Pi.single i 1 + Pi.single ⟨i.val + 2 * m, by omega⟩ 1 else 0

/-- `F(φ) ↦ F(φ + ξ)`. -/
noncomputable def substitute : Alg m →ₐ[ℂ] Alg m := ExteriorAlgebra.map shiftGen

/-- Multiplies the degree-`2k` component by `c^k`; on even elements, `φ ↦ c^{1/2} φ`. -/
noncomputable def rescaleEven (c : ℂ) : Alg m →ₗ[ℂ] Alg m :=
  (basis m).constr ℂ fun S => (c ^ (S.card / 2)) • basis m S

/-- The scalar (degree-zero) coefficient. -/
noncomputable def scalarPart : Alg m →ₗ[ℂ] ℂ := (basis m).coord ∅

/-- The exponential series truncated after degree `4m + 1`. -/
noncomputable def expTrunc (x : Alg m) : Alg m :=
  ∑ k ∈ Finset.range (4 * m + 2), ((k.factorial : ℂ)⁻¹) • x ^ k

/-- `log(y / y₀)`, `y₀` the scalar part of `y`, as the series of `log(1 + u)` truncated after
degree `4m + 1`. Its scalar part vanishes (the normalization `V(0) = 0`). -/
noncomputable def logNormalized (y : Alg m) : Alg m :=
  ∑ k ∈ Finset.range (4 * m + 2),
    ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) • ((scalarPart y)⁻¹ • y - 1) ^ (k + 1)

/-! ### Basic checks -/

theorem basis_empty : basis m ∅ = 1 := by
  rw [basis, ExteriorAlgebra.basis_apply]
  simp only [ExteriorAlgebra.ιMulti_family, Finset.card_empty]
  exact ExteriorAlgebra.ιMulti_zero_apply _

private theorem phi_lt_xi (a b : Fin m) (p q : Bool) : phiIdx a p < xiIdx b q := by
  have := a.isLt
  simp only [phiIdx, xiIdx, Fin.mk_lt_mk]
  split_ifs <;> omega

/-- The ordered monomial of a two-element set is the product in increasing order. -/
theorem basis_pair {i j : Fin (4 * m)} (h : i < j) : basis m {i, j} = gen i * gen j := by
  have hcard : ({i, j} : Finset (Fin (4 * m))).card = 2 := Finset.card_pair h.ne
  have hmono : StrictMono (![i, j] : Fin 2 → Fin (4 * m)) :=
    Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; simpa using h
  let f : Fin 2 ↪o Fin (4 * m) := OrderEmbedding.ofStrictMono _ hmono
  have hOrder : Finset.orderEmbOfFin ({i, j} : Finset (Fin (4 * m))) hcard = f :=
    (Finset.orderEmbOfFin_unique' hcard (f := f) (fun x => by
      fin_cases x <;> simp [f])).symm
  change (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra {i, j} = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (4 * m))) (n := 2) hcard,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ 2 (Pi.basisFun ℂ (Fin (4 * m)) ∘
    Finset.orderEmbOfFin ({i, j} : Finset (Fin (4 * m))) hcard) = _
  rw [hOrder, ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ, f, gen]

theorem partialWick_one (g : Fin m → ℂ) : partialWick g 1 = 1 := by
  rw [← basis_empty, partialWick, Module.Basis.constr_basis]
  have hc : XiPairClosed (∅ : Finset (Fin (4 * m))) := fun a => by simp
  rw [if_pos hc]
  simp [xiPairs]

theorem gen_anticomm (i j : Fin (4 * m)) : gen i * gen j = -(gen j * gen i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) _ _)

theorem xiIdx_inj {a b : Fin m} {p q : Bool} : xiIdx a p = xiIdx b q ↔ a = b ∧ p = q := by
  constructor
  · intro h
    simp only [xiIdx, Fin.ext_iff] at h
    rw [Fin.ext_iff]
    cases p <;> cases q <;> simp at h ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem phiIdx_inj {a b : Fin m} {p q : Bool} : phiIdx a p = phiIdx b q ↔ a = b ∧ p = q := by
  constructor
  · intro h
    simp only [phiIdx, Fin.ext_iff] at h
    rw [Fin.ext_iff]
    cases p <;> cases q <;> simp at h ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem xiIdx_false_lt_true (a : Fin m) : xiIdx a false < xiIdx a true := by
  simp [xiIdx, Fin.lt_def]

theorem phiIdx_false_lt_true (a : Fin m) : phiIdx a false < phiIdx a true := by
  simp [phiIdx, Fin.lt_def]

private theorem not_inPhiBlock_xi (a : Fin m) (p : Bool) : ¬ InPhiBlock (xiIdx a p) := by
  simp only [InPhiBlock, xiIdx]; split_ifs <;> omega

private theorem partialWick_pair_set_of_ne {g : Fin m → ℂ} {a b : Fin m} (hab : a ≠ b)
    (S : Finset (Fin (4 * m))) (hS : S = {xiIdx a false, xiIdx b true} ∨
      S = {xiIdx b true, xiIdx a false}) :
    partialWick g (basis m S) = 0 := by
  rw [partialWick, Module.Basis.constr_basis, ite_eq_right_iff]
  intro hc
  exfalso
  have h1 : xiIdx a false ∈ S := by rcases hS with rfl | rfl <;> simp
  have h2 : xiIdx a true ∉ S := by
    rcases hS with rfl | rfl <;> simp [xiIdx_inj, hab]
  exact h2 ((hc a).mp h1)

/-- The propagator of the partial integration: `∫ P_g(dξ) ξ^-_a ξ^+_b = δ_{ab} g_a`. -/
theorem partialWick_xi_pair (g : Fin m → ℂ) (a b : Fin m) :
    partialWick g (xi false a * xi true b) = (if a = b then g a else 0) • (1 : Alg m) := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, xi, xi, ← basis_pair (xiIdx_false_lt_true a), partialWick,
      Module.Basis.constr_basis]
    have hc : XiPairClosed ({xiIdx a false, xiIdx a true} : Finset (Fin (4 * m))) := by
      intro c
      simp only [Finset.mem_insert, Finset.mem_singleton, xiIdx_inj]
      by_cases hca : c = a <;> simp [hca]
    have hp : xiPairs ({xiIdx a false, xiIdx a true} : Finset (Fin (4 * m))) = {a} := by
      ext c
      simp only [xiPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, xiIdx_inj]
      simp
    have hf : ({xiIdx a false, xiIdx a true} : Finset (Fin (4 * m))).filter InPhiBlock = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> exact not_inPhiBlock_xi _ _
    rw [if_pos hc, hp, hf, basis_empty, Finset.prod_singleton]
  · rw [if_neg hab, zero_smul, xi, xi]
    rcases lt_or_gt_of_ne (show xiIdx a false ≠ xiIdx b true from fun h =>
        absurd (xiIdx_inj.mp h).2 (by simp)) with h | h
    · rw [← basis_pair h]
      exact partialWick_pair_set_of_ne hab _ (Or.inl rfl)
    · rw [gen_anticomm, ← basis_pair h, map_neg,
        partialWick_pair_set_of_ne hab _ (Or.inr rfl), neg_zero]

/-- The ordered pair monomial `φ^-_a φ^+_a`. -/
theorem phi_pair_eq_basis (a : Fin m) :
    phi false a * phi true a = basis m {phiIdx a false, phiIdx a true} :=
  (basis_pair (phiIdx_false_lt_true a)).symm

/-! ### Diagonal rescaling of generators and coefficient extraction -/

/-- The diagonal rescaling of the generators by `lam`. -/
noncomputable def diagGen (lam : Fin (4 * m) → ℂ) : Gen m →ₗ[ℂ] Gen m where
  toFun v i := lam i * v i
  map_add' v w := by funext i; simp [mul_add]
  map_smul' c v := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The algebra automorphism `gen i ↦ lam i • gen i`. -/
noncomputable def torus (lam : Fin (4 * m) → ℂ) : Alg m →ₐ[ℂ] Alg m :=
  ExteriorAlgebra.map (diagGen lam)

theorem torus_gen (lam : Fin (4 * m) → ℂ) (i : Fin (4 * m)) :
    torus lam (gen i) = lam i • gen i := by
  rw [torus, gen, ExteriorAlgebra.map_apply_ι, ← LinearMap.map_smul]
  congr 1
  funext k
  simp only [diagGen, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

theorem torus_basis (lam : Fin (4 * m) → ℂ) (S : Finset (Fin (4 * m))) :
    torus lam (basis m S) = (∏ i ∈ S, lam i) • basis m S := by
  change torus lam ((Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra S) =
    _ • (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra S
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (4 * m))) (n := S.card) rfl,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply, torus,
    ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti ℂ S.card (diagGen lam ∘ (Pi.basisFun ℂ (Fin (4 * m)) ∘
      S.orderEmbOfFin rfl)) =
    _ • ExteriorAlgebra.ιMulti ℂ S.card (Pi.basisFun ℂ (Fin (4 * m)) ∘ S.orderEmbOfFin rfl)
  have hf : (diagGen lam ∘ (Pi.basisFun ℂ (Fin (4 * m)) ∘ S.orderEmbOfFin rfl)) =
      fun k => lam (S.orderEmbOfFin rfl k) •
        (Pi.basisFun ℂ (Fin (4 * m)) ∘ S.orderEmbOfFin rfl) k := by
    funext k
    funext i
    simp only [Function.comp_apply, diagGen, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [hf, AlternatingMap.map_smul_univ]
  congr 1
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S rfl]
  rw [Finset.prod_image fun x _ y _ h => (S.orderEmbOfFin rfl).injective h]

/-- Coefficients are homogeneous under the diagonal rescaling. -/
theorem repr_torus (lam : Fin (4 * m) → ℂ) (y : Alg m) (T : Finset (Fin (4 * m))) :
    (basis m).repr (torus lam y) T = (∏ i ∈ T, lam i) * (basis m).repr y T := by
  let f : Alg m →ₗ[ℂ] ℂ := ((basis m).coord T).comp (torus lam).toLinearMap
  let g : Alg m →ₗ[ℂ] ℂ := (∏ i ∈ T, lam i) • (basis m).coord T
  have hfg : f = g := by
    refine (basis m).ext fun S => ?_
    simp only [f, g, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      torus_basis, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      LinearMap.smul_apply, smul_eq_mul, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have := LinearMap.congr_fun hfg y
  simpa [f, g] using this

/-- A coefficient vanishes when a rescaling killing the element fixes the monomial. -/
theorem repr_eq_zero_of_torus (lam : Fin (4 * m) → ℂ) {y : Alg m} {T : Finset (Fin (4 * m))}
    (hy : torus lam y = 0) (hT : ∏ i ∈ T, lam i ≠ 0) : (basis m).repr y T = 0 := by
  have h := repr_torus lam y T
  rw [hy, map_zero, Finsupp.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hT

/-- The rescaling that kills the generator `i` and fixes all others. -/
def killAt (i : Fin (4 * m)) : Fin (4 * m) → ℂ := fun k => if k = i then 0 else 1

theorem torus_killAt_gen (i : Fin (4 * m)) : torus (killAt i) (gen i) = 0 := by
  rw [torus_gen]; simp [killAt]

theorem prod_killAt_ne_zero {i : Fin (4 * m)} {T : Finset (Fin (4 * m))} (hi : i ∉ T) :
    ∏ k ∈ T, killAt i k ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have : k ≠ i := fun h => hi (h ▸ hk)
  simp [killAt, this]

/-- Products of generator pairs commute. -/
theorem gen_pair_comm (a b c d : Fin (4 * m)) :
    gen a * gen b * (gen c * gen d) = gen c * gen d * (gen a * gen b) := by
  have h1 := gen_anticomm b c
  have h2 := gen_anticomm a c
  have h3 := gen_anticomm b d
  have h4 := gen_anticomm a d
  calc gen a * gen b * (gen c * gen d) = gen a * (gen b * gen c) * gen d := by noncomm_ring
    _ = -(gen a * (gen c * gen b) * gen d) := by rw [h1]; noncomm_ring
    _ = -((gen a * gen c) * (gen b * gen d)) := by noncomm_ring
    _ = -((-(gen c * gen a)) * (-(gen d * gen b))) := by rw [h2, h3]
    _ = -(gen c * (gen a * gen d) * gen b) := by noncomm_ring
    _ = gen c * (gen d * gen a) * gen b := by rw [h4]; noncomm_ring
    _ = gen c * gen d * (gen a * gen b) := by noncomm_ring

/-- The ordered monomial of a four-element set is the increasing product. -/
theorem basis_quad {i j k l : Fin (4 * m)} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    basis m {i, j, k, l} = gen i * gen j * gen k * gen l := by
  have hcard : ({i, j, k, l} : Finset (Fin (4 * m))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hkl.ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hjk.ne, (hjk.trans hkl).ne⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hij.ne, (hij.trans hjk).ne, ((hij.trans hjk).trans hkl).ne⟩
  have hmono : StrictMono (![i, j, k, l] : Fin 4 → Fin (4 * m)) :=
    Fin.strictMono_iff_lt_succ.mpr fun x => by fin_cases x <;> simpa
  let f : Fin 4 ↪o Fin (4 * m) := OrderEmbedding.ofStrictMono _ hmono
  have hOrder : Finset.orderEmbOfFin ({i, j, k, l} : Finset (Fin (4 * m))) hcard = f :=
    (Finset.orderEmbOfFin_unique' hcard (f := f) (fun x => by
      fin_cases x <;> simp [f])).symm
  change (Pi.basisFun ℂ (Fin (4 * m))).ExteriorAlgebra {i, j, k, l} = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (4 * m))) (n := 4) hcard,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ 4 (Pi.basisFun ℂ (Fin (4 * m)) ∘
    Finset.orderEmbOfFin ({i, j, k, l} : Finset (Fin (4 * m))) hcard) = _
  rw [hOrder, ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ, f, gen, mul_assoc]

/-- `φ^+_a φ^-_a φ^+_b φ^-_b` is the ordered monomial on `{φ^∓_a, φ^∓_b}`, for `a ≠ b`. -/
theorem phi_quad_eq_basis {a b : Fin m} (hab : a ≠ b) :
    phi true a * phi false a * phi true b * phi false b =
      basis m {phiIdx a false, phiIdx a true, phiIdx b false, phiIdx b true} := by
  have hpa : phi true a * phi false a = -(phi false a * phi true a) := gen_anticomm _ _
  have hpb : phi true b * phi false b = -(phi false b * phi true b) := gen_anticomm _ _
  have hprod : phi true a * phi false a * phi true b * phi false b =
      phi false a * phi true a * (phi false b * phi true b) := by
    rw [mul_assoc (phi true a * phi false a), hpa, hpb]; noncomm_ring
  rw [hprod]
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := phiIdx_false_lt_true a
    have h2 : phiIdx a true < phiIdx b false := by
      simp only [phiIdx, Fin.lt_def] at h ⊢; simp; omega
    rw [basis_quad h1 h2 (phiIdx_false_lt_true b)]
    simp only [phi]; noncomm_ring
  · have h2 : phiIdx b true < phiIdx a false := by
      simp only [phiIdx, Fin.lt_def] at h ⊢; simp; omega
    have hset : ({phiIdx a false, phiIdx a true, phiIdx b false, phiIdx b true} :
        Finset (Fin (4 * m))) = {phiIdx b false, phiIdx b true, phiIdx a false, phiIdx a true} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset, basis_quad (phiIdx_false_lt_true b) h2 (phiIdx_false_lt_true a)]
    simp only [phi]
    rw [gen_pair_comm]
    noncomm_ring

/-! ### The trivial integration -/

theorem scalarPart_one : scalarPart (1 : Alg m) = 1 := by
  rw [← basis_empty, scalarPart, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem expTrunc_zero : expTrunc (0 : Alg m) = 1 := by
  unfold expTrunc
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; simp at h

theorem logNormalized_one : logNormalized (1 : Alg m) = 0 := by
  unfold logNormalized
  rw [scalarPart_one, inv_one, one_smul, sub_self]
  exact Finset.sum_eq_zero fun k _ => by simp

end TiltedIsing.Impl.Reference.TwoBlock
