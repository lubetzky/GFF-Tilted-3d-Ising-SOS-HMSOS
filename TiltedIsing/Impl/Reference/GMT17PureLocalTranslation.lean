-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGradientTuple
import Mathlib.Tactic

/-!
# Translation invariance of the first-step tuple cumulants and the rooted sum

Ingredient of clause (i) of the construction lemma at the first step: the
order-`n` readout term is `(t h²)ⁿ Σ_τ coord_T κ(τ)`, a sum over `n`-tuples `τ` of sample points
of the torus grid. For a readout coordinate `T` that is neutral (its leg phases cancel: the
two-point pairs `{φ̂^-_a, φ̂^+_a}` and the local quartic `{φ̂^∓_A, φ̂^∓_B}` at one mode), the summand
is invariant under a common grid translation of the tuple, so the sum over the first vertex
gives the factor `N²` and the remaining `r` vertices are summed with the root at a fixed sample
point (`sum_coord_tupleCumulant_eq_rooted`). This is the translation invariance used in the
rooted tree bounds of GMT17 §6.1 (A. Giuliani, V. Mastropietro, F. L. Toninelli,
arXiv:1406.7710) and in the infinite-volume limit of GMT20 App. B (arXiv:1904.07526).

The grid translation `j ↦ j + a` wraps around the torus; the fields are antiperiodic, so a wrapped
vertex changes the sign of its four legs and of every propagator ending at it. The formal
cumulant absorbs these signs (`formalCumulant_eq_map_sign`: the formal vertices are invariant
under a common sign of their four legs and four local probes), and what remains is the diagonal
phase map of the translation on the external modes, which fixes neutral coordinates.

## Statement

* `diagMap`, `map_diagMap_monomialBasis`, `coord_map_diagMap` (PROVEN): a diagonal generator map
 multiplies the ordered monomial of `U` by `Π_{i∈U} θ_i`.
* `formalCumulant_eq_map_sign` (PROVEN, premise `s_v⁴ = 1`): `formalCumulant r C =
 map (extSign r s) (formalCumulant r (s C s))`.
* `samplePoint_add`, `samplePhase_add`, `positionPropagator_add_period` (PROVEN): wrapping of
 the grid translation; antiperiodicity of the first-shell position propagator.
* `coord_probeTupleCumulant_shift` (PROVEN): `coord_T κ(τ + a) = coord_T κ(τ)` when
 `Π_{i∈T} θ_a(i) = 1`.
* `sum_coord_tupleCumulant_eq_rooted` (PROVEN): for such `T` (for every `a`), and any root `c`,
 `Σ_τ coord_T κ(τ) = N² Σ_{τ'} coord_T κ(cons c τ')`.
* `prod_modePhase_pairSet`, `prod_modePhase_quadSet` (PROVEN): the readout coordinates of
 `GMT17PureLocalBeta` are neutral.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-! ### Diagonal generator maps -/

/-- The diagonal map `e_i ↦ θ_i e_i` of the generator space. -/
noncomputable def diagMap {d : ℕ} (θ : Fin (2 * d) → ℂ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
  LinearMap.pi fun i => θ i • (LinearMap.proj i : GeneratorSpace d →ₗ[ℂ] ℂ)

theorem diagMap_apply {d : ℕ} (θ : Fin (2 * d) → ℂ) (x : GeneratorSpace d) (i : Fin (2 * d)) :
    diagMap θ x i = θ i * x i := by
  simp [diagMap]

theorem diagMap_single {d : ℕ} (θ : Fin (2 * d) → ℂ) (i : Fin (2 * d)) :
    diagMap θ (Pi.single i 1) = θ i • (Pi.single i 1 : GeneratorSpace d) := by
  ext j
  simp only [diagMap_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · simp

/-- A diagonal map scales each ordered monomial by the product of its weights (PROVEN). -/
theorem map_diagMap_monomialBasis {d : ℕ} (θ : Fin (2 * d) → ℂ) (U : Finset (Fin (2 * d))) :
    ExteriorAlgebra.map (diagMap θ) (monomialBasis d U) = (∏ i ∈ U, θ i) • monomialBasis d U := by
  rw [TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
  have h : (diagMap θ ∘ fun k => (Pi.single (U.orderEmbOfFin rfl k) 1 : GeneratorSpace d)) =
      fun k => θ (U.orderEmbOfFin rfl k) • (Pi.single (U.orderEmbOfFin rfl k) 1 : GeneratorSpace d) := by
    funext k
    exact diagMap_single θ _
  rw [h, AlternatingMap.map_smul_univ]
  congr 1
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ U rfl, Finset.prod_map]
  rfl

/-- **Coordinates under a diagonal map** (PROVEN). -/
theorem coord_map_diagMap {d : ℕ} (θ : Fin (2 * d) → ℂ) (X : Grassmann.Algebra d)
    (T : Finset (Fin (2 * d))) :
    (monomialBasis d).coord T (ExteriorAlgebra.map (diagMap θ) X) =
      (∏ i ∈ T, θ i) * (monomialBasis d).coord T X := by
  conv_lhs => rw [← (monomialBasis d).sum_repr X]
  rw [map_sum, map_sum, Finset.sum_eq_single T]
  · rw [map_smul, map_diagMap_monomialBasis, smul_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Module.Basis.coord_apply]
    ring
  · intro U _ hU
    rw [map_smul, map_diagMap_monomialBasis, smul_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hU, smul_zero]
  · simp

/-! ### Signs and half-integer phases -/

/-- The sign `(-1)^k` of an integer. -/
noncomputable def zsgn (k : ℤ) : ℂ := (-1 : ℂ) ^ k

theorem zsgn_add (a b : ℤ) : zsgn (a + b) = zsgn a * zsgn b :=
  zpow_add₀ (by norm_num) a b

theorem zsgn_neg (a : ℤ) : zsgn (-a) = zsgn a := by
  unfold zsgn
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

theorem zsgn_mul_self (a : ℤ) : zsgn a * zsgn a = 1 := by
  rw [← zsgn_add, ← two_mul]
  unfold zsgn
  rw [zpow_mul]
  norm_num

theorem zsgn_sub (a b : ℤ) : zsgn (a - b) = zsgn a * zsgn b := by
  rw [sub_eq_add_neg, zsgn_add, zsgn_neg]

/-- `exp(2πi(n+½)k) = (-1)^k` for integers `n, k`. -/
theorem exp_halfInt (n k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) + 1 / 2) * k)) = zsgn k := by
  have h : 2 * Real.pi * Complex.I * (((n : ℂ) + 1 / 2) * k) =
      ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (k : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]
  rfl

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### Sign naturality of the formal cumulant -/

/-- The diagonal sign matrix of the local probes: the sign of the owning vertex. -/
noncomputable def locSign (r : ℕ) (s : Fin (r + 1) → ℂ) : Fin (locDim r) → Fin (locDim r) → ℂ :=
  fun p a => if a = p then s ((locEquiv r).symm p).1 else 0

/-- The diagonal sign of the formal legs: the sign of the owning vertex. -/
noncomputable def extSign (r : ℕ) (s : Fin (r + 1) → ℂ) :
    GeneratorSpace (2 * (r + 1)) →ₗ[ℂ] GeneratorSpace (2 * (r + 1)) :=
  diagMap fun x => s (quarticOwner r (occOf r x))

theorem locSign_black (r : ℕ) (s : Fin (r + 1) → ℂ) (p : Fin (locDim r)) :
    firstStepGaussianLinearGeneratorMap (locSign r s) (locSign r s) (blackVector p) =
      s ((locEquiv r).symm p).1 • blackVector p := by
  rw [firstStepGaussianLinearGeneratorMap_black]
  simp [locSign, ite_smul]

theorem locSign_white (r : ℕ) (s : Fin (r + 1) → ℂ) (p : Fin (locDim r)) :
    firstStepGaussianLinearGeneratorMap (locSign r s) (locSign r s) (whiteVector p) =
      s ((locEquiv r).symm p).1 • whiteVector p := by
  rw [firstStepGaussianLinearGeneratorMap_white]
  simp [locSign, ite_smul]

theorem locEquiv_symm_locLabel (r : ℕ) (o : Fin (4 * (r + 1))) :
    ((locEquiv r).symm (locLabel r o)).1 = quarticOwner r o := by
  simp [locLabel]

private theorem list_prod_ofFn_smul {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) :
    ∀ (n : ℕ) (f : Fin n → A), (List.ofFn fun k => c • f k).prod = c ^ n • (List.ofFn f).prod
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      list_prod_ofFn_smul c n (fun k => f k.succ), smul_mul_smul_comm, pow_succ']

/-- **The formal vertices are invariant under a vertex sign** (PROVEN, premise `s_v⁴ = 1`). -/
theorem map_formalVertex_sign (r : ℕ) (s : Fin (r + 1) → ℂ) (hs : ∀ v, s v ^ 4 = 1)
    (i : Fin (r + 1)) :
    ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap (locSign r s) (locSign r s)).prodMap
      (extSign r s)) (formalVertex r i) = formalVertex r i := by
  rw [formalVertex, GaussianOccurrenceFamily.map_insertion]
  set v := (firstTreeOriginalFastVectors tupleColour (locLabel r) (locLabel r) +
    fun o => ((0 : GeneratorSpace (locDim r)),
      (Pi.single (occIdx r o) 1 : GeneratorSpace (2 * (r + 1))))) with hv
  have hG : ∀ o, ((firstStepGaussianLinearGeneratorMap (locSign r s) (locSign r s)).prodMap
      (extSign r s)) (v o) = s (quarticOwner r o) • v o := by
    intro o
    simp only [hv, Pi.add_apply, firstTreeOriginalFastVectors, Prod.mk_add_mk, add_zero,
      zero_add, LinearMap.prodMap_apply, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · by_cases hc : tupleColour o = true
      · simp only [hc, ite_true, locSign_black, locEquiv_symm_locLabel]
      · simp only [hc, Bool.false_eq_true, ite_false, locSign_white, locEquiv_symm_locLabel]
    · simp only [extSign, diagMap_single, occOf_occIdx]
  simp only [GaussianOccurrenceFamily.insertion, quarticFamily_words, List.map_ofFn]
  have hfun : ((fun j => ExteriorAlgebra.ι ℂ
      (((firstStepGaussianLinearGeneratorMap (locSign r s) (locSign r s)).prodMap
        (extSign r s) ∘ v) j)) ∘ quarticOcc r i) =
      fun ℓ => s i • ExteriorAlgebra.ι ℂ (v (quarticOcc r i ℓ)) := by
    funext ℓ
    simp only [Function.comp_apply, hG, quarticOwner_occ, map_smul]
  rw [hfun, list_prod_ofFn_smul, hs, one_smul]
  rfl

/-- **Sign naturality of the formal cumulant** (PROVEN, premise `s_v⁴ = 1`). -/
theorem formalCumulant_eq_map_sign (r : ℕ) (s : Fin (r + 1) → ℂ) (hs : ∀ v, s v ^ 4 = 1)
    (C : Matrix (Fin (locDim r)) (Fin (locDim r)) ℂ) :
    formalCumulant r C = ExteriorAlgebra.map (extSign r s) (formalCumulant r
      (Matrix.of fun p p' => s ((locEquiv r).symm p).1 * C p p' * s ((locEquiv r).symm p').1)) := by
  set F : GeneratorSpace (locDim r) →ₗ[ℂ] GeneratorSpace (locDim r) :=
    firstStepGaussianLinearGeneratorMap (locSign r s) (locSign r s)
  set M := extSign r s
  have hsplit : (F.prodMap M) = (F.prodMap
      (LinearMap.id : GeneratorSpace (2 * (r + 1)) →ₗ[ℂ] _)).comp
      ((LinearMap.id : GeneratorSpace (locDim r) →ₗ[ℂ] _).prodMap M) := by
    apply LinearMap.ext; intro x; simp
  have hv : formalVertex r = fun i => ExteriorAlgebra.map
      (F.prodMap (LinearMap.id : GeneratorSpace (2 * (r + 1)) →ₗ[ℂ] _))
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace (locDim r) →ₗ[ℂ] _).prodMap M)
        (formalVertex r i)) := by
    funext i
    conv_lhs => rw [← map_formalVertex_sign r s hs i]
    rw [hsplit, ← ExteriorAlgebra.map_comp_map]
    rfl
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, locSign r s i a * C a b * locSign r s j b) =
      Matrix.of fun p p' => s ((locEquiv r).symm p).1 * C p p' * s ((locEquiv r).symm p').1 := by
    ext p p'
    simp [locSign, ite_mul, mul_ite]
  conv_lhs => rw [formalCumulant, hv]
  rw [referenceUV_covarianceCumulant_linear, hC, gaussianCovarianceJointCumulant_map_external]
  rfl

/-! ### The grid translation -/

/-- The wrap number of `j + a` in `ℤ/Nℤ`. -/
def wrapNum {N : ℕ} (j a : Fin N) : ℤ := if N ≤ j.val + a.val then 1 else 0

theorem val_add_eq {N : ℕ} (j a : Fin N) :
    (((j + a : Fin N) : ℕ) : ℤ) = (j : ℕ) + (a : ℕ) - N * wrapNum j a := by
  rw [Fin.val_add]
  have hj := j.isLt
  have ha := a.isLt
  unfold wrapNum
  split_ifs with h
  · have : (j.val + a.val) % N = j.val + a.val - N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    ring

/-- The sign of the wrapped translation of one sample point. -/
noncomputable def wrapSign {N : ℕ} (j a : Fin N × Fin N) : ℂ :=
  zsgn (wrapNum j.1 a.1) * zsgn (wrapNum j.2 a.2)

theorem wrapSign_mul_self {N : ℕ} (j a : Fin N × Fin N) : wrapSign j a * wrapSign j a = 1 := by
  unfold wrapSign
  calc zsgn (wrapNum j.1 a.1) * zsgn (wrapNum j.2 a.2) * (zsgn (wrapNum j.1 a.1) *
        zsgn (wrapNum j.2 a.2)) =
      (zsgn (wrapNum j.1 a.1) * zsgn (wrapNum j.1 a.1)) *
        (zsgn (wrapNum j.2 a.2) * zsgn (wrapNum j.2 a.2)) := by ring
    _ = 1 := by rw [zsgn_mul_self, zsgn_mul_self, one_mul]

theorem wrapSign_pow_four {N : ℕ} (j a : Fin N × Fin N) : wrapSign j a ^ 4 = 1 := by
  rw [show wrapSign j a ^ 4 = (wrapSign j a * wrapSign j a) * (wrapSign j a * wrapSign j a) by
    ring, wrapSign_mul_self, one_mul]

theorem samplePoint_add {L : ℝ} {N : ℕ} (hN : 0 < N) (j a : Fin N × Fin N) :
    samplePoint L N (j + a) = samplePoint L N j + samplePoint L N a -
      (L * (wrapNum j.1 a.1 : ℝ), L * (wrapNum j.2 a.2 : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e1 : ((((j + a).1 : Fin N) : ℕ) : ℝ) = (j.1 : ℕ) + (a.1 : ℕ) - N * wrapNum j.1 a.1 := by
    exact_mod_cast val_add_eq j.1 a.1
  have e2 : ((((j + a).2 : Fin N) : ℕ) : ℝ) = (j.2 : ℕ) + (a.2 : ℕ) - N * wrapNum j.2 a.2 := by
    exact_mod_cast val_add_eq j.2 a.2
  simp only [samplePoint, Prod.mk_add_mk, Prod.mk_sub_mk, e1, e2]
  refine Prod.ext ?_ ?_ <;> field_simp

theorem samplePhase_add {N : ℕ} (hN : 0 < N) (n : ℤ × ℤ) (j a : Fin N × Fin N) :
    samplePhase N n (j + a) = samplePhase N n j * samplePhase N n a * wrapSign j a := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((((j + a).1 : Fin N) : ℕ) : ℂ) = (j.1 : ℕ) + (a.1 : ℕ) - N * wrapNum j.1 a.1 := by
    exact_mod_cast val_add_eq j.1 a.1
  have e2 : ((((j + a).2 : Fin N) : ℕ) : ℂ) = (j.2 : ℕ) + (a.2 : ℕ) - N * wrapNum j.2 a.2 := by
    exact_mod_cast val_add_eq j.2 a.2
  have h1 := exp_halfInt n.1 (-wrapNum j.1 a.1)
  have h2 := exp_halfInt n.2 (-wrapNum j.2 a.2)
  rw [zsgn_neg] at h1 h2
  unfold samplePhase wrapSign
  rw [← h1, ← h2]
  simp only [← Complex.exp_add]
  congr 1
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- Antiperiodicity of the first-shell position propagator (PROVEN). -/
theorem positionPropagator_add_period {L : ℝ} (hL : L ≠ 0) (j : ℕ) (z : ℂ) (w : ℤˣ)
    (x : ℝ × ℝ) (k : ℤ × ℤ) :
    P.positionPropagator c0 L j z w (x + (L * (k.1 : ℝ), L * (k.2 : ℝ))) =
      zsgn k.1 * zsgn k.2 * P.positionPropagator c0 L j z w x := by
  unfold positionPropagator
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := exp_halfInt n.1 k.1
  have h2 := exp_halfInt n.2 k.2
  have hexp : Complex.exp (Complex.I * (momentumPairing (adaptedMode L n)
      (x + (L * (k.1 : ℝ), L * (k.2 : ℝ))) : ℂ)) =
      zsgn k.1 * zsgn k.2 * Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ)) := by
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    rw [← h1, ← h2]
    simp only [← Complex.exp_add]
    congr 1
    simp only [momentumPairing, adaptedMode, Prod.fst_add, Prod.snd_add]
    push_cast
    field_simp
    ring
  rw [hexp]
  ring

/-! ### The phase map of a translation -/

theorem legIndex_surjective {L : ℝ} (i : Fin (2 * irDim c0 L)) :
    ∃ (p : Bool) (w : ℤˣ) (n : {n // n ∈ irModes c0 L}), legIndex c0 p w n = i := by
  set q := (irEquiv c0 L).symm ⟨i.val / 2, by omega⟩
  refine ⟨decide (i.val % 2 = 1), q.2, q.1, Fin.ext ?_⟩
  rw [legIndex_val]
  have hq : (irEquiv c0 L (q.1, q.2)).val = i.val / 2 := by
    simp [q]
  rw [hq]
  by_cases h : i.val % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

/-- The phase of the external generator `i` under the translation by the sample point `a`:
`e^{± i p_n·x_a}` for `φ̂^±_{n,ω}`. -/
noncomputable def translationModePhase (L : ℝ) (N : ℕ) (a : Fin N × Fin N) (i : Fin (2 * irDim c0 L)) : ℂ :=
  let q := (irEquiv c0 L).symm ⟨i.val / 2, by omega⟩
  if i.val % 2 = 1 then samplePhase N q.1.1 a else (samplePhase N q.1.1 a)⁻¹

theorem modePhase_legIndex {L : ℝ} (N : ℕ) (a : Fin N × Fin N) (p : Bool) (w : ℤˣ)
    (n : {n // n ∈ irModes c0 L}) :
    translationModePhase c0 L N a (legIndex c0 p w n) =
      if p then samplePhase N n.1 a else (samplePhase N n.1 a)⁻¹ := by
  unfold translationModePhase
  have h2 : (legIndex c0 p w n).val / 2 = (irEquiv c0 L (n, w)).val := by
    rw [legIndex_val]; split_ifs <;> omega
  have hq : (irEquiv c0 L).symm ⟨(legIndex c0 p w n).val / 2, by omega⟩ = (n, w) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext h2
  simp only [hq]
  cases p
  · have : ¬ (legIndex c0 false w n).val % 2 = 1 := by rw [legIndex_val]; simp
    simp [this]
  · have : (legIndex c0 true w n).val % 2 = 1 := by rw [legIndex_val]; simp
    simp [this]

/-- **Translation of a leg** (PROVEN). -/
theorem legExternal_add {L : ℝ} {N : ℕ} (hN : 0 < N) (ℓ : Fin 4) (j a : Fin N × Fin N) :
    legExternal c0 L N ℓ (j + a) =
      wrapSign j a • diagMap (translationModePhase c0 L N a) (legExternal c0 L N ℓ j) := by
  ext i
  obtain ⟨p, w, n, rfl⟩ := legIndex_surjective c0 i
  rw [Pi.smul_apply, diagMap_apply, legExternal_apply_legIndex, legExternal_apply_legIndex,
    modePhase_legIndex, smul_eq_mul]
  by_cases h : legPlus ℓ = p ∧ legChir ℓ = w
  · rw [ite_eq_left h, ite_eq_left h]
    cases p
    · simp only [probeCoeff, Bool.false_eq_true, ite_false, samplePhase_add hN, mul_inv]
      have hs : (wrapSign j a)⁻¹ = wrapSign j a :=
        inv_eq_of_mul_eq_one_right (wrapSign_mul_self j a)
      rw [hs]
      ring
    · simp only [probeCoeff, ite_true, samplePhase_add hN]
      ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

/-- The vertex signs of the translation of a tuple. -/
noncomputable def tupleWrapSign {N r : ℕ} (τ : Fin (r + 1) → Fin N × Fin N) (a : Fin N × Fin N)
    (v : Fin (r + 1)) : ℂ :=
  wrapSign (τ v) a

/-- **Translation of the external map of a tuple** (PROVEN). -/
theorem tupleExternalMap_add {L : ℝ} {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ : Fin (r + 1) → Fin N × Fin N) (a : Fin N × Fin N) :
    tupleExternalMap c0 L N r (fun i => τ i + a) =
      (diagMap (translationModePhase c0 L N a)).comp ((tupleExternalMap c0 L N r τ).comp
        (extSign r (tupleWrapSign τ a))) := by
  refine (Pi.basisFun ℂ (Fin (2 * (2 * (r + 1))))).ext fun x => ?_
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    tupleExternalMap_apply_single, extSign, diagMap_single, map_smul,
    tupleExternalMap_apply_single, legExternal_add c0 hN, map_smul]
  rfl

/-- **Translation of the local covariance of a tuple** (PROVEN). -/
theorem localCovariance_add {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ : Fin (r + 1) → Fin N × Fin N) (a : Fin N × Fin N) :
    P.localCovariance c0 L N r (fun i => τ i + a) =
      Matrix.of fun p p' => tupleWrapSign τ a ((locEquiv r).symm p).1 *
        P.localCovariance c0 L N r τ p p' * tupleWrapSign τ a ((locEquiv r).symm p').1 := by
  ext p p'
  simp only [localCovariance, probeCovariance, locGlobal, Equiv.symm_apply_apply, Matrix.of_apply]
  split_ifs with hω
  · set u := (τ ((locEquiv r).symm p).1)
    set u' := (τ ((locEquiv r).symm p').1)
    have hd : samplePoint L N (u' + a) - samplePoint L N (u + a) =
        (samplePoint L N u' - samplePoint L N u) +
          (L * ((wrapNum u.1 a.1 - wrapNum u'.1 a.1 : ℤ) : ℝ),
            L * ((wrapNum u.2 a.2 - wrapNum u'.2 a.2 : ℤ) : ℝ)) := by
      rw [samplePoint_add hN, samplePoint_add hN]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    rw [hd, P.positionPropagator_add_period c0 hL 0 0 _ _
      ((wrapNum u.1 a.1 - wrapNum u'.1 a.1), (wrapNum u.2 a.2 - wrapNum u'.2 a.2)),
      zsgn_sub, zsgn_sub]
    simp only [tupleWrapSign, wrapSign]
    ring
  · simp

/-- **Translation invariance of neutral tuple coordinates** (PROVEN). -/
theorem coord_probeTupleCumulant_add {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ : Fin (r + 1) → Fin N × Fin N) (a : Fin N × Fin N) (T : Finset (Fin (2 * irDim c0 L)))
    (hT : ∏ i ∈ T, translationModePhase c0 L N a i = 1) :
    (monomialBasis _).coord T (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
        (fun i => probeVertex c0 L N (τ i + a))) =
      (monomialBasis _).coord T (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
        (fun i => probeVertex c0 L N (τ i))) := by
  rw [P.probeTupleCumulant_eq_formal c0 L N r (fun i => τ i + a),
    P.probeTupleCumulant_eq_formal c0 L N r τ, P.localCovariance_add c0 hL hN r τ a,
    tupleExternalMap_add c0 hN r τ a,
    formalCumulant_eq_map_sign r (tupleWrapSign τ a) (fun v => wrapSign_pow_four _ _)
      (P.localCovariance c0 L N r τ),
    ← ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_comp_map]
  change (monomialBasis _).coord T (ExteriorAlgebra.map (diagMap (translationModePhase c0 L N a))
    (ExteriorAlgebra.map (tupleExternalMap c0 L N r τ) (ExteriorAlgebra.map
      (extSign r (tupleWrapSign τ a)) _))) = _
  rw [coord_map_diagMap, hT, one_mul]

/-- **The rooted tuple sum** (PROVEN): for a coordinate that is neutral under every grid
translation, the sum over all tuples is `N²` times the sum with the first vertex at `c`. -/
theorem sum_coord_tupleCumulant_eq_rooted {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (T : Finset (Fin (2 * irDim c0 L))) (hT : ∀ a, ∏ i ∈ T, translationModePhase c0 L N a i = 1)
    (c : Fin N × Fin N) :
    ∑ τ : Fin (r + 1) → Fin N × Fin N, (monomialBasis _).coord T
        (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
          (fun i => probeVertex c0 L N (τ i))) =
      ((N : ℂ) ^ 2) * ∑ τ' : Fin r → Fin N × Fin N, (monomialBasis _).coord T
        (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
          (fun i => probeVertex c0 L N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) i))) := by
  have : NeZero N := ⟨hN.ne'⟩
  set F : (Fin (r + 1) → Fin N × Fin N) → ℂ := fun τ => (monomialBasis _).coord T
    (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
      (fun i => probeVertex c0 L N (τ i))) with hF
  have hshift : ∀ x : Fin N × Fin N, ∀ τ' : Fin r → Fin N × Fin N,
      F (Fin.cons x τ') = F (Fin.cons c (fun k => τ' k + (c - x))) := by
    intro x τ'
    have hc : (Fin.cons c (fun k => τ' k + (c - x)) : Fin (r + 1) → Fin N × Fin N) =
        fun i => (Fin.cons x τ' : Fin (r + 1) → Fin N × Fin N) i + (c - x) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · simp
    rw [hc, hF]
    exact (P.coord_probeTupleCumulant_add c0 hL hN r _ (c - x) T (hT _)).symm
  have hrow : ∀ x : Fin N × Fin N, ∑ τ' : Fin r → Fin N × Fin N, F (Fin.cons x τ') =
      ∑ τ' : Fin r → Fin N × Fin N, F (Fin.cons c τ') := by
    intro x
    simp only [hshift x]
    exact Fintype.sum_equiv (Equiv.addRight (fun _ : Fin r => c - x)) _ _ (fun τ' => rfl)
  have hsplit : ∑ τ : Fin (r + 1) → Fin N × Fin N, F τ =
      ∑ x : Fin N × Fin N, ∑ τ' : Fin r → Fin N × Fin N, F (Fin.cons x τ') := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin N × Fin N) _ _ (fun p => rfl)).symm
  change ∑ τ, F τ = _
  rw [hsplit, Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The readout coordinates are neutral -/

theorem phiIdx'_eq_legIndex {L : ℝ} (n : {n // n ∈ irModes c0 L}) (w : ℤˣ) (p : Bool) :
    phiIdx' (irEquiv c0 L (n, w)) p = legIndex c0 p w n := Fin.ext rfl

theorem samplePhase_ne_zero (N : ℕ) (n : ℤ × ℤ) (a : Fin N × Fin N) : samplePhase N n a ≠ 0 :=
  Complex.exp_ne_zero _

/-- The two-point readout coordinates are neutral (PROVEN). -/
theorem prod_modePhase_pairSet {L : ℝ} (N : ℕ) (a : Fin N × Fin N)
    (n : {n // n ∈ irModes c0 L}) (w : ℤˣ) :
    ∏ i ∈ pairSet (irEquiv c0 L (n, w)), translationModePhase c0 L N a i = 1 := by
  have hne : phiIdx' (irEquiv c0 L (n, w)) false ≠
      phiIdx' (irEquiv c0 L (n, w)) true := by
    intro h; have := congrArg Fin.val h; simp [phiIdx'] at this
  rw [pairSet, Finset.prod_pair hne, phiIdx'_eq_legIndex, phiIdx'_eq_legIndex,
    modePhase_legIndex, modePhase_legIndex]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  exact inv_mul_cancel₀ (samplePhase_ne_zero N _ a)

/-- The quartic readout coordinate is neutral (PROVEN). -/
theorem prod_modePhase_quadSet {L : ℝ} (N : ℕ) (a : Fin N × Fin N)
    (n : {n // n ∈ irModes c0 L}) :
    ∏ i ∈ quadSet (irEquiv c0 L (n, 1)) (irEquiv c0 L (n, -1)),
      translationModePhase c0 L N a i = 1 := by
  have hAB : irEquiv c0 L (n, 1) ≠ irEquiv c0 L (n, -1) := by
    intro h
    have h1 := congrArg (fun x => ((x.2 : ℤˣ) : ℤ)) ((irEquiv c0 L).injective h)
    norm_num at h1
  have hsplit : quadSet (irEquiv c0 L (n, 1)) (irEquiv c0 L (n, -1)) =
      pairSet (irEquiv c0 L (n, 1)) ∪ pairSet (irEquiv c0 L (n, -1)) := by
    ext x
    simp only [quadSet, pairSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hdisj : Disjoint (pairSet (irEquiv c0 L (n, 1)))
      (pairSet (irEquiv c0 L (n, -1))) := by
    have hv : (irEquiv c0 L (n, 1)).val ≠ (irEquiv c0 L (n, -1)).val :=
      fun h => hAB (Fin.ext h)
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;>
      · have := congrArg Fin.val h; simp [phiIdx'] at this; omega
  rw [hsplit, Finset.prod_union hdisj, prod_modePhase_pairSet, prod_modePhase_pairSet, one_mul]

end GMT20Parameters

end TiltedIsing.Impl.Reference
