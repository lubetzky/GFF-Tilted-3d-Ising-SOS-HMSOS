-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelWick
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# GMT20 §4: interaction, generating functional and connected insertions

GMT20 = A. Giuliani, V. Mastropietro, F. L. Toninelli, *Non-integrable dimers: universal
fluctuations of tilted height profiles*, 2020, arXiv:1904.07526, §4, Eqs. (4.9)–(4.12), (4.15);
the potential is the normalized Gaussian chosen in §5.7.2 [`sec:height-covariance`]
("a normalized radial Gaussian potential `v` in canonical coordinates").

Project closure: Mathlib, the neutral Grassmann primitives, and the two preceding
`Reference/GMT20FiniteModel*` files.

## The potential and the torus

* Source: GMT20 (4.11)–(4.12): `v(x) = v₀(Mᵀx)`, `v₀` smooth, rotationally invariant,
 exponentially decaying, `∫ v₀ = ∫ v = 1`; `Λ = (Mᵀ)⁻¹ 𝕋_L`, `𝕋_L = ℝ²/(Lℤ²)`.
* Lean: `gaussianPotential y = π⁻¹ e^{-|y|²}`, `adaptedPotential P x = v₀(Mᵀx)`,
 `periodizedPotential P L x = Σ_{m∈ℤ²} v(x + (Mᵀ)⁻¹(L m))` (the potential `v(x - y)` on `Λ`);
 `torusIntegral P L f = ∫_{[0,L]²} f((Mᵀ)⁻¹u) du`, the Lebesgue integral over the fundamental
 parallelogram `(Mᵀ)⁻¹[0,L]²` (the Jacobian `|det (Mᵀ)⁻¹| = 1`).
* Proved: `integral_gaussianPotential` (`∫ v₀ = 1`), `gaussianPotential_radial`.

## The interaction, GMT20 (4.11)

* Lean: `interactionOf P L N lam Φ = (lam/2) Σ_ω ∫_Λ dx ∫_Λ dy v_L(x-y) Φ^+_{x,ω}Φ^-_{x,ω}Φ^+_{y,-ω}Φ^-_{y,-ω}`
 for a field `Φ` given at every position; the Grassmann-valued integral is taken coefficientwise
 in the ordered monomial basis (`algTorusIntegral₂`). `interaction = interactionOf (field)` is
 `V(ψ)` and `scaledInteraction` is `V(√Z ψ)` of (4.9), literally with every field multiplied by
 `√Z`; `scaledInteraction_eq` proves `V(√Zψ) = Z² V(ψ)`.
* The bare coupling `lam = λ_∞ ∈ ℝ` is an argument, not a parameter of the record.

## The generating functional and connected insertions, GMT20 (4.9), (4.15)

* Lean: `boltzmann = exp V(√Zψ)` (exact finite exponential of an even scalar-free element);
 `partitionValue = ∫ P(dψ) e^{V(√Zψ)}`; `partitionFunction lam J` is (4.9) with real sources
 `J^{(j)}_{x,ω}` and `φ = 0`; `expectation lam A = ∫P e^{V(√Zψ)} A / partitionValue`.
* `densityCorrelation lam j ω ω' x y = ⟨ρ^{(j)}_{x,ω} ρ^{(j)}_{y,ω'}⟩ - ⟨ρ^{(j)}_{x,ω}⟩⟨ρ^{(j)}_{y,ω'}⟩`
 is `S^{(j,j;L,N)}_{R,ω,ω'}(x,y)`; `twoPoint lam ω x y = Z² ⟨ψ^-_{x,ω} ψ^+_{y,ω}⟩` is
 `G^{(2;L,N)}_{R,ω}(x,y)`; `vertex lam ω' ω x y z = Z²(⟨ρ^{(1)}_{x,ω'} ψ^-_{y,ω}ψ^+_{z,ω}⟩ -
 ⟨ρ^{(1)}_{x,ω'}⟩⟨ψ^-_{y,ω}ψ^+_{z,ω}⟩)` is `G^{(2,1;L,N)}_{R,ω',ω}(x,y,z)`. These are the
 derivatives of `𝒲_{L,N} = log(partition function)` in (4.15) at `J = φ = 0`, written without a
 logarithm: the first Grassmann derivatives vanish at `φ = 0`, so only the displayed
 disconnected subtractions occur; the factor `Z²` and the order `ψ^-ψ^+` come from the source
 term `Z(ψ, φ)` with left derivatives, `∂_{φ^-_{y}} ∂_{φ^+_{x}}` applied right to left.
* Domain: the formulas divide by `partitionValue`; they are the source's objects exactly on
 `partitionValue ≠ 0` (`PartitionNonzero`). A limit statement on these objects must include
 eventual membership in that domain (first in `N`, for large `L`).

## Recorded conventions, to travel with inputs (b), (c)

The model is faithful to GMT20 (4.1)–(4.15) as printed. The following conventions
and unproved well-posedness facts must be recorded in the statement of every input built on this file.

* C1 (periodized potential). GMT20 (4.11) writes `v(x - y)` for `x, y ∈ Λ` without saying how it
 is read on the torus. Here it is the periodization `Σ_{m∈ℤ²} v(x - y + (Mᵀ)⁻¹ L m)`
 (`periodizedPotential`), as ruled; the `tsum` is not junk for `L ≠ 0`
 (`summable_periodizedPotential`).
* C2 (no Grassmann sources). The Grassmann sources `φ` and the term `Z(ψ, φ)` of (4.9) are NOT
 implemented: `partitionFunction lam J` is (4.9) at `φ = 0`, with real density sources `J`.
 `twoPoint` and `vertex` encode the `φ`-derivatives through the formula of C4, not through
 source generators.
* C3 (division by the partition value). `expectation`, `densityCorrelation`, `twoPoint`, `vertex`
 divide by `partitionValue`, and Lean's `x / 0 = 0` makes them total. `PartitionNonzero` is a
 bare `Prop` used by no definition: nothing here enforces it. Every statement about these
 objects must carry (eventual) `PartitionNonzero` — first in `N`, then for large `L`.
* C4 (normalization of the fermionic insertions). `twoPoint = Z²⟨ψ^-_{x,ω}ψ^+_{y,ω}⟩` and
 `vertex = Z²⟨ρ^{(1)}_{x,ω'}; ψ^-_{y,ω}ψ^+_{z,ω}⟩`, from the source term `Z(ψ^+φ^- + φ^+ψ^-)`
 with left derivatives applied right to left (a hand computation, HEURISTIC; GMT20 does not
 state its derivative convention, which fixes the overall sign). At `λ = 0`,
 `twoPoint = Z g`, where `g` is (4.8). Neither object enters input (a).
* W1 (unproved). Integrability of the integrands of `algTorusIntegral`, `algTorusIntegral₂` is
 not proved; a non-integrable integrand would silently give `0`. (Heuristically it holds:
 finite trigonometric polynomials times a locally uniformly convergent Gaussian sum on a
 compact set.)
* W2 (unproved). The identity of `densityCorrelation` with the second logarithmic derivative of
 `partitionFunction` in the sources `J` is not compiled.
* W3. For `L ≤ 0` the objects are junk (`adaptedMode 0 n = 0`, zero covariance); consumers must
 restrict to `0 < L`, which a limit along `atTop` does automatically.
-/

@[expose] public section

open TiltedIsing.Impl.Grassmann MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

/-! ### The potential -/

/-- The normalized Gaussian `v₀(y) = π⁻¹ e^{-|y|²}` (manuscript §5.7.2 [`sec:height-covariance`]). -/
noncomputable def gaussianPotential (y : ℝ × ℝ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-(y.1 ^ 2 + y.2 ^ 2))

/-- `v₀` is rotationally invariant: it depends only on `|y|`. -/
theorem gaussianPotential_radial (y : ℝ × ℝ) :
    gaussianPotential y = Real.pi⁻¹ * Real.exp (-(GMT20Parameters.planeNorm y) ^ 2) := by
  unfold gaussianPotential GMT20Parameters.planeNorm
  rw [Real.sq_sqrt (by positivity)]

/-- GMT20 (4.12): `∫_{ℝ²} v₀ = 1`. -/
theorem integral_gaussianPotential : ∫ y : ℝ × ℝ, gaussianPotential y = 1 := by
  have h1 : ∀ y : ℝ × ℝ, gaussianPotential y =
      (Real.pi⁻¹ * Real.exp (-1 * y.1 ^ 2)) * Real.exp (-1 * y.2 ^ 2) := by
    intro y
    unfold gaussianPotential
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [h1]
  rw [Measure.volume_eq_prod]
  rw [integral_prod_mul (μ := volume) (ν := volume)
    (fun a : ℝ => Real.pi⁻¹ * Real.exp (-1 * a ^ 2)) (fun b : ℝ => Real.exp (-1 * b ^ 2)),
    integral_const_mul, integral_gaussian]
  have hpi := Real.pi_pos
  rw [div_one, mul_assoc, Real.mul_self_sqrt hpi.le]
  exact inv_mul_cancel₀ hpi.ne'

/-- The finite exponential depends only on its argument. -/
theorem grassmannExp_congr {n : ℕ} {x y : Algebra n} (h : x = y) (hx : GrassmannEven x)
    (hx' : grassmannScalarPart n x = 0) (hy : GrassmannEven y)
    (hy' : grassmannScalarPart n y = 0) : grassmannExp x hx hx' = grassmannExp y hy hy' := by
  subst h; rfl

namespace GMT20Parameters

variable (P : GMT20Parameters) (L : ℝ) (N : ℤ)

/-- The adapted potential `v(x) = v₀(Mᵀx)` of (4.11). -/
noncomputable def adaptedPotential (x : ℝ × ℝ) : ℝ := gaussianPotential (P.chartTranspose x)

/-- The potential on `Λ = (Mᵀ)⁻¹𝕋_L`: `v_L(x) = Σ_{m ∈ ℤ²} v(x + (Mᵀ)⁻¹(L m))`. -/
noncomputable def periodizedPotential (x : ℝ × ℝ) : ℝ :=
  ∑' m : ℤ × ℤ, P.adaptedPotential (x + P.chartInvTranspose (L * m.1, L * m.2))

/-- Gaussian decay over `ℤ`: `Σ_n e^{-c n²}` converges for `c > 0`. -/
theorem summable_int_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hgeo : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeo
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- The shifted Gaussian `Σ_n e^{-(a + L n)²}` converges for `L ≠ 0`. -/
theorem summable_int_exp_neg_sq_shift (a : ℝ) {L : ℝ} (hL : L ≠ 0) :
    Summable (fun n : ℤ => Real.exp (-(a + L * n) ^ 2)) := by
  have hc : 0 < L ^ 2 / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_int_exp_neg_mul_sq hc).mul_left (Real.exp (a ^ 2)))
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (a + L * n / 2), sq_nonneg (L * n)]

theorem chartTranspose_add (x y : ℝ × ℝ) :
    P.chartTranspose (x + y) = P.chartTranspose x + P.chartTranspose y := by
  unfold chartTranspose
  ext <;> simp <;> ring

/-- The periodized potential is a convergent sum, `v_L(x) = Σ_m v₀(Mᵀx + L m)`. -/
theorem summable_periodizedPotential {L : ℝ} (hL : L ≠ 0) (x : ℝ × ℝ) :
    Summable (fun m : ℤ × ℤ =>
      P.adaptedPotential (x + P.chartInvTranspose (L * m.1, L * m.2))) := by
  have hrw : (fun m : ℤ × ℤ => P.adaptedPotential (x + P.chartInvTranspose (L * m.1, L * m.2))) =
      fun m : ℤ × ℤ => (Real.pi⁻¹ * Real.exp (-((P.chartTranspose x).1 + L * m.1) ^ 2)) *
        Real.exp (-((P.chartTranspose x).2 + L * m.2) ^ 2) := by
    funext m
    unfold adaptedPotential gaussianPotential
    rw [chartTranspose_add, chartTranspose_chartInvTranspose, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [hrw]
  let f : ℤ → ℝ := fun n => Real.pi⁻¹ * Real.exp (-((P.chartTranspose x).1 + L * n) ^ 2)
  let g : ℤ → ℝ := fun n => Real.exp (-((P.chartTranspose x).2 + L * n) ^ 2)
  have hf : Summable f := (summable_int_exp_neg_sq_shift _ hL).mul_left _
  have hg : Summable g := summable_int_exp_neg_sq_shift _ hL
  have hf0 : 0 ≤ f := fun n => mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_pos _).le
  have hg0 : 0 ≤ g := fun n => (Real.exp_pos _).le
  exact Summable.mul_of_nonneg (f := f) (g := g) hf hg hf0 hg0

/-- Lebesgue integral over the fundamental parallelogram `(Mᵀ)⁻¹[0,L]²` of `Λ`. -/
noncomputable def torusIntegral (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ u in Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L, f (P.chartInvTranspose u)

/-- Coefficientwise integral over `Λ` of a Grassmann-valued function. -/
noncomputable def algTorusIntegral (F : ℝ × ℝ → Algebra (P.dim L N)) : Algebra (P.dim L N) :=
  ∑ s, P.torusIntegral L (fun x => (monomialBasis (P.dim L N)).repr (F x) s) •
    monomialBasis (P.dim L N) s

/-- Coefficientwise iterated integral `∫_Λ dx ∫_Λ dy` of a Grassmann-valued function. -/
noncomputable def algTorusIntegral₂ (F : ℝ × ℝ → ℝ × ℝ → Algebra (P.dim L N)) :
    Algebra (P.dim L N) :=
  ∑ s, P.torusIntegral L (fun x => P.torusIntegral L
      (fun y => (monomialBasis (P.dim L N)).repr (F x y) s)) •
    monomialBasis (P.dim L N) s

theorem repr_algTorusIntegral (F : ℝ × ℝ → Algebra (P.dim L N)) (s : Finset (Fin (2 * P.dim L N))) :
    (monomialBasis (P.dim L N)).repr (P.algTorusIntegral L N F) s =
      P.torusIntegral L (fun x => (monomialBasis (P.dim L N)).repr (F x) s) := by
  unfold algTorusIntegral
  rw [(monomialBasis (P.dim L N)).repr_sum_self]

theorem repr_algTorusIntegral₂ (F : ℝ × ℝ → ℝ × ℝ → Algebra (P.dim L N))
    (s : Finset (Fin (2 * P.dim L N))) :
    (monomialBasis (P.dim L N)).repr (P.algTorusIntegral₂ L N F) s =
      P.torusIntegral L (fun x => P.torusIntegral L
        (fun y => (monomialBasis (P.dim L N)).repr (F x y) s)) := by
  unfold algTorusIntegral₂
  rw [(monomialBasis (P.dim L N)).repr_sum_self]

theorem algTorusIntegral_zero : P.algTorusIntegral L N (fun _ => 0) = 0 := by
  unfold algTorusIntegral
  refine Finset.sum_eq_zero fun s _ => ?_
  simp [torusIntegral]

/-- A coefficientwise integral of homogeneous elements of positive even degree is even and has
zero scalar part. -/
theorem algTorusIntegral_even {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) (F : ℝ × ℝ → Algebra (P.dim L N))
    (hF : ∀ x, F x ∈ ⋀[ℂ]^k (GeneratorSpace (P.dim L N))) :
    GrassmannEven (P.algTorusIntegral L N F) ∧
      grassmannScalarPart (P.dim L N) (P.algTorusIntegral L N F) = 0 := by
  have hz : ∀ s : Finset (Fin (2 * P.dim L N)), k ≠ s.card →
      (monomialBasis (P.dim L N)).repr (P.algTorusIntegral L N F) s = 0 := by
    intro s hs
    rw [repr_algTorusIntegral]
    have : (fun x => (monomialBasis (P.dim L N)).repr (F x) s) = fun _ => 0 :=
      funext fun x => monomialBasis_repr_eq_zero_of_mem_exteriorPower _ (hF x) s hs
    rw [this]; simp [torusIntegral]
  refine ⟨fun s hs => hz s (fun h => hs (h ▸ hk)), ?_⟩
  exact hz ∅ (by simpa using hk0)

theorem algTorusIntegral₂_even {k : ℕ} (hk : Even k) (hk0 : k ≠ 0)
    (F : ℝ × ℝ → ℝ × ℝ → Algebra (P.dim L N))
    (hF : ∀ x y, F x y ∈ ⋀[ℂ]^k (GeneratorSpace (P.dim L N))) :
    GrassmannEven (P.algTorusIntegral₂ L N F) ∧
      grassmannScalarPart (P.dim L N) (P.algTorusIntegral₂ L N F) = 0 := by
  have hz : ∀ s : Finset (Fin (2 * P.dim L N)), k ≠ s.card →
      (monomialBasis (P.dim L N)).repr (P.algTorusIntegral₂ L N F) s = 0 := by
    intro s hs
    rw [repr_algTorusIntegral₂]
    have : (fun x => P.torusIntegral L (fun y => (monomialBasis (P.dim L N)).repr (F x y) s)) =
        fun _ => 0 := by
      funext x
      have : (fun y => (monomialBasis (P.dim L N)).repr (F x y) s) = fun _ => 0 :=
        funext fun y => monomialBasis_repr_eq_zero_of_mem_exteriorPower _ (hF x y) s hs
      rw [this]; simp [torusIntegral]
    rw [this]; simp [torusIntegral]
  refine ⟨fun s hs => hz s (fun h => hs (h ▸ hk)), ?_⟩
  exact hz ∅ (by simpa using hk0)

/-! ### The interaction (4.11) -/

/-- The integrand of (4.11) for a field `Φ`: `Φ^+_{x,ω}Φ^-_{x,ω}Φ^+_{y,-ω}Φ^-_{y,-ω}`. -/
noncomputable def quarticIntegrand (Φ : Bool → ℤˣ → ℝ × ℝ → Algebra (P.dim L N)) (w : ℤˣ)
    (x y : ℝ × ℝ) : Algebra (P.dim L N) :=
  Φ true w x * Φ false w x * Φ true (-w) y * Φ false (-w) y

/-- GMT20 (4.11) for a field `Φ`:
`(λ/2) Σ_ω ∫_Λ dx ∫_Λ dy v(x - y) Φ^+_{x,ω}Φ^-_{x,ω}Φ^+_{y,-ω}Φ^-_{y,-ω}`. -/
noncomputable def interactionOf (lam : ℝ) (Φ : Bool → ℤˣ → ℝ × ℝ → Algebra (P.dim L N)) :
    Algebra (P.dim L N) :=
  ((lam : ℂ) / 2) • ∑ w : ℤˣ, P.algTorusIntegral₂ L N (fun x y =>
    ((P.periodizedPotential L (x - y) : ℝ) : ℂ) • P.quarticIntegrand L N Φ w x y)

/-- `V(ψ)`: the interaction (4.11) at the field (4.7). -/
noncomputable def interaction (lam : ℝ) : Algebra (P.dim L N) :=
  P.interactionOf L N lam (P.field L N)

/-- `V(√Z ψ)`: the interaction (4.11) at the field `√Z ψ`, as in the exponent of (4.9). -/
noncomputable def scaledInteraction (lam : ℝ) : Algebra (P.dim L N) :=
  P.interactionOf L N lam (fun p w x => ((Real.sqrt P.Z : ℝ) : ℂ) • P.field L N p w x)

private theorem algTorusIntegral₂_smul (c : ℂ) (F : ℝ × ℝ → ℝ × ℝ → Algebra (P.dim L N)) :
    P.algTorusIntegral₂ L N (fun x y => c • F x y) = c • P.algTorusIntegral₂ L N F := by
  apply (monomialBasis (P.dim L N)).repr.injective
  ext s
  rw [repr_algTorusIntegral₂, map_smul, Finsupp.smul_apply, repr_algTorusIntegral₂,
    smul_eq_mul]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, torusIntegral]
  rw [← integral_const_mul]
  congr 1; funext u
  rw [← integral_const_mul]

/-- `V(√Zψ) = Z² V(ψ)`: the interaction is homogeneous of degree four in the field. -/
theorem scaledInteraction_eq (lam : ℝ) :
    P.scaledInteraction L N lam = ((P.Z : ℂ) ^ 2) • P.interaction L N lam := by
  unfold scaledInteraction interaction interactionOf quarticIntegrand
  have hZ : (((Real.sqrt P.Z : ℝ) : ℂ)) ^ 4 = (P.Z : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt P.Z_pos.le]
  have hfun : ∀ w : ℤˣ, (fun x y : ℝ × ℝ => ((P.periodizedPotential L (x - y) : ℝ) : ℂ) •
      ((((Real.sqrt P.Z : ℝ) : ℂ) • P.field L N true w x) *
        (((Real.sqrt P.Z : ℝ) : ℂ) • P.field L N false w x) *
        (((Real.sqrt P.Z : ℝ) : ℂ) • P.field L N true (-w) y) *
        (((Real.sqrt P.Z : ℝ) : ℂ) • P.field L N false (-w) y))) =
      fun x y => ((P.Z : ℂ) ^ 2) • (((P.periodizedPotential L (x - y) : ℝ) : ℂ) •
        (P.field L N true w x * P.field L N false w x * P.field L N true (-w) y *
          P.field L N false (-w) y)) := by
    intro w; funext x y
    simp only [smul_mul_smul_comm, smul_smul, ← hZ]
    congr 1; ring
  simp_rw [hfun, algTorusIntegral₂_smul, ← Finset.smul_sum, smul_comm ((lam : ℂ) / 2)]

/-- Every quartic integrand at a field of degree one is homogeneous of degree four. -/
theorem quarticIntegrand_mem (Φ : Bool → ℤˣ → ℝ × ℝ → Algebra (P.dim L N))
    (hΦ : ∀ p w x, Φ p w x ∈ ⋀[ℂ]^1 (GeneratorSpace (P.dim L N))) (w : ℤˣ) (x y : ℝ × ℝ) :
    P.quarticIntegrand L N Φ w x y ∈ ⋀[ℂ]^4 (GeneratorSpace (P.dim L N)) := by
  let A := fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace (P.dim L N))
  have h2 := SetLike.mul_mem_graded (A := A) (hΦ true w x) (hΦ false w x)
  have h3 := SetLike.mul_mem_graded (A := A) h2 (hΦ true (-w) y)
  have h4 := SetLike.mul_mem_graded (A := A) h3 (hΦ false (-w) y)
  simpa [A, quarticIntegrand] using h4

/-- The interaction of a field of degree one is even with zero scalar part. -/
theorem interactionOf_even (lam : ℝ) (Φ : Bool → ℤˣ → ℝ × ℝ → Algebra (P.dim L N))
    (hΦ : ∀ p w x, Φ p w x ∈ ⋀[ℂ]^1 (GeneratorSpace (P.dim L N))) :
    GrassmannEven (P.interactionOf L N lam Φ) ∧
      grassmannScalarPart (P.dim L N) (P.interactionOf L N lam Φ) = 0 := by
  have h : ∀ w : ℤˣ, GrassmannEven (P.algTorusIntegral₂ L N (fun x y =>
      ((P.periodizedPotential L (x - y) : ℝ) : ℂ) • P.quarticIntegrand L N Φ w x y)) ∧
      grassmannScalarPart (P.dim L N) (P.algTorusIntegral₂ L N (fun x y =>
        ((P.periodizedPotential L (x - y) : ℝ) : ℂ) • P.quarticIntegrand L N Φ w x y)) = 0 :=
    fun w => P.algTorusIntegral₂_even L N (k := 4) (by decide) (by decide) _
      fun x y => Submodule.smul_mem _ _ (P.quarticIntegrand_mem L N Φ hΦ w x y)
  refine ⟨GrassmannEven.smul (grassmannEven_sum _ _ fun w _ => (h w).1) _, ?_⟩
  unfold interactionOf
  rw [map_smul, map_sum, Finset.sum_eq_zero fun w _ => (h w).2, smul_zero]

theorem scaledField_mem_one (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    ((Real.sqrt P.Z : ℝ) : ℂ) • P.field L N p w x ∈ ⋀[ℂ]^1 (GeneratorSpace (P.dim L N)) :=
  Submodule.smul_mem _ _ (P.field_mem_one L N p w x)

theorem scaledInteraction_even (lam : ℝ) :
    GrassmannEven (P.scaledInteraction L N lam) ∧
      grassmannScalarPart (P.dim L N) (P.scaledInteraction L N lam) = 0 :=
  P.interactionOf_even L N lam _ (P.scaledField_mem_one L N)

/-! ### Sources and the generating functional (4.9) -/

/-- The source term `Σ_j (J^{(j)}, ρ^{(j)}) = Σ_j Σ_ω ∫_Λ dx J^{(j)}_{x,ω} ρ^{(j)}_{x,ω}` of (4.9),
for real test functions `J`. -/
noncomputable def sourceTerm (J : Fin 2 → ℤˣ → ℝ × ℝ → ℝ) : Algebra (P.dim L N) :=
  ∑ j : Fin 2, ∑ w : ℤˣ, P.algTorusIntegral L N (fun x => ((J j w x : ℝ) : ℂ) • P.rho L N j w x)

theorem sourceTerm_even (J : Fin 2 → ℤˣ → ℝ × ℝ → ℝ) :
    GrassmannEven (P.sourceTerm L N J) ∧
      grassmannScalarPart (P.dim L N) (P.sourceTerm L N J) = 0 := by
  have h : ∀ j w, GrassmannEven (P.algTorusIntegral L N
      (fun x => ((J j w x : ℝ) : ℂ) • P.rho L N j w x)) ∧
      grassmannScalarPart (P.dim L N) (P.algTorusIntegral L N
        (fun x => ((J j w x : ℝ) : ℂ) • P.rho L N j w x)) = 0 :=
    fun j w => P.algTorusIntegral_even L N (k := 2) (by decide) (by decide) _
      fun x => Submodule.smul_mem _ _ (P.rho_mem_two L N j w x)
  refine ⟨grassmannEven_sum _ _ fun j _ => grassmannEven_sum _ _ fun w _ => (h j w).1, ?_⟩
  unfold sourceTerm
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [map_sum]; exact Finset.sum_eq_zero fun w _ => (h j w).2

/-- The exponent of (4.9) at `φ = 0`: `V(√Zψ) + Σ_j (J^{(j)}, ρ^{(j)})`. -/
noncomputable def sourcedAction (lam : ℝ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℝ) : Algebra (P.dim L N) :=
  P.scaledInteraction L N lam + P.sourceTerm L N J

theorem sourcedAction_even (lam : ℝ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℝ) :
    GrassmannEven (P.sourcedAction L N lam J) ∧
      grassmannScalarPart (P.dim L N) (P.sourcedAction L N lam J) = 0 :=
  ⟨GrassmannEven.add (P.scaledInteraction_even L N lam).1 (P.sourceTerm_even L N J).1,
    grassmannScalarPart_add_eq_zero (P.scaledInteraction_even L N lam).2
      (P.sourceTerm_even L N J).2⟩

/-- GMT20 (4.9) at `φ = 0`: `e^{𝒲_{L,N}(J,0)} = ∫ P_Z^{[≤N]}(dψ) e^{V(√Zψ) + Σ_j (J^{(j)},ρ^{(j)})}`. -/
noncomputable def partitionFunction (lam : ℝ) (J : Fin 2 → ℤˣ → ℝ × ℝ → ℝ) : ℂ :=
  P.wick L N (grassmannExp (P.sourcedAction L N lam J) (P.sourcedAction_even L N lam J).1
    (P.sourcedAction_even L N lam J).2)

/-- The Boltzmann factor `e^{V(√Zψ)}`. -/
noncomputable def boltzmann (lam : ℝ) : Algebra (P.dim L N) :=
  grassmannExp (P.scaledInteraction L N lam) (P.scaledInteraction_even L N lam).1
    (P.scaledInteraction_even L N lam).2

/-- The finite partition value `∫ P_Z^{[≤N]}(dψ) e^{V(√Zψ)}`. -/
noncomputable def partitionValue (lam : ℝ) : ℂ := P.wick L N (P.boltzmann L N lam)

/-- The domain of the connected insertions: nonzero finite partition value. -/
def PartitionNonzero (lam : ℝ) : Prop := P.partitionValue L N lam ≠ 0

/-- At zero sources the generating functional is the partition value. -/
theorem partitionFunction_zero (lam : ℝ) :
    P.partitionFunction L N lam 0 = P.partitionValue L N lam := by
  have h0 : P.sourceTerm L N 0 = 0 := by
    unfold sourceTerm
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun w _ => ?_
    have : (fun x => (((0 : Fin 2 → ℤˣ → ℝ × ℝ → ℝ) j w x : ℝ) : ℂ) • P.rho L N j w x) =
        fun _ => 0 := funext fun x => by simp
    rw [this, P.algTorusIntegral_zero L N]
  have hS : P.sourcedAction L N lam 0 = P.scaledInteraction L N lam := by
    rw [sourcedAction, h0, add_zero]
  unfold partitionFunction partitionValue boltzmann
  exact congrArg (P.wick L N) (grassmannExp_congr hS _ _ _ _)

/-- The interacting expectation `⟨A⟩ = ∫P e^{V(√Zψ)} A / ∫P e^{V(√Zψ)}`. -/
noncomputable def expectation (lam : ℝ) (A : Algebra (P.dim L N)) : ℂ :=
  P.wick L N (P.boltzmann L N lam * A) / P.partitionValue L N lam

/-- At zero coupling the interacting expectation is the Wick functional. -/
theorem expectation_zero_coupling {L : ℝ} (hL : 0 < L) (A : Algebra (P.dim L N)) :
    P.expectation L N 0 A = P.wick L N A := by
  have hV : P.scaledInteraction L N 0 = 0 := by
    simp [scaledInteraction, interactionOf]
  have hB : P.boltzmann L N 0 = 1 := by
    unfold boltzmann grassmannExp
    simp only [hV]
    unfold finiteExp
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · simp
  rw [expectation, partitionValue, hB, one_mul, P.wick_one N hL, div_one]

/-! ### Connected insertions (4.15) -/

/-- `S^{(j,j;L,N)}_{R,ω,ω'}(x,y) = ∂²𝒲/∂J^{(j)}_{x,ω}∂J^{(j)}_{y,ω'}` at `J = φ = 0`:
`⟨ρ^{(j)}_{x,ω} ρ^{(j)}_{y,ω'}⟩ - ⟨ρ^{(j)}_{x,ω}⟩⟨ρ^{(j)}_{y,ω'}⟩`. -/
noncomputable def densityCorrelation (lam : ℝ) (j : Fin 2) (w w' : ℤˣ) (x y : ℝ × ℝ) : ℂ :=
  P.expectation L N lam (P.rho L N j w x * P.rho L N j w' y) -
    P.expectation L N lam (P.rho L N j w x) * P.expectation L N lam (P.rho L N j w' y)

/-- `G^{(2;L,N)}_{R,ω}(x,y) = ∂²𝒲/∂φ^-_{y,ω}∂φ^+_{x,ω}` at `J = φ = 0`: `Z² ⟨ψ^-_{x,ω} ψ^+_{y,ω}⟩`. -/
noncomputable def twoPoint (lam : ℝ) (w : ℤˣ) (x y : ℝ × ℝ) : ℂ :=
  (P.Z : ℂ) ^ 2 * P.expectation L N lam (P.field L N false w x * P.field L N true w y)

/-- `G^{(2,1;L,N)}_{R,ω',ω}(x,y,z) = ∂³𝒲/∂J^{(1)}_{x,ω'}∂φ^-_{z,ω}∂φ^+_{y,ω}` at `J = φ = 0`:
`Z²(⟨ρ^{(1)}_{x,ω'} ψ^-_{y,ω} ψ^+_{z,ω}⟩ - ⟨ρ^{(1)}_{x,ω'}⟩⟨ψ^-_{y,ω} ψ^+_{z,ω}⟩)`. -/
noncomputable def vertex (lam : ℝ) (w' w : ℤˣ) (x y z : ℝ × ℝ) : ℂ :=
  (P.Z : ℂ) ^ 2 *
    (P.expectation L N lam (P.rho L N 0 w' x * (P.field L N false w y * P.field L N true w z)) -
      P.expectation L N lam (P.rho L N 0 w' x) *
        P.expectation L N lam (P.field L N false w y * P.field L N true w z))

end GMT20Parameters

end TiltedIsing.Impl.Reference
