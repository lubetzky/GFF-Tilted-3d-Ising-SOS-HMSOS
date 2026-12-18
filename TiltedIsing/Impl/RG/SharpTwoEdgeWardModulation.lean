-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardAssembly
public import TiltedIsing.Impl.RG.ReferenceDensityTorusCoefficient
import Mathlib.Tactic

/-! # Momentum modulation of the transfer coefficients (the decay factor in `k`)

The finite Gaussian measure of the torus reference model is diagonal in the Fourier modes, so
its Wick contractions conserve the momentum carried by each chirality separately. This file
turns that conservation law into an exact identity for the polarized connected coefficients.

Fix `σ ∈ ℝ²` and write `e_σ(q) = exp(σ·q)` for `q ∈ ℤ²`. Scale every chirality-`false` black
generator of momentum `k` by `e_σ(k)` and the white generator of the same mode by `e_σ(k)⁻¹`.
This algebra automorphism (`grassmannPairScaling`) leaves the Gaussian expectation invariant
(`gaussianExpectation_pairScaling`: the Wick determinant only contracts a generator with its own
partner). It multiplies `ρ_false(p)` by `e_σ(p)` and fixes `ρ_true(p)`, hence it sends the
interaction with sample `v̂` to the interaction with the modulated sample `e_σ(-q) v̂(q)`. The
cumulant is multilinear, so (`referenceDensityTorusPolarizedCoefficient_modulation`)
`C_r(v̂; J) = (∏_{j : χ_j = false} e_σ(p_j)) · C_r(e_σ(-·) v̂; J)`
for single-mode sources `J_j = ρ_{χ_j}(p_j)`. At the transfer sources `(!ω, -k), (ω, k)` the
prefactor is `e_σ(∓k)`, which decays exponentially in the direction of `σ`.
-/

@[expose] public section

open Classical
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-! ### The pair-scaling automorphism -/

/-- Generator weights: black generator `i` by `μ i`, white generator `j` by `(μ j)⁻¹`. -/
noncomputable def grassmannPairScalingWeights {n : ℕ} (μ : Fin n → ℂ) (a : Fin (2 * n)) : ℂ :=
  if h : a.val < n then μ ⟨a.val, h⟩ else (μ ⟨a.val - n, by have := a.isLt; omega⟩)⁻¹

/-- The diagonal linear map on the generator space with the given weights. -/
noncomputable def grassmannDiagonalScaling {n : ℕ} (s : Fin (2 * n) → ℂ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n where
  toFun v := fun a => s a * v a
  map_add' v w := by funext a; simp [mul_add]
  map_smul' c v := by funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The algebra automorphism scaling each black generator by `μ` and its white partner by
`μ⁻¹`. -/
noncomputable def grassmannPairScaling {n : ℕ} (μ : Fin n → ℂ) : Algebra n →ₐ[ℂ] Algebra n :=
  ExteriorAlgebra.map (grassmannDiagonalScaling (grassmannPairScalingWeights μ))

private theorem diagonalScaling_single {n : ℕ} (s : Fin (2 * n) → ℂ) (a : Fin (2 * n)) :
    grassmannDiagonalScaling s (Pi.single a 1) = s a • Pi.single a 1 := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [grassmannDiagonalScaling]
  · simp [grassmannDiagonalScaling, hb]

theorem grassmannPairScaling_psiB {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    grassmannPairScaling μ (psiB i) = μ i • psiB i := by
  unfold grassmannPairScaling psiB
  rw [ExteriorAlgebra.map_apply_ι, diagonalScaling_single, map_smul]
  congr 1
  simp [grassmannPairScalingWeights, Fin.castLE]

theorem grassmannPairScaling_psiW {n : ℕ} (μ : Fin n → ℂ) (j : Fin n) :
    grassmannPairScaling μ (psiW j) = (μ j)⁻¹ • psiW j := by
  unfold grassmannPairScaling psiW
  rw [ExteriorAlgebra.map_apply_ι, diagonalScaling_single, map_smul]
  congr 1
  simp [grassmannPairScalingWeights]

theorem grassmannPairScaling_pair {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) :
    grassmannPairScaling μ (pair i j) = (μ i * (μ j)⁻¹) • pair i j := by
  unfold pair
  rw [map_mul, grassmannPairScaling_psiB, grassmannPairScaling_psiW, smul_mul_smul_comm]

theorem grassmannPairScaling_pairWord {n : ℕ} (μ : Fin n → ℂ) :
    ∀ {d : ℕ} (b w : Fin d → Fin n),
      grassmannPairScaling μ (List.ofFn fun k => pair (b k) (w k)).prod =
        (∏ k, μ (b k) * (μ (w k))⁻¹) • (List.ofFn fun k => pair (b k) (w k)).prod
  | 0, b, w => by simp
  | d + 1, b, w => by
    rw [List.ofFn_succ, List.prod_cons, map_mul, grassmannPairScaling_pair,
      grassmannPairScaling_pairWord μ (fun k => b k.succ) (fun k => w k.succ),
      smul_mul_smul_comm, Fin.prod_univ_succ]

/-- **Wick determinants are invariant under the pair scaling** when the covariance is
diagonal: a contraction of the black generator `b i` with the white generator `w j` is nonzero
only if `w j = b i`. -/
theorem det_pairWord_diagonal_scaling {n d : ℕ} (c μ : Fin n → ℂ) (hμ : ∀ i, μ i ≠ 0)
    (b w : Fin d → Fin n) :
    (∏ k, μ (b k) * (μ (w k))⁻¹) * (Matrix.of fun i j => Matrix.diagonal c (w j) (b i)).det =
      (Matrix.of fun i j => Matrix.diagonal c (w j) (b i)).det := by
  set A := Matrix.of fun i j => Matrix.diagonal c (w j) (b i) with hA
  have hcomm : Matrix.diagonal (fun k => μ (b k)) * A = A * Matrix.diagonal (fun k => μ (w k)) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [hA, Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]; ring
    · simp
  have hdet := congrArg Matrix.det hcomm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
  have hw : (∏ k, μ (w k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hμ (w k)
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm (∏ k, μ (b k)), mul_assoc,
    hdet, mul_comm A.det, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- **The Gaussian expectation is invariant under the pair scaling** on pair-homogeneous
elements, for a kernel whose inverse is diagonal. -/
theorem gaussianExpectation_pairScaling {n d : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K.det ≠ 0) (c : Fin n → ℂ) (hc : K⁻¹ = Matrix.diagonal c) (μ : Fin n → ℂ)
    (hμ : ∀ i, μ i ≠ 0) {x : Algebra n} (hx : x ∈ pairHomogeneous n d) :
    gaussianExpectation K hK (grassmannPairScaling μ x) = gaussianExpectation K hK x := by
  rw [← gaussianExpectationLinearMap_apply K hK, ← gaussianExpectationLinearMap_apply K hK]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, w, rfl⟩ := hx
    rw [grassmannPairScaling_pairWord, map_smul, gaussianExpectationLinearMap_apply,
      gaussianExpectation_pairWord_wick, hc, smul_eq_mul]
    exact det_pairWord_diagonal_scaling c μ hμ b w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, map_smul]

theorem list_prod_mem_pairHomogeneous {n : ℕ} :
    ∀ l : List (Algebra n), (∀ x ∈ l, ∃ d, x ∈ pairHomogeneous n d) →
      ∃ d, l.prod ∈ pairHomogeneous n d
  | [], _ => ⟨0, by simpa using one_mem_pairHomogeneous n⟩
  | a :: l, h => by
    obtain ⟨d, hd⟩ := h a (by simp)
    obtain ⟨e, he⟩ := list_prod_mem_pairHomogeneous l fun x hx => h x (by simp [hx])
    exact ⟨d + e, by rw [List.prod_cons]; exact mul_mem_pairHomogeneous hd he⟩

/-! ### The momentum modulation of the reference model -/

/-- The real exponential character `e_σ(q) = exp(σ·q)` on `ℤ²`. -/
noncomputable def referenceDensityMomentumCharacter (σ : ℝ × ℝ) (q : ℤ × ℤ) : ℂ :=
  Complex.exp (((σ.1 * (q.1 : ℝ) + σ.2 * (q.2 : ℝ) : ℝ) : ℂ))

theorem referenceDensityMomentumCharacter_ne_zero (σ : ℝ × ℝ) (q : ℤ × ℤ) :
    referenceDensityMomentumCharacter σ q ≠ 0 := Complex.exp_ne_zero _

theorem referenceDensityMomentumCharacter_norm (σ : ℝ × ℝ) (q : ℤ × ℤ) :
    ‖referenceDensityMomentumCharacter σ q‖ =
      Real.exp (σ.1 * (q.1 : ℝ) + σ.2 * (q.2 : ℝ)) := by
  rw [referenceDensityMomentumCharacter, Complex.norm_exp, Complex.ofReal_re]

/-- The modulated sample `q ↦ e_σ(-q) v̂(q)`. -/
noncomputable def referenceDensityModulatedSample (σ : ℝ × ℝ) (vHat : ℤ × ℤ → ℂ)
    (q : ℤ × ℤ) : ℂ :=
  referenceDensityMomentumCharacter σ (-q) * vHat q

/-- Mode weights: `e_σ(k)` on the chirality-`false` mode of momentum `k`, `1` otherwise. -/
noncomputable def referenceDensityModulationWeight (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) : ℂ :=
  if (referenceDensityTorusDecode L hL N i).1 = false then
    referenceDensityMomentumCharacter σ (referenceDensityTorusDecode L hL N i).2.1 else 1

theorem referenceDensityModulationWeight_ne_zero (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    referenceDensityModulationWeight L hL N σ i ≠ 0 := by
  unfold referenceDensityModulationWeight
  split_ifs
  · exact referenceDensityMomentumCharacter_ne_zero _ _
  · exact one_ne_zero

/-- The chirality factor of a density mode under the modulation. -/
noncomputable def referenceDensityModulationFactor (σ : ℝ × ℝ) (ω : Bool) (p : ℤ × ℤ) : ℂ :=
  if ω = false then referenceDensityMomentumCharacter σ p else 1

theorem referenceDensityPairScaling_densityFourier (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (ω : Bool) (p : ℤ × ℤ) :
    grassmannPairScaling (referenceDensityModulationWeight L hL N σ)
        (referenceDensityTorusDensityFourier L hL N ω p) =
      referenceDensityModulationFactor σ ω p • referenceDensityTorusDensityFourier L hL N ω p := by
  unfold referenceDensityTorusDensityFourier bilinearForm
  simp only [map_sum, map_smul, grassmannPairScaling_pair, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold referenceDensityTorusDensityMatrix
  dsimp only
  split_ifs with h
  · obtain ⟨ha, hb, hp⟩ := h
    have hμ : referenceDensityModulationWeight L hL N σ i *
        (referenceDensityModulationWeight L hL N σ j)⁻¹ =
          referenceDensityModulationFactor σ ω p := by
      unfold referenceDensityModulationWeight referenceDensityModulationFactor
      rw [ha, hb]
      cases ω
      · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← hp]
        unfold referenceDensityMomentumCharacter
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      · simp
    rw [hμ]
    ring
  · simp

theorem referenceDensityPairScaling_interaction (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (g : ℂ) (vHat : ℤ × ℤ → ℂ) :
    grassmannPairScaling (referenceDensityModulationWeight L hL N σ)
        (referenceDensityTorusInteraction L hL N g vHat) =
      referenceDensityTorusInteraction L hL N g (referenceDensityModulatedSample σ vHat) := by
  unfold referenceDensityTorusInteraction
  simp only [map_sum, map_smul, map_mul, referenceDensityPairScaling_densityFourier,
    referenceDensityModulationFactor, ite_true, Bool.true_eq_false, ite_false, one_smul,
    mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  unfold referenceDensityModulatedSample
  ring

theorem referenceDensityPairScaling_singleSource (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ)
    (c : Bool) (q : ℤ × ℤ) :
    grassmannPairScaling (referenceDensityModulationWeight L hL N σ)
        (referenceDensityTorusSourceInsertion L hL N {⟨c, q, 1⟩}) =
      referenceDensityModulationFactor σ c q •
        referenceDensityTorusSourceInsertion L hL N {⟨c, q, 1⟩} := by
  simp [referenceDensityTorusSourceInsertion, referenceDensityPairScaling_densityFourier]

private theorem referenceDensityFullKernel_inv_eq_diagonal (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ∃ c, (referenceDensityTorusFullKernel L hL N)⁻¹ = Matrix.diagonal c := by
  have h := congrArg Matrix.transpose (referenceDensityTorusFullKernel_inv_transpose L hL N)
  rw [Matrix.transpose_transpose, referenceDensityTorusFullCovariance,
    Matrix.diagonal_transpose] at h
  exact ⟨_, h⟩

/-- **Modulation covariance of the polarized coefficients** (PROVED). For single-mode sources
`J_j = ρ_{χ_j}(p_j)`, every `σ ∈ ℝ²` and every order `r`:
`C_r(v̂; J) = (∏_j [χ_j = false] e_σ(p_j)) · C_r(e_σ(-·) v̂; J)`. -/
theorem referenceDensityTorusPolarizedCoefficient_modulation (L : ℝ) (hL : 0 < L) (N : ℕ)
    (vHat : ℤ × ℤ → ℂ) {m : ℕ} (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (r : ℕ)
    (σ : ℝ × ℝ) :
    referenceDensityTorusPolarizedCoefficient L hL N vHat
        (fun j => ({⟨χ j, p j, 1⟩} : ReferenceDensityTorusSource)) r =
      (∏ j, referenceDensityModulationFactor σ (χ j) (p j)) *
        referenceDensityTorusPolarizedCoefficient L hL N (referenceDensityModulatedSample σ vHat)
          (fun j => ({⟨χ j, p j, 1⟩} : ReferenceDensityTorusSource)) r := by
  obtain ⟨c, hc⟩ := referenceDensityFullKernel_inv_eq_diagonal L hL N
  set K := referenceDensityTorusFullKernel L hL N
  set hK := referenceDensityTorusFullKernelDet_ne_zero L hL N
  set E := gaussianExpectationLinearMap K hK with hEdef
  set θ := grassmannPairScaling (referenceDensityModulationWeight L hL N σ)
  set J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
  let X : Fin m ⊕ₗ Fin r → _ := Sum.elim
    (fun i => referenceDensityTorusSourceInsertion L hL N (J i))
    (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 vHat)
  let X' : Fin m ⊕ₗ Fin r → _ := Sum.elim
    (fun i => referenceDensityTorusSourceInsertion L hL N (J i))
    (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1
      (referenceDensityModulatedSample σ vHat))
  let lam : Fin m ⊕ₗ Fin r → ℂ :=
    Sum.elim (fun j => referenceDensityModulationFactor σ (χ j) (p j)) (fun _ => 1)
  have hE : E 1 = 1 := by
    rw [hEdef, gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hXmem (i : Fin m ⊕ₗ Fin r) : ∃ d, X i ∈ pairHomogeneous _ d := by
    change Fin m ⊕ Fin r at i
    cases i with
    | inl j => exact ⟨1, referenceDensityTorusSourceInsertion_mem L hL N (J j)⟩
    | inr _ => exact ⟨2, referenceDensityTorusInteraction_mem L hL N 1 vHat⟩
  have hθX (i : Fin m ⊕ₗ Fin r) : θ (X i) = lam i • X' i := by
    change Fin m ⊕ Fin r at i
    cases i with
    | inl j => exact referenceDensityPairScaling_singleSource L hL N σ (χ j) (p j)
    | inr _ =>
      show θ (referenceDensityTorusInteraction L hL N 1 vHat) = (1 : ℂ) •
        referenceDensityTorusInteraction L hL N 1 (referenceDensityModulatedSample σ vHat)
      rw [one_smul]
      exact referenceDensityPairScaling_interaction L hL N σ 1 vHat
  have hmom (S : Finset (Fin m ⊕ₗ Fin r)) :
      E ((S.sort (· ≤ ·)).map X).prod = E ((S.sort (· ≤ ·)).map (fun i => θ (X i))).prod := by
    obtain ⟨d, hd⟩ := list_prod_mem_pairHomogeneous ((S.sort (· ≤ ·)).map X) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hXmem i)
    rw [hEdef, gaussianExpectationLinearMap_apply, gaussianExpectationLinearMap_apply,
      ← gaussianExpectation_pairScaling K hK c hc _
        (referenceDensityModulationWeight_ne_zero L hL N σ) hd, map_list_prod, List.map_map]
    rfl
  have hlog (Y : Fin m ⊕ₗ Fin r → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
      (firstSourceExternalLogMomentPolynomial
        (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map Y).prod)).coeff
          (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) =
        firstSourceCumulantMultilinear E Y :=
    referenceDensityLog_apply E hE Y
  have hcum : firstSourceCumulantMultilinear E X =
      (∏ i, lam i) * firstSourceCumulantMultilinear E X' := by
    rw [← hlog X, show (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod) =
      fun S => E ((S.sort (· ≤ ·)).map (fun i => θ (X i))).prod from funext hmom, hlog]
    simp_rw [hθX]
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  have hprod : (∏ i, lam i) = ∏ j, referenceDensityModulationFactor σ (χ j) (p j) := by
    change (∏ i : Fin m ⊕ Fin r, lam i) = _
    rw [Fintype.prod_sum_type]
    simp
  unfold referenceDensityTorusPolarizedCoefficient
  dsimp only
  change (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) =
    _ * ((r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X').prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))))
  rw [hlog, hlog, hcum, hprod]
  ring

end TiltedIsing.Impl.RG

/-!
## Statements

### `gaussianExpectation_pairScaling` (PROVED; no premise beyond the stated ones)
* For a kernel `K` with `K⁻¹ = diag c`, weights `μ i ≠ 0`, and `x` a linear combination of
  products of `d` black-white pairs: `E_K(θ_μ x) = E_K(x)`, where `θ_μ` scales the black
  generator `i` by `μ i` and the white generator `i` by `(μ i)⁻¹`. Proof: the Wick
  determinant (`gaussianExpectation_pairWord_wick`) and `diag(μ∘b) A = A diag(μ∘w)` for the
  contraction matrix `A`.

### `referenceDensityTorusPolarizedCoefficient_modulation` (PROVED; exact identity)
* For all `L > 0, N, v̂, m`, single-mode sources `J_j = ρ_{χ_j}(p_j)` (coefficient one), `r`,
  `σ ∈ ℝ²`: `C_r(v̂; J) = (∏_j [χ_j = false] e_σ(p_j)) · C_r(e_σ(-·) v̂; J)`.
* This is the conservation of the chirality-`false` momentum under the Gaussian measure of the
  reference model (GMT20 (4.3): the covariance is diagonal in the Fourier modes).
-/
