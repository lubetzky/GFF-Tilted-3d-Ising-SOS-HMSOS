-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
public import TiltedIsing.Impl.RG.GMT20FiniteWardObservables
public import TiltedIsing.Impl.RG.SharpTwoEdgeTransferCoefficients
import Mathlib.Tactic

/-! # The GMT20 field normalization of the connected two-density series

GMT20 (4.3)–(4.12) as implemented in `GMT20FiniteWardObservables`: the Ward
covariance is `L²/(Z√Δ)` times the cutoff propagator, i.e. `λ = 1/(Z√Δ)` times
the reference covariance, and the interaction carries the coupling `g Z²`.
Gaussian expectations of `d`-pair products scale by `λ^d`, so a density
insertion carries `λ` and an interaction `λ²`. Consequently the order-`r`
Taylor coefficient of the Ward connected two-density series is
`λ² (λ² Z²)^r` times the reference polarized coefficient
(`u = g/Δ`, one `1/(Z√Δ)` per bilinear).
-/

@[expose] public section

open Classical PowerSeries
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- Linear combinations of products of `d` field pairs. -/
noncomputable def pairHomogeneous (n d : ℕ) : Submodule ℂ (Grassmann.Algebra n) :=
  Submodule.span ℂ {x | ∃ b w : Fin d → Fin n, x = (List.ofFn fun i => pair (b i) (w i)).prod}

theorem one_mem_pairHomogeneous (n : ℕ) : (1 : Grassmann.Algebra n) ∈ pairHomogeneous n 0 :=
  Submodule.subset_span ⟨Fin.elim0, Fin.elim0, by simp⟩

theorem pair_mem_pairHomogeneous {n : ℕ} (i j : Fin n) : pair i j ∈ pairHomogeneous n 1 :=
  Submodule.subset_span ⟨fun _ => i, fun _ => j, by simp⟩

theorem mul_mem_pairHomogeneous {n d e : ℕ} {x y : Grassmann.Algebra n}
    (hx : x ∈ pairHomogeneous n d) (hy : y ∈ pairHomogeneous n e) :
    x * y ∈ pairHomogeneous n (d + e) := by
  have h : pairHomogeneous n d * pairHomogeneous n e ≤ pairHomogeneous n (d + e) := by
    rw [pairHomogeneous, pairHomogeneous, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨b, w, rfl⟩, y, ⟨b', w', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.append b b', Fin.append w w', ?_⟩
    dsimp only
    rw [← List.prod_append, ← List.ofFn_fin_append]
    congr 2
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  exact h (Submodule.mul_mem_mul hx hy)

theorem pow_mem_pairHomogeneous {n d : ℕ} {x : Grassmann.Algebra n}
    (hx : x ∈ pairHomogeneous n d) (k : ℕ) : x ^ k ∈ pairHomogeneous n (d * k) := by
  induction k with
  | zero => simpa using one_mem_pairHomogeneous n
  | succ k ih =>
    rw [pow_succ, show d * (k + 1) = d * k + d by ring]
    exact mul_mem_pairHomogeneous ih hx

theorem bilinearForm_mem_pairHomogeneous {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    bilinearForm n M ∈ pairHomogeneous n 1 :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (pair_mem_pairHomogeneous i j)

/-- Gaussian expectations of `d`-pair products scale like the `d`-th power
of the covariance. -/
theorem gaussianExpectation_pairHomogeneous_scale {n d : ℕ}
    (K K' : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (hK' : K'.det ≠ 0) (lam : ℂ)
    (hinv : K'⁻¹ = lam • K⁻¹) {x : Grassmann.Algebra n} (hx : x ∈ pairHomogeneous n d) :
    gaussianExpectation K' hK' x = lam ^ d * gaussianExpectation K hK x := by
  rw [← gaussianExpectationLinearMap_apply K' hK', ← gaussianExpectationLinearMap_apply K hK]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, w, rfl⟩ := hx
    rw [gaussianExpectationLinearMap_apply, gaussianExpectationLinearMap_apply,
      gaussianExpectation_pairWord_wick, gaussianExpectation_pairWord_wick, hinv]
    rw [show (Matrix.of fun i j => (lam • K⁻¹) (w j) (b i)) =
      lam • Matrix.of fun i j => K⁻¹ (w j) (b i) by ext i j; simp, Matrix.det_smul,
      Fintype.card_fin]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]; ring

/-- The Ward covariance is `λ = 1/(Z√Δ)` times the reference covariance. -/
theorem gmt20WardGaussianKernel_inv (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (gmt20WardGaussianKernel P L hL N)⁻¹ =
      (((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) •
        (referenceDensityTorusFullKernel L hL N)⁻¹ := by
  have hc (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
      gmt20WardModeCovariance P L hL N (referenceDensityTorusDecode L hL N i) ≠ 0 := by
    have hZ := P.wavefunction.property
    have hΔ := Real.sqrt_pos.mpr P.discriminant.property
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (referenceDensityPropagatorMultiplier_ne_zero L hL N _ _)
  have hward : (gmt20WardGaussianKernel P L hL N)⁻¹ = Matrix.diagonal (fun i =>
      gmt20WardModeCovariance P L hL N (referenceDensityTorusDecode L hL N i)) := by
    apply Matrix.inv_eq_left_inv
    rw [gmt20WardGaussianKernel, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => gmt20WardModeCovariance P L hL N (referenceDensityTorusDecode L hL N i) *
      (gmt20WardModeCovariance P L hL N (referenceDensityTorusDecode L hL N i))⁻¹) = fun _ => 1 from
        funext fun i => mul_inv_cancel₀ (hc i)]
    exact Matrix.diagonal_one
  let G : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℂ := fun i =>
    (L : ℂ) ^ 2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
  have href : (referenceDensityTorusFullKernel L hL N)⁻¹ = Matrix.diagonal G := by
    have h : ((referenceDensityTorusFullKernel L hL N)⁻¹).transpose = Matrix.diagonal G :=
      referenceDensityTorusFullKernel_inv_transpose L hL N
    rw [← Matrix.transpose_transpose ((referenceDensityTorusFullKernel L hL N)⁻¹), h,
      Matrix.diagonal_transpose]
  rw [hward, href, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [gmt20WardModeCovariance, Pi.smul_apply, smul_eq_mul, G]
  have hZ := P.wavefunction.property.ne'
  have hΔ := (Real.sqrt_pos.mpr P.discriminant.property).ne'
  push_cast
  field_simp

theorem referenceDensityTorusDensityFourier_mem (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N ω p ∈
      pairHomogeneous (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) 1 :=
  bilinearForm_mem_pairHomogeneous _

theorem referenceDensityTorusSourceInsertion_mem (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : ReferenceDensityTorusSource) :
    referenceDensityTorusSourceInsertion L hL N J ∈
      pairHomogeneous (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (referenceDensityTorusDensityFourier_mem L hL N _ _)

theorem referenceDensityTorusInteraction_mem (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusInteraction L hL N g vHat ∈
      pairHomogeneous (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) 2 := by
  unfold referenceDensityTorusInteraction
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  exact mul_mem_pairHomogeneous (d := 1) (e := 1)
    (referenceDensityTorusDensityFourier_mem L hL N _ _)
    (referenceDensityTorusDensityFourier_mem L hL N _ _)

/-- Products of the even source insertions and interaction powers are homogeneous. -/
theorem twoSourceEvenProduct_mem (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : Fin 2 → ReferenceDensityTorusSource) (vHat : (ℤ × ℤ) → ℂ) (A : Finset (Fin 2)) (n : ℕ) :
    ((Grassmann.Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL N))).val
      ((∏ i ∈ A, referenceTwoSourceEvenInsertions L hL N J i) *
        referenceUnitInteractionEven L hL N vHat ^ n)) ∈
      pairHomogeneous (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) (A.card + 2 * n) := by
  let val := (Grassmann.Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL N))).val
  have hA : ∀ A : Finset (Fin 2), val (∏ i ∈ A, referenceTwoSourceEvenInsertions L hL N J i) ∈
      pairHomogeneous (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one]
      exact one_mem_pairHomogeneous _
    | insert a A ha ih =>
      rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, add_comm]
      exact mul_mem_pairHomogeneous (referenceDensityTorusSourceInsertion_mem L hL N (J a)) ih
  rw [map_mul, map_pow]
  exact mul_mem_pairHomogeneous (hA A)
    (pow_mem_pairHomogeneous (referenceDensityTorusInteraction_mem L hL N 1 vHat) n)

/-- The potential multiplier of the Ward interaction at a periodic transfer. -/
noncomputable def gmt20WardPotentialSample (P : GMT20WardTorusParameters) (L : ℝ) (p : ℤ × ℤ) : ℂ :=
  P.adaptedPotentialFourier ((2 * Real.pi / L) • ((p.1 : ℝ), (p.2 : ℝ)))

/-- The formal coupling series of the Ward insertion `E_ward[exp(g Z² V) Y]` for the
two density sources present in `A`: coefficients `(Z²)ⁿ E_ward(Y Vⁿ)/n!`. -/
noncomputable def gmt20WardTwoSourceSeries (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) : PowerSeries ℂ :=
  LinkedCluster.momentSeries (fun A n => (((P.wavefunction.val : ℂ)) ^ 2) ^ n *
    twoSourceEvenMoment (gaussianExpectationLinearMap (gmt20WardGaussianKernel P L hL N)
      (gmt20WardGaussianKernel_det_ne_zero P L hL N)) (referenceTwoSourceEvenInsertions L hL N J)
      (referenceUnitInteractionEven L hL N (gmt20WardPotentialSample P L)) A n) A

theorem rescale_inv_of_constantCoeff (c : ℂ) {w : PowerSeries ℂ} (hw : constantCoeff w ≠ 0) :
    rescale c w⁻¹ = (rescale c w)⁻¹ := by
  have hc : constantCoeff (rescale c w) = constantCoeff w := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [hc]; exact hw), ← map_mul,
    PowerSeries.inv_mul_cancel _ hw, map_one]

/-- **GMT20 normalization.** The `r`-th Taylor coefficient of the Ward connected
two-density series is `λ² (λ² Z²)^r` times the reference polarized coefficient,
`λ = 1/(Z√Δ)`. -/
theorem gmt20WardConnectedSeries_coeff (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (r : ℕ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let w := gmt20WardTwoSourceSeries P L hL N J
    PowerSeries.coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) =
      lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r *
        referenceDensityTorusPolarizedCoefficient L hL N (gmt20WardPotentialSample P L) J r := by
  intro lam w
  let Eref := gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N)
  let xs := referenceTwoSourceEvenInsertions L hL N J
  let V := referenceUnitInteractionEven L hL N (gmt20WardPotentialSample P L)
  let wr := LinkedCluster.momentSeries (twoSourceEvenMoment Eref xs V)
  let c : ℂ := lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2
  have hscale (A : Finset (Fin 2)) (n : ℕ) :
      twoSourceEvenMoment (gaussianExpectationLinearMap (gmt20WardGaussianKernel P L hL N)
        (gmt20WardGaussianKernel_det_ne_zero P L hL N)) xs V A n =
        lam ^ (A.card + 2 * n) * twoSourceEvenMoment Eref xs V A n := by
    unfold twoSourceEvenMoment
    rw [gaussianExpectationLinearMap_apply, gaussianExpectationLinearMap_apply]
    exact gaussianExpectation_pairHomogeneous_scale _ _ _ _ lam
      (gmt20WardGaussianKernel_inv P L hL N) (twoSourceEvenProduct_mem L hL N J _ A n)
  have hw (A : Finset (Fin 2)) : w A = C (lam ^ A.card) * rescale c (wr A) := by
    ext n
    simp only [w, wr, gmt20WardTwoSourceSeries, LinkedCluster.momentSeries, coeff_C_mul,
      coeff_rescale, coeff_mk]
    rw [hscale]
    simp only [c, pow_add, mul_pow, ← pow_mul]
    ring
  have hw0 : constantCoeff (wr ∅) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [wr, LinkedCluster.momentSeries, coeff_mk, twoSourceEvenMoment, Finset.prod_empty,
      pow_zero, mul_one]
    change ((0 : ℕ).factorial : ℂ)⁻¹ * Eref 1 ≠ 0
    simp [Eref, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  have hT := referenceDensityTorusPolarizedCoefficient_two_eq_taylor L hL N
    (gmt20WardPotentialSample P L) J r
  rw [hT]
  rw [hw, hw, hw, hw]
  have hcard0 : (∅ : Finset (Fin 2)).card = 0 := rfl
  have hcard1 : ({0} : Finset (Fin 2)).card = 1 := rfl
  have hcard2 : ({1} : Finset (Fin 2)).card = 1 := rfl
  have hcardU : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
  rw [hcard0, hcard1, hcard2, hcardU, pow_zero, map_one, one_mul,
    ← rescale_inv_of_constantCoeff c hw0]
  rw [show C (lam ^ 2) * rescale c (wr Finset.univ) * rescale c (wr ∅)⁻¹ -
      C (lam ^ 1) * rescale c (wr {0}) * (C (lam ^ 1) * rescale c (wr {1})) *
        (rescale c (wr ∅)⁻¹) ^ 2 =
      C (lam ^ 2) * rescale c (wr Finset.univ * (wr ∅)⁻¹ -
        wr {0} * wr {1} * ((wr ∅)⁻¹) ^ 2) by
    simp only [map_sub, map_mul, map_pow, pow_one]
    ring]
  rw [coeff_C_mul, coeff_rescale]
  ring

end TiltedIsing.Impl.RG
