-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeMixedBubble
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellFourierPair
import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSymmetry
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-! # Localized determinant reduction on the general period lattice -/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Classical

namespace TiltedIsing.Impl.RG

/-- Unnormalized squared spatial Sobolev norm of a trigonometric polynomial
specified by its normalized Fourier coefficients. -/
noncomputable def referenceLatticeSourceH2Sq (B : Matrix (Fin 2) (Fin 2) ℝ)
    (A : (ℤ × ℤ) →₀ ℂ) : ℝ :=
  referenceLatticeVolume B * A.sum (fun p a =>
    (1 + momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2) ^ 2 * ‖a‖ ^ 2)

/-- The retained Fourier matrix of a shell band followed by multiplication
by a field with the indicated normalized Fourier coefficients. -/
noncomputable def referenceLatticeChiralBandMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M : ℤ)
    (a : (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  fun i j =>
    let k := (referenceLatticeModeEnumeration χ B hB N i).1
    let l := (referenceLatticeModeEnumeration χ B hB N j).1
    referenceLatticeMixedCutoffPropagator χ B M N ω k * a (k - l)

/-- The carrier product with the Fourier integral of the field as source.
The integral coefficients are the area times the normalized coefficients. -/
noncomputable def referenceLatticeChiralSourceMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  referenceLatticeTorusCovarianceMatrix χ B hB N ω *
    referenceLatticeTorusMultiplicationMatrix χ B hB N
      (fun p => (referenceLatticeVolume B : ℂ) * A p)

/-- Statement, T1, 
The profile and compact family of unit-volume shapes are fixed before the
constant. The periods are `Real.sqrt V • S` for each physical area `V ≥ 1`.
The cutoff, chirality, and finite Fourier polynomial are arbitrary.
The source argument uses integral Fourier coefficients and the right side
uses the unnormalized spatial squared Sobolev norm and the physical area. -/
def ReferenceLatticeChiralPartitionH2Bound (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ V : ℝ, 1 ≤ V →
    let B := Real.sqrt V • S
    ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ),
      ‖referenceLatticeTorusChiralPartition χ B hB N ω
          (fun p => (V : ℂ) * A p)‖ ≤
        Real.exp (C * referenceLatticeSourceH2Sq B A + C * V)

private theorem charpoly_roots_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) : (R ^ 2).charpoly.roots = R.charpoly.roots.map (fun z => z ^ 2) := by
  let s := R.charpoly.roots
  have hsplit := IsAlgClosed.splits R.charpoly
  have hcard : s.card = Fintype.card ι := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hsign (x : ℂ) (u : Multiset ℂ) :
      (u.map fun z => -x - z).prod = (-1) ^ u.card * (u.map fun z => x + z).prod := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons z u ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]
        ring
  have hadd (x : ℂ) : (Matrix.scalar ι x + R).det = (s.map fun z => x + z).prod := by
    have he := hsplit.eval_eq_prod_roots_of_monic R.charpoly_monic (-x)
    change _ = (s.map fun z => -x - z).prod at he
    rw [Matrix.eval_charpoly, map_neg,
      show -(Matrix.scalar ι x) - R = -(Matrix.scalar ι x + R) by abel,
      Matrix.det_neg, hsign, hcard] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he
  have hpoly : (R ^ 2).charpoly =
      ((s.map fun z => z ^ 2).map fun z => Polynomial.X - Polynomial.C z).prod := by
    apply Polynomial.funext
    intro y
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
    have hmul : Matrix.scalar ι (x ^ 2) - R ^ 2 =
        (Matrix.scalar ι x - R) * (Matrix.scalar ι x + R) := by
      rw [sub_mul, mul_add, mul_add, ← (Matrix.scalar ι).map_mul, ← pow_two, pow_two R]
      rw [Matrix.scalar_comm x (Commute.all x) R]
      abel
    rw [Matrix.eval_charpoly, hmul, Matrix.det_mul, ← Matrix.eval_charpoly,
      hsplit.eval_eq_prod_roots_of_monic R.charpoly_monic, hadd, ← Multiset.prod_map_mul]
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_apply,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    ring
  rw [hpoly, Polynomial.roots_multiset_prod_X_sub_C]

/-- The signed quadratic eigenvalue sum is the trace of the squared matrix,
with every characteristic root counted with multiplicity. -/
theorem referenceLattice_trace_sq_eq_sum_roots_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) :
    (R ^ 2).trace = (R.charpoly.roots.map fun z => z ^ 2).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_roots_sq]

/-- The localized operator estimates expressed as
the spectral budgets used in the determinant reduction. The localized input
coefficients need only be specified on the retained difference set.
The low estimate is for the resolvent-corrected low operator, the middle
estimate gives the contraction and signed quadratic control, and the last
estimate is the cubic eigenvalue budget supplied by a Schatten-three bound. -/
def ReferenceLatticeChiralDeterminantEstimates (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
    ∀ (hB : (t • S).det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ),
      let B := t • S
      let E := referenceLatticeSourceH2Sq B A + referenceLatticeVolume B
      ∃ (n : ℕ) (M : Fin n → ℤ) (a : Fin n → (ℤ × ℤ) → ℂ),
        let R := ∑ q, referenceLatticeChiralBandMatrix χ B hB N ω (M q) (a q)
        let L := referenceLatticeChiralSourceMatrix χ B hB N ω A - R
        let T := (1 - R)⁻¹ * L
        ((T.charpoly.roots.map fun z => ‖z‖).sum ≤ C * E) ∧
        (‖R‖ ≤ 1 / 4 ∧ ‖(R ^ 2).trace‖ ≤ C * E) ∧
        ((R.charpoly.roots.map fun z => ‖z‖ ^ 3).sum ≤ C * E)

private theorem norm_one_sub_le_exp_norm (z : ℂ) :
    ‖1 - z‖ ≤ Real.exp ‖z‖ :=
  (norm_sub_le _ _).trans (by simpa [add_comm] using Real.add_one_le_exp ‖z‖)

private theorem norm_one_sub_le_exp_quadratic (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    ‖1 - z‖ ≤ Real.exp (-z.re - (z ^ 2).re / 2 + ‖z‖ ^ 3) := by
  have hz' : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have hlog := Complex.norm_log_sub_logTaylor_le 2 hz'
  have hTaylor : Complex.logTaylor 3 (-z) = -z - z ^ 2 / 2 := by
    norm_num [Complex.logTaylor, Finset.sum_range_succ]
    ring
  have hinv : (1 - ‖z‖)⁻¹ ≤ 3 :=
    by rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) (by norm_num : 0 < (3 : ℝ))]; linarith
  have hrem : ‖Complex.log (1 - z) - (-z - z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
    rw [hTaylor, norm_neg, ← sub_eq_add_neg] at hlog
    norm_num at hlog
    exact hlog.trans (by
      calc
        _ ≤ ‖z‖ ^ 3 * 3 / 3 := by gcongr
        _ = _ := by ring)
  have hne : 1 - z ≠ 0 := by
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hz
    norm_num at hz
  rw [← Complex.exp_log hne, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre := (le_abs_self _).trans (Complex.abs_re_le_norm
    (Complex.log (1 - z) - (-z - z ^ 2 / 2)))
  have hdiv : (z ^ 2 / 2).re = (z ^ 2).re / 2 := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℂ) by norm_num]
    simp [Complex.mul_re, div_eq_mul_inv]
  rw [Complex.sub_re, Complex.sub_re, Complex.neg_re, hdiv] at hre
  linarith [hre.trans hrem]

private theorem norm_det_one_sub_le_exp_of_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (f : ℂ → ℝ)
    (h : ∀ z ∈ R.charpoly.roots, ‖1 - z‖ ≤ Real.exp (f z)) :
    ‖(1 - R).det‖ ≤ Real.exp (R.charpoly.roots.map f).sum := by
  have heval : (1 - R).det = (R.charpoly.roots.map fun z => 1 - z).prod := by
    rw [← show R.charpoly.eval 1 = (1 - R).det by simp [Matrix.eval_charpoly]]
    exact (IsAlgClosed.splits R.charpoly).eval_eq_prod_roots_of_monic R.charpoly_monic 1
  rw [heval]
  generalize R.charpoly.roots = s at h ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, Real.exp_add]
      exact mul_le_mul (h z (Multiset.mem_cons_self _ _))
        (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)) (norm_nonneg _) (Real.exp_pos _).le

/-- Central inversion cancels the linear trace of each high band for any
multiplication field. Only its zero Fourier coefficient occurs on the diagonal. -/
theorem referenceLatticeChiralBandMatrix_trace_eq_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M : ℤ) (a : (ℤ × ℤ) → ℂ) :
    (referenceLatticeChiralBandMatrix χ B hB N ω M a).trace = 0 := by
  let e := referenceLatticeModeEnumeration χ B hB N
  let inv := referenceLatticeRetainedInversion χ B hB N
  let f := fun k : ReferenceLatticeRetainedMode χ B hB N =>
    referenceLatticeMixedCutoffPropagator χ B M N ω k.1 * a 0
  have htrace : (referenceLatticeChiralBandMatrix χ B hB N ω M a).trace = ∑ k, f k := by
    rw [← e.sum_comp f]
    simp [Matrix.trace, Matrix.diag, referenceLatticeChiralBandMatrix, f, e]
  have hneg (k) : f (inv k) = -f k := by
    change referenceLatticeMixedCutoffPropagator χ B M N ω
      (referenceLatticeInversion k.1) * a 0 = -(referenceLatticeMixedCutoffPropagator χ B M N ω
        k.1 * a 0)
    simp [referenceLatticeMixedCutoffPropagator, referenceLatticeShellPropagator_inversion,
      Finset.sum_neg_distrib]
  have hsum := Equiv.sum_comp inv f
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  rw [htrace]
  linear_combination -(1 / 2 : ℂ) * hsum

private theorem norm_le_norm_of_mem_matrix_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) {z : ℂ} (hz : z ∈ R.charpoly.roots) : ‖z‖ ≤ ‖R‖ := by
  have hmem : z ∈ spectrum ℂ R := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots R.charpoly_monic.ne_zero).mp hz)
  cases isEmpty_or_nonempty ι with
  | inl h =>
      have heval : R.charpoly.eval z = 1 := by rw [Matrix.eval_charpoly, Matrix.det_isEmpty]
      have hroot : R.charpoly.eval z = 0 := (Polynomial.mem_roots R.charpoly_monic.ne_zero).mp hz
      exact False.elim (one_ne_zero (heval.symm.trans hroot))
  | inr h =>
      exact spectrum.norm_le_norm_of_mem hmem

private theorem matrix_isUnit_det_one_sub_of_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (hR : ‖R‖ ≤ 1 / 4) : IsUnit (1 - R).det := by
  by_contra hu
  have hroot : R.charpoly.IsRoot 1 := by
    change R.charpoly.eval 1 = 0
    simpa [Matrix.eval_charpoly, isUnit_iff_ne_zero] using hu
  have hm := (Polynomial.mem_roots R.charpoly_monic.ne_zero).mpr hroot
  have hb := (norm_le_norm_of_mem_matrix_roots R hm).trans hR
  norm_num at hb

private theorem norm_det_one_sub_le_exp_of_trace_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℂ)
    (hR : ‖R‖ ≤ 1 / 4) (htrace : R.trace = 0) :
    ‖(1 - R).det‖ ≤ Real.exp (‖(R.charpoly.roots.map fun z => z ^ 2).sum‖ / 2 +
      (R.charpoly.roots.map fun z => ‖z‖ ^ 3).sum) := by
  apply (norm_det_one_sub_le_exp_of_roots R
    (fun z => -z.re - (z ^ 2).re / 2 + ‖z‖ ^ 3) ?_).trans
  · apply Real.exp_le_exp.mpr
    have hsum : (R.charpoly.roots.map fun z => -z.re - (z ^ 2).re / 2 + ‖z‖ ^ 3).sum =
        -R.trace.re - ((R.charpoly.roots.map fun z => z ^ 2).sum).re / 2 +
        (R.charpoly.roots.map fun z => ‖z‖ ^ 3).sum := by
      rw [Matrix.trace_eq_sum_roots_charpoly]
      generalize R.charpoly.roots = s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
          rw [add_comm (-_ - _ / 2 + _)]
          linear_combination ih
    rw [hsum, htrace, Complex.zero_re, neg_zero, zero_sub]
    have h := (neg_le_abs _).trans
      (Complex.abs_re_le_norm (R.charpoly.roots.map fun z => z ^ 2).sum)
    linarith
  · intro z hz
    apply norm_one_sub_le_exp_quadratic
    exact (norm_le_norm_of_mem_matrix_roots R hz).trans hR

/-- The estimate bundle implies the T1 bound, by the determinant
factorization. -/
theorem referenceLatticeChiralPartition_le_exp_H2_of_estimates
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (h : ReferenceLatticeChiralDeterminantEstimates χ K) :
    ReferenceLatticeChiralPartitionH2Bound χ K := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨(5 / 2) * C, by positivity, ?_⟩
  intro S hS V hV B hB N ω A
  let t := Real.sqrt V
  have ht : 1 ≤ t := by
    simpa [t] using Real.sqrt_le_sqrt hV
  have harea : referenceLatticeVolume B = V := by
    change referenceLatticeVolume (t • S) = V
    rw [referenceLatticeVolume_dilate, hvol S hS, mul_one, Real.sq_sqrt (by linarith)]
  let E := referenceLatticeSourceH2Sq B A + referenceLatticeVolume B
  obtain ⟨n, M, a, hlow, ⟨hR, hquad⟩, hcubic⟩ := h S hS t ht hB N ω A
  let R := ∑ q, referenceLatticeChiralBandMatrix χ B hB N ω (M q) (a q)
  let X := referenceLatticeChiralSourceMatrix χ B hB N ω A
  let T := (1 - R)⁻¹ * (X - R)
  change (T.charpoly.roots.map fun z => ‖z‖).sum ≤ C * E at hlow
  change ‖R‖ ≤ 1 / 4 at hR
  change ‖(R ^ 2).trace‖ ≤ C * E at hquad
  change (R.charpoly.roots.map fun z => ‖z‖ ^ 3).sum ≤ C * E at hcubic
  have hunit := matrix_isUnit_det_one_sub_of_norm R hR
  have hfactor : 1 - X = (1 - R) * (1 - T) := by
    dsimp only [T]
    rw [mul_sub, mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hunit]
    abel
  have htrace : R.trace = 0 := by
    dsimp only [R]
    rw [Matrix.trace_sum]
    simp [referenceLatticeChiralBandMatrix_trace_eq_zero]
  rw [referenceLattice_trace_sq_eq_sum_roots_sq] at hquad
  have hr := (norm_det_one_sub_le_exp_of_trace_zero R hR htrace).trans
    (Real.exp_le_exp.mpr (show _ ≤ (3 / 2) * C * E by linarith))
  have hlt := (norm_det_one_sub_le_exp_of_roots T (fun z => ‖z‖)
    (fun z _ => norm_one_sub_le_exp_norm z)).trans (Real.exp_le_exp.mpr hlow)
  rw [← harea, referenceLatticeTorusChiralPartition_eq_det]
  change ‖(1 - X).det‖ ≤ _
  rw [hfactor, Matrix.det_mul, norm_mul]
  refine (mul_le_mul hr hlt (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [E]
  ring_nf
  exact le_rfl

end TiltedIsing.Impl.RG
