-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedCovariance
public import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Tactic

/-! # The Gram--Hadamard bound for the Wick weights 

A Wick contraction of `2p` legs of a word, `p` of them of type `φ^-` and `p` of type `φ^+`, has
the weight `det [C_j(x_l, y_k)]_{l,k ≤ p}` of the position-space covariance
`C_j(x,y) = Σ_a g_a J(φ^-_a) J'(φ^+_a)` (`stagedCovPair`) of the jets at the positions. The
determinant is bounded by the product of the `ℓ²(|g|)`-norms of the rows and columns
(Hadamard's inequality for the Gram matrix of two families of vectors, `gramHadamardNode`;
Gawedzki--Kupiainen 1985, Lesniewski 1987, Feldman--Knoerrer--Trubowitz), which by the covariance
constant `A` (`stagedJet_normSq_le`) is `(A s)^p (2 s)^{|α|}`, uniformly in `p`: the combinatorial
factor of the Pfaffian expansion `(2p-1)!!` is absent. -/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- **Gram--Hadamard for the covariance weights** (PROVEN): the determinant of the pairings of
`p` jets of colour `φ^-` with `p` jets of colour `φ^+` by a diagonal covariance `g` is bounded by
the product of the weighted `ℓ²` norms of the jets. -/
theorem norm_det_stagedCovPair_le {m p : ℕ} (g : Fin m → ℂ) (J J' : Fin p → Gen m) :
    ‖(Matrix.of fun l k : Fin p => stagedCovPair g (J l) (J' k)).det‖ ≤
      (∏ l, Real.sqrt (∑ i, ‖g i‖ * ‖J l (phiIdx i false)‖ ^ 2)) *
        ∏ k, Real.sqrt (∑ i, ‖g i‖ * ‖J' k (phiIdx i true)‖ ^ 2) := by
  let u : Fin p → EuclideanSpace ℂ (Fin m) := fun l =>
    WithLp.toLp 2 (fun i => (starRingEnd ℂ) (J l (phiIdx i false)) * (Real.sqrt ‖g i‖ : ℂ))
  let v : Fin p → EuclideanSpace ℂ (Fin m) := fun k =>
    WithLp.toLp 2 (fun i => (g i / (Real.sqrt ‖g i‖ : ℂ)) * J' k (phiIdx i true))
  have hent : ∀ l k, ⟪u l, v k⟫_ℂ = stagedCovPair g (J l) (J' k) := by
    intro l k
    simp only [stagedCovPair, PiLp.inner_apply, u, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    by_cases hg : g i = 0
    · simp [hg]
    · have hs : (Real.sqrt ‖g i‖ : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (norm_pos_iff.2 hg)).ne'
      field_simp
  have hu : ∀ l, ‖u l‖ = Real.sqrt (∑ i, ‖g i‖ * ‖J l (phiIdx i false)‖ ^ 2) := by
    intro l
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    ring
  have hv : ∀ k, ‖v k‖ = Real.sqrt (∑ i, ‖g i‖ * ‖J' k (phiIdx i true)‖ ^ 2) := by
    intro k
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (norm_nonneg _)]
    by_cases hg : ‖g i‖ = 0
    · simp [hg]
    · field_simp
  have h := gramHadamardNode p u v
  simp only [hent] at h
  simpa only [hu, hv] using h

/-- **The Wick weight bound** (PROVEN, premise `‖z‖ ≤ 1/2`): the determinant of the shell
covariance pairings of `p` jets of colour `φ^-` at positions `x_l` with `p` jets of colour `φ^+`
at positions `y_k`, with coordinate derivative directions `dirs_l`, `dirs'_k`, is at most
`(A s)^p ∏_l (2s)^{|dirs_l|} ∏_k (2s)^{|dirs'_k|}`, `s = 2^{-j}`, `A = 768/π²`, uniformly in the
window, in `j`, in the positions and in `p`. -/
theorem norm_det_stagedJets_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {p : ℕ}
    (x y : Fin p → ℝ × ℝ) (β β' : Fin p → Bool × Bool) (dirs dirs' : Fin p → List (ℝ × ℝ))
    (hd : ∀ l, ∀ v ∈ dirs l, v = (1, 0) ∨ v = (0, 1))
    (hd' : ∀ l, ∀ v ∈ dirs' l, v = (1, 0) ∨ v = (0, 1)) :
    ‖(Matrix.of fun l k : Fin p => stagedCovPair (stagedShellCov w j z)
        (stagedJet w (β l) (dirs l) (x l)) (stagedJet w (β' k) (dirs' k) (y k))).det‖ ≤
      (stagedCovConst * stagedScale j) ^ p *
        ((∏ l, (2 * stagedScale j) ^ (dirs l).length) *
          ∏ k, (2 * stagedScale j) ^ (dirs' k).length) := by
  have hA := stagedCovConst_pos
  have hs0 := stagedScale_pos j
  refine (norm_det_stagedCovPair_le _ _ _).trans ?_
  have hsq : ∀ (d : ℕ) (X : ℝ), X ≤ stagedCovConst * stagedScale j * (2 * stagedScale j) ^ (2 * d) →
      Real.sqrt X ≤ Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ d := by
    intro d X hX
    calc Real.sqrt X ≤ Real.sqrt (stagedCovConst * stagedScale j * (2 * stagedScale j) ^ (2 * d)) :=
          Real.sqrt_le_sqrt hX
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), pow_mul', Real.sqrt_sq (by positivity)]
  have h1 : ∀ l, Real.sqrt (∑ i, ‖stagedShellCov w j z i‖ *
      ‖stagedJet w (β l) (dirs l) (x l) (phiIdx i false)‖ ^ 2) ≤
      Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ (dirs l).length :=
    fun l => hsq _ _ (stagedJet_normSq_le w j hz (β l) (dirs l) (hd l) (x l) false)
  have h2 : ∀ k, Real.sqrt (∑ i, ‖stagedShellCov w j z i‖ *
      ‖stagedJet w (β' k) (dirs' k) (y k) (phiIdx i true)‖ ^ 2) ≤
      Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ (dirs' k).length :=
    fun k => hsq _ _ (stagedJet_normSq_le w j hz (β' k) (dirs' k) (hd' k) (y k) true)
  have hr := Real.sqrt_nonneg (stagedCovConst * stagedScale j)
  calc _ ≤ (∏ l, (Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ (dirs l).length)) *
        ∏ k, (Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ (dirs' k).length) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun l _ => h1 l)
          (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun k _ => h2 k)
          (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.prod_nonneg fun _ _ => by positivity)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have := Real.mul_self_sqrt (by positivity : 0 ≤ stagedCovConst * stagedScale j)
        calc _ = (Real.sqrt (stagedCovConst * stagedScale j) *
              Real.sqrt (stagedCovConst * stagedScale j)) ^ p *
              ((∏ l, (2 * stagedScale j) ^ (dirs l).length) *
                ∏ k, (2 * stagedScale j) ^ (dirs' k).length) := by ring
          _ = _ := by rw [this]

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
