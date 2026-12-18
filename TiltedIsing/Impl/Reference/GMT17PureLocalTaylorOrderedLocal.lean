-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalForm
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalForm
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import Mathlib.Tactic

/-! # Exact local polynomial with spatially ordered Taylor words

The permutation sign is included in both branches. The local range
argument is stable under this sign, and averaging restores translation
invariance on the retained modes.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann

variable (c0 L : ℝ) {N : ℕ} (rank : TaylorTrimLeg N → ℕ)

private theorem anchoredAverage_trimOrderedBasis_mem_range
    (hL : L ≠ 0) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (Y : Algebra (taylorJetDim N))
    (hY : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).coord S Y ≠ 0) :
    anchoredAverage c0 L N (taylorTrimLinearOrdered c0 L k rank true (monomialBasis (taylorJetDim N) S)) ∈
      (localJetPolynomial c0 L).range := by
  have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) :
      2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁, h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
  rw [taylorTrimLinearOrdered, Module.Basis.constr_basis]
  simp only [ite_true, map_smul]
  apply (localJetPolynomial c0 L).range.smul_mem
  have hlen : (taylorTrimOrderedBasisWord rank S).length = S.card := by simp [taylorTrimOrderedBasisWord]
  have hw : ∀ (word : List (TaylorTrimLeg N)), taylorTrimOrderedBasisWord rank S = word →
      anchoredAverage c0 L N (taylorTrimWord c0 L k word).1 ∈
        (localJetPolynomial c0 L).range := by
    intro word hword
    cases word with
    | nil =>
      rw [hword] at hlen
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hlen.symm
      exact (hS (hS0 ▸ hscalar)).elim
    | cons a rest =>
      cases rest with
      | nil => simp [taylorTrimWord]
      | cons b rest =>
        cases rest with
        | nil =>
          have hnz : (monomialBasis (taylorJetDim N)).repr
              (([a,b].map TaylorTrimLeg.field).prod) S ≠ 0 := by
            rw [← hword, taylorTrimOrderedBasisWord_prod, map_smul, Finsupp.smul_apply,
              Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)) with h | h <;> simp [h]
          obtain ⟨hinj, he⟩ := coord_taylorWord_ne_zero_support [a,b] S hnz
          have hab : a.index ≠ b.index := by
            intro h
            have h' := @hinj 0 1 h
            exact (by decide : (0 : Fin 2) ≠ 1) h'
          have he' : S = {a.index,b.index} := by
            rw [← he]
            ext i
            simp [Fin.exists_fin_succ, eq_comm]
          obtain ⟨hc, hd⟩ := taylorJetPair_labels_of_chiral_invariant Y hY a b hab (he' ▸ hS)
          exact anchoredAverage_trimPair_mem_range c0 L hL hN hg k a b hc hd
        | cons d rest =>
          cases rest with
          | nil => simp [taylorTrimWord]
          | cons e rest =>
            cases rest with
            | nil => exact anchoredAverage_trimQuartic_mem_range c0 L hL hN hgrid k a b d e
            | cons v rest => simp [taylorTrimWord]
  exact hw _ rfl

/-- The signed local branch itself is a finite local polynomial.
Its coefficients can therefore be recovered by the local momentum
readouts before estimating the Taylor remainder. -/
theorem taylorJetReadout_averagedOrderedLocal_eq_of_chiral_invariant
    (hL : 0 < L) (hN : 0 < N) (k : ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (Y : Algebra (taylorJetDim N))
    (hch : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0) :
    ∃ r : LocalValues,
      taylorGridAverage c0 L N (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k rank true Y)) =
        localValuesPolynomial c0 L r := by
  classical
  let R := (localJetPolynomial c0 L).range
  let A := anchoredAverage c0 L N
  have hloc : A (taylorTrimLinearOrdered c0 L k rank true Y) ∈ R := by
    rw [← (monomialBasis (taylorJetDim N)).sum_repr Y, map_sum, map_sum]
    apply Submodule.sum_mem R
    intro S _
    simp only [map_smul]
    by_cases hS : (monomialBasis (taylorJetDim N)).coord S Y = 0
    · rw [← Module.Basis.coord_apply, hS, zero_smul]
      exact R.zero_mem
    · exact R.smul_mem _ (anchoredAverage_trimOrderedBasis_mem_range c0 L rank hL.ne' hN hgrid k Y hch hscalar S hS)
  have h := R.smul_mem (((L : ℂ)^2)⁻¹) hloc
  have hL' : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  simp only [A, anchoredAverage, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, smul_smul, inv_mul_cancel₀ hL', one_smul] at h
  obtain ⟨v, hv⟩ := h
  rw [localJetPolynomial_apply] at hv
  exact ⟨⟨v.1, v.2.1, v.2.2⟩, hv.symm⟩

/-- For a scalar-free, chirally neutral input fixed by grid averaging,
the retained Taylor decomposition uses an exact local polynomial and
the averaged irrelevant representative. -/
theorem retainedTaylorJetReadout_eq_orderedRemainder_add_local_of_invariant
    (hc : 0 < c0) (hL : 0 < L) (hN : 0 < N) (k : ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (Y : Algebra (taylorJetDim N))
    (hY : taylorJetGridAverage N Y = Y)
    (hch : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0) :
    ∃ r : LocalValues, retainedTaylorJetReadout c0 L N k Y =
      projectPureLocalModes (lowShellModes c0 L (k+1))
        (taylorJetReadout c0 L N (taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k rank false Y)) +
          localValuesPolynomial c0 L r) := by
  obtain ⟨r, hr⟩ := taylorJetReadout_averagedOrderedLocal_eq_of_chiral_invariant
    c0 L rank hL hN k hgrid Y hch hscalar
  refine ⟨r, ?_⟩
  have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) :
      2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁, h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
  calc
    retainedTaylorJetReadout c0 L N k Y =
      retainedTaylorJetReadout c0 L N k (taylorJetGridAverage N Y) := by rw [hY]
    _ = taylorGridAverage c0 L N (retainedTaylorJetReadout c0 L N k Y) :=
      retainedTaylorJetReadout_gridAverage c0 L hN k Y
    _ = _ := by
      rw [← retainedTaylorJetReadout_taylorTrimLinearOrdered c0 hc hL hN hg k rank Y]
      simp only [retainedTaylorJetReadout, AlgHom.comp_apply, map_add,
        ← projectPureLocalModes_taylorGridAverage, hr, add_comm, taylorJetReadout_gridAverage c0 L hN]

end TiltedIsing.Impl.Reference.GMT20Parameters
