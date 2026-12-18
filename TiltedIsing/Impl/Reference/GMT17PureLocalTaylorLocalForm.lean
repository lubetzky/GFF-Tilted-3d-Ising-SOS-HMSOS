-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPairAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuarticAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorProjectedAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalFiniteResidual
import Mathlib.Tactic

/-! # The signed local form on the retained shell

The averaged anchored quadratic and quartic are in the linear range
of the local value, gradient and quartic insertions. This is the exact
local-polynomial identification before comparing the finite-volume jets
with their bulk limits, GMT20 Appendix B.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann

variable (c0 L : ℝ) {N : ℕ}

private abbrev LocalJetData := (ℤˣ → ℂ) × (ℤˣ → ℂ × ℂ) × ℂ

private noncomputable def localJetPolynomial :
    LocalJetData →ₗ[ℂ] Alg (irDim c0 L) := by
  let x (n : ℤ × ℤ) : ℂ := (adaptedMode L n).1
  let y (n : ℤ × ℤ) : ℂ := (adaptedMode L n).2
  let coefficient (n : ℤ × ℤ) (w : ℤˣ) : LocalJetData →ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 w + x n * (v.2.1 w).1 + y n * (v.2.1 w).2
      map_add' := fun v v' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  exact (((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c0 L, ∑ w : ℤˣ,
    (coefficient n w).smulRight (phiMode c0 L true n w * phiMode c0 L false n w)) +
    (LinearMap.snd ℂ (ℤˣ → ℂ × ℂ) ℂ ∘ₗ
      LinearMap.snd ℂ (ℤˣ → ℂ) ((ℤˣ → ℂ × ℂ) × ℂ)).smulRight (localQuartic c0 L)

private theorem localJetPolynomial_apply (v : LocalJetData) :
    localJetPolynomial c0 L v = localValuesPolynomial c0 L ⟨v.1, v.2.1, v.2.2⟩ := by
  simp [localJetPolynomial, localValuesPolynomial, localQuadratic,
    LinearMap.smulRight_apply, LinearMap.sum_apply]

private noncomputable def anchoredAverage (N : ℕ) :
    Algebra (taylorJetDim N) →ₗ[ℂ] Alg (irDim c0 L) :=
  (L : ℂ)^2 • (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap

private theorem anchoredAverage_pair_mem_range (hL : L ≠ 0)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (w : ℤˣ) (j : Fin N × Fin N) (p : Bool) (a b : TaylorJetOrder)
    (horder :
      (a = 0 ∧ b = 0) ∨ (a = (1, 0) ∧ b = 0) ∨ (a = (0, 1) ∧ b = 0) ∨
        (a = 0 ∧ b = (1, 0)) ∨ (a = 0 ∧ b = (0, 1))) :
    anchoredAverage c0 L N
      (taylorJetGenerator N p ((j,w), a) * taylorJetGenerator N (!p) ((j,w), b)) ∈
      (localJetPolynomial c0 L).range := by
  classical
  have hpos (a b : TaylorJetOrder) (hord :
      (a = 0 ∧ b = 0) ∨ (a = (1, 0) ∧ b = 0) ∨ (a = (0, 1) ∧ b = 0) ∨
        (a = 0 ∧ b = (1, 0)) ∨ (a = 0 ∧ b = (0, 1))) :
      anchoredAverage c0 L N
        (taylorJetGenerator N true ((j,w), a) * taylorJetGenerator N false ((j,w), b)) ∈
        (localJetPolynomial c0 L).range := by
    let ν (v : ℤˣ) : ℂ := if v = w ∧ a = 0 ∧ b = 0 then 1 else 0
    let γ (v : ℤˣ) : ℂ × ℂ :=
      (if v = w ∧ (a = (1, 0) ∨ b = (1, 0)) then 1 else 0,
        if v = w ∧ (a = (0, 1) ∨ b = (0, 1)) then 1 else 0)
    refine ⟨⟨ν, γ, 0⟩, ?_⟩
    rw [localJetPolynomial_apply]
    simpa only [anchoredAverage, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, localValuesPolynomial, zero_smul, add_zero]
      using (taylorGridAverage_jetPair_localQuadratic c0 L hL hN hgrid w j a b hord).symm
  cases p
  · simp only [Bool.not_false]
    have hanti : taylorJetGenerator N false ((j,w), a) * taylorJetGenerator N true ((j,w), b) =
        -(taylorJetGenerator N true ((j,w), b) * taylorJetGenerator N false ((j,w), a)) := by
      apply eq_neg_of_add_eq_zero_left
      exact ExteriorAlgebra.ι_add_mul_swap _ _
    rw [hanti, map_neg]
    apply (localJetPolynomial c0 L).range.neg_mem
    apply hpos
    tauto
  · exact hpos a b horder

private theorem anchoredAverage_trimPair_mem_range (hL : L ≠ 0)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (k : ℕ) (a b : TaylorTrimLeg N) (hcolor : a.plus ≠ b.plus)
    (hchir : a.site.1.2 = b.site.1.2) :
    anchoredAverage c0 L N (taylorTrimWord c0 L k [a,b]).1 ∈
      (localJetPolynomial c0 L).range := by
  let R := (localJetPolynomial c0 L).range
  let A := anchoredAverage c0 L N
  have hplus : b.plus = !a.plus := by cases ha : a.plus <;> cases hb : b.plus <;> simp_all
  have H (o : TaylorJetOrder) (ho :
      (a.order = 0 ∧ o = 0) ∨ (a.order = (1, 0) ∧ o = 0) ∨ (a.order = (0, 1) ∧ o = 0) ∨
        (a.order = 0 ∧ o = (1, 0)) ∨ (a.order = 0 ∧ o = (0, 1))) :
      A (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2),o)) ∈ R := by
    rw [hplus, ← hchir]
    exact anchoredAverage_pair_mem_range c0 L hL hN hgrid _ _ _ _ _ ho
  change A _ ∈ R
  simp only [taylorTrimWord]
  split_ifs with h₂ h₁ hx hy
  · simp only [taylorTrimAnchorField, taylorTrimSlopeField, TaylorTrimLeg.anchorAt, TaylorTrimLeg.field,
      directionalJetOne, mul_add, mul_smul_comm, map_add, map_smul]
    apply R.add_mem
    · apply R.smul_mem
      exact H b.order (Or.inl h₂)
    · apply R.smul_mem
      apply R.smul_mem
      apply R.add_mem
      · exact R.smul_mem _ (H (1,0) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₂.1, rfl⟩)))))
      · exact R.smul_mem _ (H (0,1) (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₂.1, rfl⟩)))))
  · simp only [taylorTrimAnchorField, TaylorTrimLeg.anchorAt, TaylorTrimLeg.field, mul_smul_comm, map_smul]
    apply R.smul_mem
    rcases h₁.2 with ht | ht
    · exact H b.order (Or.inr (Or.inl ⟨ht, h₁.1⟩))
    · exact H b.order (Or.inr (Or.inr (Or.inl ⟨ht, h₁.1⟩)))
  · simp only [taylorTrimAnchorField, TaylorTrimLeg.anchorAt, TaylorTrimLeg.field, mul_smul_comm, map_smul]
    apply R.smul_mem
    exact H b.order (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  · simp only [taylorTrimAnchorField, TaylorTrimLeg.anchorAt, TaylorTrimLeg.field, mul_smul_comm, map_smul]
    apply R.smul_mem
    exact H b.order (Or.inr (Or.inr (Or.inr (Or.inr hy))))
  · rw [map_zero]
    exact R.zero_mem

private theorem anchoredAverage_trimQuartic_mem_range (hL : L ≠ 0)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (a b d e : TaylorTrimLeg N) :
    anchoredAverage c0 L N (taylorTrimWord c0 L k [a,b,d,e]).1 ∈
      (localJetPolynomial c0 L).range := by
  let R := (localJetPolynomial c0 L).range
  let A := anchoredAverage c0 L N
  change A _ ∈ R
  simp only [taylorTrimWord]
  split_ifs with h
  · let f : Fin 4 → Bool × ℤˣ := ![(a.plus, a.site.1.2), (b.plus, b.site.1.2),
        (d.plus, d.site.1.2), (e.plus, e.site.1.2)]
    obtain ⟨z, hz⟩ := taylorGridAverage_jetQuartic_eq_smul c0 L hL hN hgrid a.point f
    have hjet (p : TaylorTrimLeg N) (hp : p.order = 0) :
        taylorJetGenerator N p.plus ((a.point,p.site.1.2),p.order) =
          taylorJetGenerator N p.plus ((a.point,p.site.1.2),0) := by rw [hp]
    have hanch :
        a.field = taylorJetGenerator N a.plus ((a.point,a.site.1.2),0) := by
      unfold TaylorTrimLeg.field
      congr 1
      exact Prod.ext (Prod.ext rfl rfl) h.2.2.2
    simp only [taylorTrimAnchorField, TaylorTrimLeg.anchorAt, TaylorTrimLeg.field,
      mul_smul_comm, smul_mul_assoc, map_smul]
    apply R.smul_mem
    apply R.smul_mem
    apply R.smul_mem
    change A (a.field * _ * _ * _) ∈ R
    rw [hanch, hjet b h.1, hjet d h.2.1, hjet e h.2.2.1]
    refine ⟨⟨0, 0, z⟩, ?_⟩
    rw [localJetPolynomial_apply]
    have hzero : localQuadratic c0 L 0 0 = 0 := by simp [localQuadratic]
    rw [localValuesPolynomial, hzero, zero_add]
    simpa [f, A, anchoredAverage, List.ofFn_succ, ← mul_assoc] using hz.symm
  · rw [map_zero]
    exact R.zero_mem

private theorem anchoredAverage_trimBasis_mem_range
    (hL : L ≠ 0) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (Y : Algebra (taylorJetDim N))
    (hY : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).coord S Y ≠ 0) :
    anchoredAverage c0 L N (taylorTrimLinear c0 L k true (monomialBasis (taylorJetDim N) S)) ∈
      (localJetPolynomial c0 L).range := by
  have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) :
      2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁, h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
  simp only [taylorTrimLinear, Module.Basis.constr_basis, ite_true]
  have hlen : (taylorTrimBasisWord S).length = S.card := by simp [taylorTrimBasisWord]
  have hw : ∀ (word : List (TaylorTrimLeg N)), taylorTrimBasisWord S = word →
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
            rw [← hword, taylorTrimBasisWord_prod, Module.Basis.repr_self]
            simp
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
theorem taylorJetReadout_averagedLocal_eq_of_chiral_invariant
    (hL : 0 < L) (hN : 0 < N) (k : ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (Y : Algebra (taylorJetDim N))
    (hch : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0) :
    ∃ r : LocalValues,
      taylorGridAverage c0 L N (taylorJetReadout c0 L N (taylorTrimLinear c0 L k true Y)) =
        localValuesPolynomial c0 L r := by
  classical
  let R := (localJetPolynomial c0 L).range
  let A := anchoredAverage c0 L N
  have hloc : A (taylorTrimLinear c0 L k true Y) ∈ R := by
    rw [← (monomialBasis (taylorJetDim N)).sum_repr Y, map_sum, map_sum]
    apply Submodule.sum_mem R
    intro S _
    simp only [map_smul]
    by_cases hS : (monomialBasis (taylorJetDim N)).coord S Y = 0
    · rw [← Module.Basis.coord_apply, hS, zero_smul]
      exact R.zero_mem
    · exact R.smul_mem _ (anchoredAverage_trimBasis_mem_range c0 L hL.ne' hN hgrid k Y hch hscalar S hS)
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
theorem retainedTaylorJetReadout_eq_averagedRemainder_add_local_of_invariant
    (hc : 0 < c0) (hL : 0 < L) (hN : 0 < N) (k : ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (Y : Algebra (taylorJetDim N))
    (hY : taylorJetGridAverage N Y = Y)
    (hch : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0) :
    ∃ r : LocalValues, retainedTaylorJetReadout c0 L N k Y =
      projectPureLocalModes (lowShellModes c0 L (k+1))
        (taylorJetReadout c0 L N (taylorJetGridAverage N (taylorTrimLinear c0 L k false Y)) +
          localValuesPolynomial c0 L r) := by
  obtain ⟨r, hr⟩ := taylorJetReadout_averagedLocal_eq_of_chiral_invariant
    c0 L hL hN k hgrid Y hch hscalar
  refine ⟨r, ?_⟩
  have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) :
      2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁, h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
  rw [retainedTaylorJetReadout_averagedTrim_of_invariant c0 L hc hL hN k hg Y hY]
  simp only [retainedTaylorJetReadout, AlgHom.comp_apply, map_add]
  rw [taylorJetReadout_gridAverage c0 L hN, hr, add_comm]

end TiltedIsing.Impl.Reference.GMT20Parameters
