-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPairSlope
public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetLog
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetCovariance
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import Mathlib.Tactic

/-! # Volume-normalized slope test in shell coordinates

The dimensionless retained pair is pulled back by the inverse jet
scaling before taking the physical slope. Multiplying by the
rescaled volume cancels both its inverse volume and its engineering
factor. The surviving test spends only a diameter moment.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- Taylor subtraction followed by the averaged physical second-slope
readout, with the input and volume both in shell-scale units. -/
noncomputable def normalizedTaylorSlopeReadout (c0 L : ℝ) (N k : ℕ)
    (rank : TaylorTrimLeg N → ℕ) (w : ℤˣ) :
    Algebra (taylorJetDim N) →ₗ[ℂ] ℂ :=
  (((L / (2 : ℝ)^k : ℝ) : ℂ)^2) •
    ((finiteSecondSlope c0 L w).comp ((taylorGridAverage c0 L N).comp
      ((taylorJetReadout c0 L N).toLinearMap.comp
        ((taylorTrimLinearOrdered c0 L k rank true).comp
          (siteScaleBy (fun i => (taylorJetGeneratorScale N k i)⁻¹)).toLinearMap))))

/-- The dimensionless coefficient of a two-field test is bounded by
the specified spare diameter weight, uniformly in volume and scale. -/
theorem norm_normalized_averaged_trimPair_slope_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N) (w : ℤˣ),
      a.point ∈ S → b.point ∈ S →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 →
      ‖((L / (2 : ℝ)^k : ℝ) : ℂ)^2 *
        (((taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ : ℝ) : ℂ) *
        finiteSecondSlope c0 L w (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (taylorTrimWord c0 L k [a,b]).1))‖ ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam
          (↑(S.image (scaleTorusPoint L N k)) :
            Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hbound⟩ := norm_finiteSecondSlope_averaged_trimPair_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch
  let d := (2 : ℝ)^k
  let E := Real.exp (κ * Real.sqrt (Metric.diam
    (↑(S.image (scaleTorusPoint L N k)) : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))
  let q := finiteSecondSlope c0 L w (taylorGridAverage c0 L N
    (taylorJetReadout c0 L N (taylorTrimWord c0 L k [a,b]).1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hscale := taylorJetFieldScale_mul k a.order b.order
  change taylorJetFieldScale k a.order * taylorJetFieldScale k b.order =
    d⁻¹ * d⁻¹^(taylorJetDegree a.order + taylorJetDegree b.order) at hscale
  change ‖((L / d : ℝ) : ℂ)^2 * _ * q‖ ≤ C * E
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hL.le hd.le), Real.norm_of_nonneg (by
      exact inv_nonneg.mpr (mul_nonneg (taylorJetFieldScale_pos _ _).le (taylorJetFieldScale_pos _ _).le))]
  have hq := hbound c0 hL hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch
  change ‖q‖ ≤ C / L^2 * (if a.order = 0 ∧ b.order = 0 then d else 1) * E at hq
  have hcancel (n : ℕ) (hn : n = 0 ∨ n = 1)
      (he : taylorJetDegree a.order + taylorJetDegree b.order = n)
      (hi : (if a.order = 0 ∧ b.order = 0 then d else 1) = if n = 0 then d else 1) :
      (L / d)^2 * (taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ *
        (C / L^2 * (if a.order = 0 ∧ b.order = 0 then d else 1) * E) = C * E := by
    rw [hscale, he, hi]
    rcases hn with rfl | rfl <;> simp only [pow_zero, pow_one, mul_one, ite_true, Nat.one_ne_zero, ite_false] <;>
      field_simp [hL.ne', hd.ne']
  have hpos : 0 ≤ (L / d)^2 * (taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ :=
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (mul_nonneg
      (taylorJetFieldScale_pos _ _).le (taylorJetFieldScale_pos _ _).le))
  have hzero : taylorJetDegree (0 : TaylorJetOrder) = 0 := rfl
  have hx : taylorJetDegree (1,0) = 1 := rfl
  have hy : taylorJetDegree (0,1) = 1 := rfl
  by_cases h0 : a.order = 0 ∧ b.order = 0
  · exact (mul_le_mul_of_nonneg_left hq hpos).trans_eq
      (hcancel 0 (Or.inl rfl) (by simp [h0.1, h0.2, hzero]) (by simp [h0]))
  have hone (h : taylorJetDegree a.order + taylorJetDegree b.order = 1) :
      (L / d)^2 * (taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ * ‖q‖ ≤ C * E :=
    (mul_le_mul_of_nonneg_left hq hpos).trans_eq (hcancel 1 (Or.inr rfl) h (by simp [h0]))
  by_cases h₁ : b.order = 0 ∧ (a.order = (1,0) ∨ a.order = (0,1))
  · rcases h₁ with ⟨hb0,ha1 | ha1⟩
    · exact hone (by simp [hb0, ha1, hzero, hx])
    · exact hone (by simp [hb0, ha1, hzero, hy])
  by_cases h₂ : a.order = 0 ∧ b.order = (1,0)
  · exact hone (by simp [h₂.1, h₂.2, hzero, hx])
  by_cases h₃ : a.order = 0 ∧ b.order = (0,1)
  · exact hone (by simp [h₃.1, h₃.2, hzero, hy])
  have hq0 : q = 0 := by
    simp only [q, taylorTrimWord, taylorCoordinateOrder,
      show ((0,0) : TaylorJetOrder) = 0 from rfl, h0, h₁, h₂, h₃, Bool.false_eq_true, ite_true, ite_false, Prod.fst, map_zero]
  rw [hq0, norm_zero, mul_zero]
  exact mul_nonneg hC.le (Real.exp_nonneg _)

/-- The bound on an ordered pair is exactly the normalized basis
test. The exterior permutation contributes a sign of unit modulus. -/
theorem norm_normalizedTaylorSlopeReadout_pair_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (rank : TaylorTrimLeg N → ℕ)
      (S : Finset (Fin (2*taylorJetDim N))) (a b : TaylorTrimLeg N) (w : ℤˣ),
      taylorTrimOrderedBasisWord rank S = [a,b] →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 →
      ‖normalizedTaylorSlopeReadout c0 L N k rank w (monomialBasis (taylorJetDim N) S)‖ ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
          Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hB⟩ := norm_normalized_averaged_trimPair_slope_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k rank S a b w hword ha hb hch
  classical
  let z : ℂ := (((Equiv.Perm.sign (taylorTrimBasisRankPerm rank S) : ℤˣ) : ℤ) : ℂ)
  have hz : ‖z‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)) with h | h <;>
      simp [z, h]
  have hrepr : (monomialBasis (taylorJetDim N)).repr
      (([a,b].map TaylorTrimLeg.field).prod) S ≠ 0 := by
    rw [← hword, taylorTrimOrderedBasisWord_prod, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change z ≠ 0
    exact norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  obtain ⟨hinj, he⟩ := coord_taylorWord_ne_zero_support [a,b] S hrepr
  have hne : a.index ≠ b.index := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (@hinj 0 1 h)
  have hS : S = {a.index, b.index} := by
    rw [← he]
    ext i
    simp [Fin.exists_fin_succ, eq_comm]
  let X (g : Fin (2*taylorJetDim N)) := ((taylorJetEquiv N).symm (genSite g)).1.1
  let V := S.image X
  have haV : a.point ∈ V := Finset.mem_image.mpr
    ⟨a.index, by rw [hS]; simp, by simp [X, TaylorTrimLeg.genSite_index, TaylorTrimLeg.point]⟩
  have hbV : b.point ∈ V := Finset.mem_image.mpr
    ⟨b.index, by rw [hS]; simp, by simp [X, TaylorTrimLeg.genSite_index, TaylorTrimLeg.point]⟩
  have hscale (u : TaylorTrimLeg N) :
      taylorJetGeneratorScale N k u.index = (taylorJetFieldScale k u.order : ℂ) := by
    simp only [taylorJetGeneratorScale, TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply,
      TaylorTrimLeg.order]
  have hf : (∏ i ∈ S, (taylorJetGeneratorScale N k i)⁻¹) =
      (((taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ : ℝ) : ℂ) := by
    rw [hS, Finset.prod_insert (by simpa using hne), Finset.prod_singleton, hscale, hscale]
    push_cast
    rw [mul_inv]
  have hdim :
      V.image (scaleTorusPoint L N k) = S.image (taylorJetPosition L N k) := by
    rw [show V = S.image X from rfl, Finset.image_image]
    rfl
  have hbnd := hB c0 hL hN hgrid h00 h10 h01 h11 k V a b w haV hbV ha hb hch
  rw [hdim] at hbnd
  unfold normalizedTaylorSlopeReadout
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    siteScaleBy_monomial, hf, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis,
    ite_true, hword, smul_eq_mul]
  change ‖_ * (_ * (z * _))‖ ≤ _
  rw [show ∀ (a b c d : ℂ), a * (b * (c * d)) = c * (a * b * d) by intros; ring,
    norm_mul, hz, one_mul]
  exact hbnd

end TiltedIsing.Impl.Reference.GMT20Parameters
