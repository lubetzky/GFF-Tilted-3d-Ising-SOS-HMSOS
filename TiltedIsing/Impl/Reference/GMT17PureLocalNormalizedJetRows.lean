-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetCovariance
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialRows
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Exponential

/-! # Steiner-weighted rows for the normalized derivative covariance

The shell reserve pays both the diameter factor and the exponential
factor of the tree-edge weight. The rooted sum is proportional to the
inverse rescaled cell area, independently of the scale and volume.
-/

public section
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

private theorem steiner_polynomial_paid_by_shell (d : ℝ) (hd : 0 < d) :
    ∃ E : ℝ, 0 < E ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r)^2 * Real.exp (2 * (d / 8) * Real.sqrt r) ≤
        E * Real.exp (d / 2 * Real.sqrt r) := by
  let b := d / 4
  have hb : 0 < b := by dsimp [b]; positivity
  let E := (4 : ℕ).factorial * b⁻¹ ^ 4 * Real.exp b
  refine ⟨E, by dsimp [E]; positivity, ?_⟩
  intro r hr
  let u := Real.sqrt r
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hus : u^2 = r := Real.sq_sqrt hr
  have hpoly : (1 + r)^2 ≤ (1 + u)^4 := by
    rw [show (1 + u)^4 = ((1 + u)^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hfac : (0 : ℝ) < (4 : ℕ).factorial := by positivity
  have he := Real.pow_div_factorial_le_exp (x := b * (1 + u)) (by positivity) 4
  rw [div_le_iff₀ hfac, mul_pow, mul_comm (Real.exp _)] at he
  have he' : (1 + u)^4 ≤ (4 : ℕ).factorial * b⁻¹ ^ 4 * Real.exp (b * (1 + u)) := by
    have h := (le_div_iff₀ (show 0 < b^4 by positivity)).mpr
      (show (1 + u)^4 * b^4 ≤ _ by simpa only [mul_comm ((1 + u)^4)] using he)
    simpa [div_eq_mul_inv, inv_pow, mul_right_comm] using h
  have h := mul_le_mul_of_nonneg_right (hpoly.trans he') (Real.exp_nonneg (b * u))
  have heq : Real.exp (b * (1 + u)) * Real.exp (b * u) =
      Real.exp b * Real.exp (d / 2 * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  change (1 + r)^2 * Real.exp (2 * (d / 8) * u) ≤ _
  rw [show 2 * (d / 8) = b by dsimp [b]; ring]
  simpa only [E, mul_assoc, heq] using h

private theorem scaleTorusPoint_dist_eq_quotientRadius {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (x y : Fin N × Fin N) :
    dist (scaleTorusPoint L N k x) (scaleTorusPoint L N k y) =
      quotientRadius (L / 2^k) (((2 : ℝ)^k)⁻¹ • (samplePoint L N y - samplePoint L N x)) := by
  have hLk : 0 < L / 2^k := by positivity
  rw [dist_comm, Prod.dist_eq]
  simp only [scaleTorusPoint, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    norm_addCircle_eq_circDist hLk, quotientRadius, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
  simp only [← sub_mul, mul_comm ((2 : ℝ)^k)⁻¹]

private theorem taylorJet_site_rows (hc : 0 < c0) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ s : TaylorJetSite N, ∀ w : ℤˣ, ∀ a : TaylorJetOrder,
        let W := fun j => referenceUV_steinerEdgeWeight κ
          (scaleTorusPoint L N k s.1.1) (scaleTorusPoint L N k j)
        let M := P.normalizedTaylorJetCov c0 L N k z
        (∑ j : Fin N × Fin N,
          (‖M (taylorJetEquiv N s) (taylorJetEquiv N ((j, w), a))‖ +
            ‖M (taylorJetEquiv N ((j, w), a)) (taylorJetEquiv N s)‖) * W j) ≤
          D * ((2 : ℝ)^k)^2 * (N / L)^2 := by
  obtain ⟨B, d, hB, hd, hrow⟩ := P.taylorShellSymbol_gridRow c0 hc
  obtain ⟨E, hE, hEbound⟩ := steiner_polynomial_paid_by_shell d hd
  refine ⟨d / 8, 2 * E * B, by positivity, by positivity, ?_⟩
  intro z hz k L hL N hN hm s w a
  have hnR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let T := ((2 : ℝ)^k)^2
  let x := samplePoint L N s.1.1
  let R := fun j => quotientRadius (L / 2^k) (((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x))
  let V := fun j => Real.exp (d / 2 * Real.sqrt (R j))
  let W := fun j => referenceUV_steinerEdgeWeight (d / 8)
    (scaleTorusPoint L N k s.1.1) (scaleTorusPoint L N k j)
  let A := P.normalizedTaylorJetCov c0 L N k z
  have hW (j : Fin N × Fin N) : W j ≤ E * V j := by
    unfold W referenceUV_steinerEdgeWeight
    rw [scaleTorusPoint_dist_eq_quotientRadius hL]
    exact hEbound (R j) (le_max_of_le_left (circDist_nonneg _ _))
  have hprefix :
      ∀ (w' : ℤˣ) (u v : TaylorJetOrder) (flip : Bool),
        let G := fun j => torusProbeKernel c0 L
          (fun q => P.taylorShellSymbol c0 z w' u v ((2 : ℝ)^k • q))
          (if flip then -(samplePoint L N j - x) else samplePoint L N j - x)
        (∑ j : Fin N × Fin N, (T * ‖G j‖) * W j) ≤ E * B * T * (N / L)^2 := by
    intro w' u v flip G
    have h := hrow z hz w' u v k hL hN hm x flip
    change (L / N)^2 * (∑ j : Fin N × Fin N, ‖G j‖ * V j) ≤ B at h
    calc
      _ ≤ ∑ j : Fin N × Fin N, (T * ‖G j‖) * (E * V j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hW j) (by dsimp [T]; positivity)
      _ = (E * T * (N / L)^2) * ((L / N)^2 * (∑ j : Fin N × Fin N, ‖G j‖ * V j)) := by
        rw [show (∑ j : Fin N × Fin N, (T * ‖G j‖) * (E * V j)) =
          (E * T) * ∑ j : Fin N × Fin N, ‖G j‖ * V j by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
        field_simp [hL.ne', hnR]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by dsimp [T]; positivity)).trans_eq (by ring)
  change (∑ j, (‖A (taylorJetEquiv N s) (taylorJetEquiv N ((j, w), a))‖ +
    ‖A (taylorJetEquiv N ((j, w), a)) (taylorJetEquiv N s)‖) * W j) ≤
      2 * E * B * T * (N / L)^2
  by_cases hω : s.1.2 = w
  · simp_rw [A, P.normalizedTaylorJetCov_eq_position c0 hL.ne' hN k z, hω, ite_true,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ((2 : ℝ)^k)), add_mul,
      Finset.sum_add_distrib]
    have h₁ := hprefix w s.2 a false
    have h₂ := hprefix w a s.2 true
    simpa only [x, T, sub_neg_eq_add, neg_sub, Bool.false_eq_true, ite_false, ite_true,
      ← two_mul, mul_assoc] using add_le_add h₁ h₂
  · simp_rw [A, P.normalizedTaylorJetCov_eq_position c0 hL.ne' hN k z, hω, Ne.symm hω, ite_false,
      norm_zero, zero_add, zero_mul, Finset.sum_const_zero]
    dsimp [T]
    positivity

/-- All rows of the symmetric positive tree-line envelope, in the units
of the dimensionless field representation. -/
theorem normalizedTaylorJetCov_steiner_row_le (hc : 0 < c0) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ g : Fin (2 * taylorJetDim N),
        let pos := fun i : Fin (2 * taylorJetDim N) =>
          scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite i)).1.1
        (∑' g', 2 * genKernel (P.normalizedTaylorJetCov c0 L N k z) g g' *
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (pos g) (pos g'))) ≤
            ENNReal.ofReal (D * ((2 : ℝ)^k)^2 * (N / L)^2) := by
  obtain ⟨κ, B, hκ, hB, hrows⟩ := P.taylorJet_site_rows c0 hc
  refine ⟨κ, 72 * B, hκ, by positivity, ?_⟩
  intro z hz k L hL N hN hm g
  let s := (taylorJetEquiv N).symm (genSite g)
  let W := fun j => referenceUV_steinerEdgeWeight κ (scaleTorusPoint L N k s.1.1)
    (scaleTorusPoint L N k j)
  let C := P.normalizedTaylorJetCov c0 L N k z
  let Bp := fun p : Fin (taylorJetDim N) =>
    (‖C (genSite g) p‖ + ‖C p (genSite g)‖) * W ((taylorJetEquiv N).symm p).1.1
  have hW (j : Fin N × Fin N) : 0 ≤ W j := by unfold W referenceUV_steinerEdgeWeight; positivity
  have hBp (p : Fin (taylorJetDim N)) : 0 ≤ Bp p := mul_nonneg (by positivity) (hW _)
  have hsum : ∑ p, Bp p ≤ 18 * (B * ((2 : ℝ)^k)^2 * (N / L)^2) := by
    have hindex : (∑ p, Bp p) = ∑ wa : ℤˣ × TaylorJetOrder,
        ∑ j : Fin N × Fin N, Bp (taylorJetEquiv N ((j, wa.1), wa.2)) := by
      rw [← (taylorJetEquiv N).sum_comp]
      calc
        _ = ∑ j : Fin N × Fin N, ∑ wa : ℤˣ × TaylorJetOrder,
            Bp (taylorJetEquiv N ((j, wa.1), wa.2)) := by
          let f : (Fin N × Fin N) × (ℤˣ × TaylorJetOrder) → ℝ :=
            fun jw => Bp (taylorJetEquiv N ((jw.1, jw.2.1), jw.2.2))
          exact (Fintype.sum_equiv (Equiv.prodAssoc (Fin N × Fin N) ℤˣ TaylorJetOrder)
            (fun p => Bp (taylorJetEquiv N p)) f (fun _ => rfl)).trans
            (Fintype.sum_prod_type f)
        _ = _ := Finset.sum_comm
    rw [hindex]
    calc
      _ ≤ ∑ _ : ℤˣ × TaylorJetOrder, B * ((2 : ℝ)^k)^2 * (N / L)^2 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Bp, Equiv.symm_apply_apply]
        simpa only [s, Equiv.apply_symm_apply] using hrows z hz k hL hN hm s i.1 i.2
      _ = _ := by simp [Fintype.card_units_int]
  change (∑' g', 2 * genKernel C g g' *
    ENNReal.ofReal (W ((taylorJetEquiv N).symm (genSite g')).1.1)) ≤ _
  rw [tsum_fintype]
  have he (g' : Fin (2 * taylorJetDim N)) :
      2 * genKernel C g g' * ENNReal.ofReal (W ((taylorJetEquiv N).symm (genSite g')).1.1) =
        2 * ENNReal.ofReal (Bp (genSite g')) := by
    rw [genKernel, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [he]
  rw [← Finset.mul_sum, sum_genSite (f := fun p => ENNReal.ofReal (Bp p)),
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => hBp p]
  calc _ ≤ 2 * (2 * ENNReal.ofReal (18 * (B * ((2 : ℝ)^k)^2 * (N / L)^2))) := by gcongr
       _ = _ := by
         rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
           ← ENNReal.ofReal_mul (by norm_num)]
         congr 1
         ring

end TiltedIsing.Impl.Reference.GMT20Parameters
