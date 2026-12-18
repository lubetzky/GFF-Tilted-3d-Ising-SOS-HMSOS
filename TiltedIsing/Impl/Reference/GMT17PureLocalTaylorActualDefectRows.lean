-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefectSum
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNonlinearActivity

/-! # Rooted rows for the actual Wick defect envelope

The envelope for the selected history uses the same grid and scale
as the incoming diameter norm. Its row cost is the inverse rescaled
cell area, uniformly in the scale, as needed in the finite-size
comparison of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- In the scale-one units of a shell the lifted generator position
is the ordinary grid point for the rescaled period. -/
theorem scaleOneTaylorLiftSite_position {N : ℕ} (L : ℝ) (k : ℕ) (s : TaylorJetSite N) :
    (scaleOneTaylorLiftSite L k s).position = samplePoint (L / (2 : ℝ)^k) N s.1.1 := by
  apply Prod.ext <;> simp only [scaleOneTaylorLiftSite, Prod.smul_fst, Prod.smul_snd,
    samplePoint, smul_eq_mul] <;> ring

/-- The quotient positions used in the defect support images coincide
with those in the physical Taylor activity. -/
theorem taylorTorusPoint_scaleOneTaylorLiftSite {N : ℕ} (L : ℝ) (k : ℕ)
    (g : Fin (2 * taylorJetDim N)) :
    taylorTorusPoint (L / (2 : ℝ)^k)
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position =
      taylorJetPosition L N k g := by
  simp only [taylorJetPosition, scaleOneTaylorLiftSite, taylorTorusPoint, scaleTorusPoint,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul]

/-- The actual positive BBF line envelope has uniformly bounded rooted
rows after multiplication by the rescaled sample cell area. The
factor two accounts for the two endpoint orientations. -/
theorem taylorDefectLine_gridRow_le {C b H : ℝ} (hC : 0 < C) (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ,
      (L / (2 : ℝ)^k) / N ≤ H → ∀ g : Fin (2 * taylorJetDim N),
      let ℓ := L / (2 : ℝ)^k
      let x (g : Fin (2 * taylorJetDim N)) :=
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
      ∑' g', 2 * ENNReal.ofReal (taylorDefectLine C b ℓ (x g) (x g')) ≤
        ENNReal.ofReal (D / (ℓ / N)^2) := by
  obtain ⟨A, hA, hrow⟩ := sum_taylorGroupedDefectLine_le hb hH
  refine ⟨2*C*A, by positivity, ?_⟩
  intro L hL N hN k hm g ℓ x
  have hℓ : 0 < ℓ := div_pos hL (by positivity)
  have hmesh : 0 < (ℓ / N)^2 := by positivity
  have htwo (j : Fin (2 * taylorJetDim N)) :
      ENNReal.ofReal (2 * taylorDefectLine C b ℓ (x g) (x j)) =
        2 * ENNReal.ofReal (taylorDefectLine C b ℓ (x g) (x j)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [tsum_fintype, ← htwo]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun j : Fin (2 * taylorJetDim N) => 2 * taylorDefectLine C b ℓ (x g) (x j))
    (fun _ _ => mul_nonneg (by norm_num) (mul_nonneg hC.le (Real.exp_nonneg _)))]
  apply ENNReal.ofReal_le_ofReal
  have h := hrow hℓ hN hm (x g)
  simp_rw [norm_nearestTaylorDisplacement hℓ] at h
  rw [le_div_iff₀ hmesh, show (∑ j, 2 * taylorDefectLine C b ℓ (x g) (x j)) =
      (2*C) * ∑ j : Fin (2 * taylorJetDim N),
        Real.exp (-b * Real.sqrt (quotientRadius ℓ
          (samplePoint ℓ N ((taylorJetEquiv N).symm (genSite j)).1.1 - x g))) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change 2 * taylorDefectLine C b ℓ (x g)
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite j))).position = _
    rw [taylorDefectLine, ← mul_assoc, dist_taylorTorusPoint hℓ, scaleOneTaylorLiftSite_position]]
  calc
    _ = (2*C) * ((ℓ/N)^2 * ∑ j : Fin (2 * taylorJetDim N), _) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Each residual pair costs at most two powers of the common Gram
bound, which can be assigned to the valences of the incoming supports. -/
theorem taylorResidualGramFactor_le_of_valence {ι : Type*} [Fintype ι]
    (P : GMT20Parameters) (c0 : ℝ) (n : ℕ) (valence : ι → ℕ)
    (h : 2*n ≤ ∑ i, valence i) :
    ((taylorLiftGramBound P c0)^2)^n ≤ ∏ i, (taylorLiftGramBound P c0)^(valence i) := by
  rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (le_max_left _ _) h

end TiltedIsing.Impl.Reference.GMT20Parameters
