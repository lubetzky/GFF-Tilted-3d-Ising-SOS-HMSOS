-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuadraticActivity
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuadraticActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic

/-! # Activity of the finite local correction and ratio rescaling

The local correction in the exact restart has one inverse momentum
scale for the quadratic value and no inverse scale for the slopes or
the quartic. A fixed enlargement of the valence weight pays for the
normalization ratio on its small disc.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The field rescaling is bounded by increasing the input valence base. -/
theorem taylorJetDiameterPhysicalActivity_rescale_le
    (L : ℝ) (N k : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ℂ)
    (Y : Algebra (taylorJetDim N)) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (siteRescaleEven c Y) g ≤
      taylorJetDiameterPhysicalActivity L N k κ (ρ * max 1 ‖c‖) Y g := by
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  refine Finset.sum_le_sum fun S _ => ?_
  dsimp only
  rw [repr_siteRescaleEven, norm_mul, norm_pow, mul_assoc, ENNReal.ofReal_mul (by positivity),
    mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ ρ ^ S.card)]
  have h : ‖c‖^(S.card/2) ≤ (max 1 ‖c‖)^S.card :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.div_le_self _ _))
  calc
    _ ≤ ENNReal.ofReal ((max 1 ‖c‖)^S.card) * _ * _ :=
      mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl) le_rfl
    _ = _ := by ac_rfl

/-- The finite-volume local correction pays the engineering factor
(2^k) only on its value. Its slopes and quartic have scale-neutral
activity bounds. -/
theorem taylorJetDiameterPhysicalActivity_localPolynomial_le
    (L : ℝ) (N k : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (r : LocalValues) {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hν : ∀ w, ‖r.nu w‖ ≤ a) (h₁ : ∀ w, ‖(r.grad w).1‖ ≤ b)
    (h₂ : ∀ w, ‖(r.grad w).2‖ ≤ d) (he : ‖r.quartic‖ ≤ e)
    (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetLocalPolynomial L N r) g ≤
      ENNReal.ofReal ((ρ^2 * (2^k * a + b + d) + ρ^4 * e) * (L/N)^2) := by
  let Q := ((L : ℂ)/N)^2 • taylorJetQuartic N
  let M := ((L : ℂ)/N)^2 • taylorJetLocalQuadratic N r.nu r.grad
  have hQ : taylorJetDiameterPhysicalActivity L N k κ ρ Q g ≤
      ENNReal.ofReal (ρ^4 * (L/N)^2) := by
    simpa only [Q, Complex.ofReal_one, one_mul, abs_one] using
      taylorJetDiameterPhysicalActivity_quartic_le L N k 1 hκ hρ g
  have hM := taylorJetDiameterPhysicalActivity_localQuadratic_le L k κ ρ
    r.nu r.grad a b d ha hb hd hν h₁ h₂ g
  have hr : taylorJetLocalPolynomial L N r = M + r.quartic • Q := by
    simp only [taylorJetLocalPolynomial, M, Q, smul_add, smul_smul]
    rw [mul_comm r.quartic]
  rw [hr]
  refine (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ _ _ g).trans ?_
  rw [diameterActivity_smul L k κ ρ r.quartic Q g]
  refine (add_le_add hM (mul_le_mul' (ENNReal.ofReal_le_ofReal he) hQ)).trans_eq ?_
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  rw [← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Increasing the valence base preserves a rooted upper bound. -/
theorem taylorJetDiameterPhysicalActivity_mono_valence
    (L : ℝ) (N k : ℕ) (κ : ℝ) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    (Y : Algebra (taylorJetDim N)) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤
      taylorJetDiameterPhysicalActivity L N k κ R Y g := by
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  refine Finset.sum_le_sum fun S _ => mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ hR _)

/-- The local correction only has the quadratic and quartic valences. -/
theorem taylorJetLocalPolynomial_card_of_repr_ne_zero
    (L : ℝ) (N : ℕ) (r : LocalValues) (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorJetLocalPolynomial L N r) S ≠ 0) :
    S.card = 2 ∨ S.card = 4 := by
  by_contra! hn
  have hq : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S = 0 := by
    by_contra! h
    exact hn.2 (taylorJetQuartic_card_of_repr_ne_zero N S h)
  have hp (s s' : TaylorJetSite N) :
      (monomialBasis (taylorJetDim N)).coord S
        (taylorJetGenerator N true s * taylorJetGenerator N false s') = 0 := by
    let v : Fin 2 → GeneratorSpace (taylorJetDim N) :=
      ![whiteVector (taylorJetEquiv N s), blackVector (taylorJetEquiv N s')]
    simpa only [ιMulti_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, taylorJetGenerator,
      Bool.false_eq_true, ite_true, ite_false]
      using (coord_ιMulti_eq_zero_of_card_ne v hn.1)
  apply hS
  rw [← Module.Basis.coord_apply]
  simp only [taylorJetLocalPolynomial, taylorJetLocalQuadratic, map_smul, map_add, map_sum,
    mul_add, mul_smul_comm, hp, smul_zero, add_zero, Finset.sum_const_zero,
    Module.Basis.coord_apply, hq]

end TiltedIsing.Impl.Reference.GMT20Parameters
