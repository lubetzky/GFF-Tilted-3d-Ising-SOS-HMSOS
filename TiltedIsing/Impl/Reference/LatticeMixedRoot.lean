-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNonlinearDifferenceSum
public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.LinearAlgebra.Multilinear.Curry
import all TiltedIsing.Impl.Reference.LabelledNonlinearDifferenceSum
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # Connected shell rows rooted at a single source -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann TwoBlock

/-- At a fixed covariance, the difference of the two native rooted
Gaussian cumulants is the sum of the changed ordinary slots and the
single changed source slot. The readout and ordinary-order factorial
are common to all terms. The source itself can have unit size. -/
theorem nativeJetRootedCumulant_sub_eq {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (read : Alg m →ₗ[ℂ] ℂ)
    (U V : Fin n → Alg m) (J J' : Alg m) :
    let F (X : Fin (n+1) → Alg m) :=
      (n.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (X i)))))
    F (Fin.cons J U) - F (Fin.cons J' V) =
      (∑ l : Fin n, F (Fin.cons J
        (fun k => if k = l then U k - V k else if k < l then U k else V k))) +
        F (Fin.cons (J - J') V) := by
  classical
  intro F
  let G : MultilinearMap ℂ (fun _ : Fin (n+1) => Alg m) ℂ :=
    (n.factorial : ℂ)⁻¹ • centeredCumulantTest C read
  have hG (X : Fin (n+1) → Alg m) : F X = G X := by
    simp [F, G, centeredCumulantTest_apply, smul_eq_mul]
  simp only [hG]
  have hOrd : G (Fin.cons J U) - G (Fin.cons J V) =
      ∑ l : Fin n, G (Fin.cons J
        (fun k => if k = l then U k - V k else if k < l then U k else V k)) := by
    have H := (G.curryLeft J).map_sub_map_piecewise U V Finset.univ
    simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies,
      MultilinearMap.curryLeft_apply] at H
    rw [H]
    apply Finset.sum_congr rfl
    intro l _
    congr 2
    funext k
    by_cases h : k = l
    · subst k
      simp
    · simp [h, Ne.symm h]
  have hSource : G (Fin.cons J V) - G (Fin.cons J' V) = G (Fin.cons (J - J') V) := by
    rw [← G.curryLeft_apply J V, ← G.curryLeft_apply J' V,
      ← G.curryLeft_apply (J - J') V, map_sub, MultilinearMap.sub_apply]
  rw [← hOrd, ← hSource]
  abel

/-- Sum the connected rows with the source endpoint distinguished. The
remaining slots are ordinary vertices. A signed change of ordinary
input costs the source mass times the ordinary difference, even when
the source itself is the same normalized contact for both inputs. -/
theorem nativeJetFixedSource_sum_le_of_rootedRows
    {I : Type*} (e Δ : I → ℝ≥0∞) (θ B : ℝ≥0∞)
    (hsmall : θ * (∑' i, e i) ≤ 1/2)
    (M D : (n : ℕ) → (Fin (n+1) → I) → ℝ≥0∞)
    (hM : ∀ n p, M n p ≤ 4 * B * θ^(n+1) * ∏ k, e (p k))
    (hD : ∀ n p, D n p ≤ 4 * B * θ^(n+1) *
      ∑ l : Fin (n+1), ∏ k, if k = l then Δ (p k) else e (p k)) :
    (∑' n, ∑' p, M n p) ≤ 8 * θ * B * (∑' i, e i) ∧
    (∑' n, ∑' p, D n p) ≤ 32 * θ * B * (∑' i, Δ i) := by
  classical
  let E := ∑' i, e i
  let V := ∑' i, Δ i
  have hprod (n : ℕ) (l : Fin (n+1)) :
      (∑' p : Fin (n+1) → I, ∏ k, if k = l then Δ (p k) else e (p k)) =
        V * E^n := by
    let a (k : Fin (n+1)) := if k = l then Δ else e
    have ha (p : Fin (n+1) → I) (k : Fin (n+1)) :
        a k (p k) = if k = l then Δ (p k) else e (p k) := by
      by_cases h : k = l <;> simp [a, h]
    simp_rw [← ha, tsum_pi_product, Fin.prod_univ_succAbove _ l]
    simp [a, V, E, l.succAbove_ne]
  have hsup (n : ℕ) : ((n+1 : ℕ) : ℝ≥0∞) * (θ*E)^n ≤ 2 * (3/4)^n := by
    refine (mul_le_mul' ?_ (pow_le_pow_left' hsmall n)).trans (marked_geometric_le n)
    exact_mod_cast (show n+1 ≤ n+2 by omega)
  have hhalf : (1 - 1/2 : ℝ≥0∞)⁻¹ = 2 := by
    have h : ENNReal.ofReal (1/2 : ℝ) = 1/2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [← h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hquarter : (1 - 3/4 : ℝ≥0∞)⁻¹ = 4 := by
    have h : ENNReal.ofReal (3/4 : ℝ) = 3/4 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
      norm_num
    rw [← h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  constructor
  · have horder (n : ℕ) : (∑' p, M n p) ≤ (4 * B * θ * E) * (1/2)^n := by
      refine (ENNReal.tsum_le_tsum (hM n)).trans ?_
      rw [ENNReal.tsum_mul_left, tsum_pi_product, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, pow_succ θ, pow_succ E]
      calc
        _ = (4 * B * θ * E) * (θ*E)^n := by rw [mul_pow]; ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
    refine (ENNReal.tsum_le_tsum horder).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hhalf]
    have : (4 : ℝ≥0∞) * 2 = 8 := by norm_num
    calc
      _ = (4 * 2) * θ * B * E := by ac_rfl
      _ = _ := by rw [this]
  · have horder (n : ℕ) : (∑' p, D n p) ≤ (4 * B * θ * V) * (2 * (3/4)^n) := by
      refine (ENNReal.tsum_le_tsum (hD n)).trans ?_
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp_rw [hprod]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ θ]
      calc
        _ = (4 * B * θ * V) * (((n+1 : ℕ) : ℝ≥0∞) * (θ*E)^n) := by rw [mul_pow]; ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (hsup n)
    refine (ENNReal.tsum_le_tsum horder).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hquarter]
    calc
      _ = (4 * (2 * 4)) * θ * B * V := by ac_rfl
      _ = _ := by norm_num [V]

/-- A nonzero first-order source birth at a pure quartic input cannot be
priced by a quadratic tail on any complex disc, even on positive real
couplings. The lower bound is the analytic input needed to apply this
obstruction to a specific signed shell. -/
theorem no_quadratic_bound_of_linear_source_birth (F : ℝ → ℝ) {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d)
    (hbirth : ∀ x, 0 < x → x < d → b*x ≤ F x) (K Q : ℝ) :
    ∃ x, 0 < x ∧ x < d ∧ K*(Q*x)^2 < F x := by
  let C := |K| * Q^2+1
  have hC : 0 < C := by dsimp [C]; positivity
  let x := min (d/2) (b/(2*C))
  have hx : 0 < x := lt_min (half_pos hd) (div_pos hb (by positivity))
  have hxd : x < d := (min_le_left _ _).trans_lt (by linarith)
  have hCx : C*x ≤ b/2 := by
    have h := (le_div_iff₀ (show 0 < 2*C by positivity)).mp (min_le_right (d/2) (b/(2*C)))
    nlinarith only [h]
  have hKQ : K*Q^2 ≤ C := by
    dsimp [C]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg Q)]
  refine ⟨x, hx, hxd, lt_of_lt_of_le ?_ (hbirth x hx hxd)⟩
  calc
    _ = K*Q^2*x^2 := by ring
    _ ≤ C*x^2 := mul_le_mul_of_nonneg_right hKQ (sq_nonneg x)
    _ = (C*x)*x := by ring
    _ ≤ (b/2)*x := mul_le_mul_of_nonneg_right hCx hx.le
    _ < b*x := mul_lt_mul_of_pos_right (by linarith) hx

end TiltedIsing.Impl.Reference.Packet7R1
