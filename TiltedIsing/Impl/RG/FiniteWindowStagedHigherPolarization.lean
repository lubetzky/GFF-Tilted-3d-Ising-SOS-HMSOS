-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridCauchyRows

/-! # Seminorm control of symmetric derivatives from diagonal directions -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.RG.Packet3

/-- A symmetric multilinear map with a diagonal seminorm estimate has the
product estimate with the usual polarization constant. Vanishing input
seminorms are included by approximation from strictly positive weights. -/
theorem stagedSeminorm_multilinear_le_of_diagonal
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (S : Submodule ℂ E) (ν : Seminorm ℂ E) (ν' : Seminorm ℂ (ι → ℂ)) (n : ℕ)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) (ι → ℂ))
    (hSym : ∀ v (σ : Equiv.Perm (Fin n)), L (v ∘ σ) = L v)
    {K : ℝ} (hK : 0 ≤ K)
    (hDiag : ∀ v ∈ S, ν' (L (fun _ => v)) ≤ K * ν v ^ n)
    (y : Fin n → E) (hy : ∀ i, y i ∈ S) :
    ν' (L y) ≤ (K * (n : ℝ)^n / n.factorial) * ∏ i, ν (y i) := by
  classical
  let K' := K * (n : ℝ)^n / n.factorial
  have hAux (v : Fin n → E) (hv : ∀ i, v i ∈ S) (hν : ∀ i, ν (v i) ≤ 1) :
      ν' (L v) ≤ K' := by
    let s (ε : Fin n → Bool) := ∏ i, sourceCauchySign (ε i)
    let u (ε : Fin n → Bool) := ∑ i, sourceCauchySign (ε i) • v i
    have hUnit (b : Bool) : ‖sourceCauchySign b‖ = 1 := by cases b <;> simp [sourceCauchySign]
    have hSgn (ε) : ‖s ε‖ = 1 := by simp only [s, norm_prod, hUnit, Finset.prod_const_one]
    have hνu (ε) : ν (u ε) ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ i, ν (sourceCauchySign (ε i) • v i) := Finset.univ.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [map_smul_eq_mul, hUnit, one_mul]
          exact hν i
        _ = _ := by simp
    have hMem (ε) : u ε ∈ S := S.sum_mem fun i _ => S.smul_mem _ (hv i)
    have hPol : (∑ ε : Fin n → Bool, s ε • L (fun _ => u ε)) =
        (((2 : ℂ)^n * n.factorial) : ℂ) • L v := by
      funext U
      let C : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj U
      have h := sourceCauchy_polarization n (C.compContinuousMultilinearMap L) v
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, C, ContinuousLinearMap.proj_apply,
        hSym, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc] at h
      simpa only [s, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hh := (Finset.univ : Finset (Fin n → Bool)).le_sum_of_subadditive ν'
      (map_zero ν').le (map_add_le_add ν') (fun ε => s ε • L (fun _ => u ε))
    rw [hPol, map_smul_eq_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast] at hh
    have hUpper : (∑ ε : Fin n → Bool, ν' (s ε • L (fun _ => u ε))) ≤
        (2 : ℝ)^n * (K * (n : ℝ)^n) := by
      calc
        _ ≤ ∑ _ : Fin n → Bool, K * (n : ℝ)^n := Finset.sum_le_sum fun ε _ => by
          rw [map_smul_eq_mul, hSgn, one_mul]
          exact (hDiag _ (hMem ε)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ν _) (hνu ε) _) hK)
        _ = _ := by simp [Fintype.card_pi, nsmul_eq_mul, Nat.cast_pow]
    have hFact : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    change ν' (L v) ≤ K * (n : ℝ)^n / n.factorial
    apply (le_div_iff₀ hFact).mpr
    apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ)^n by positivity)).mp
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh.trans hUpper
  have hWeight (ε : ℝ) (hε : 0 < ε) :
      ν' (L y) ≤ K' * ∏ i, (ν (y i) + ε) := by
    let c (i : Fin n) : ℂ := (ν (y i) + ε : ℝ)
    let v (i : Fin n) := (c i)⁻¹ • y i
    have hc (i) : 0 < ν (y i) + ε := add_pos_of_nonneg_of_pos (apply_nonneg ν _) hε
    have hcn (i) : c i ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i).ne'
    have hv (i) : v i ∈ S := S.smul_mem _ (hy i)
    have hν (i) : ν (v i) ≤ 1 := by
      simp only [v, map_smul_eq_mul, c, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hc i), inv_mul_eq_div]
      exact (div_le_one (hc i)).mpr (le_add_of_nonneg_right hε.le)
    have hre : y = fun i => c i • v i := by
      funext i
      simp only [v, smul_smul, mul_inv_cancel₀ (hcn i), one_smul]
    have hProd : ν' (L y) = (∏ i, (ν (y i) + ε)) * ν' (L v) := by
      conv_lhs => rw [hre]
      simp only [L.map_smul_univ, map_smul_eq_mul, norm_prod, c, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hc _)]
    rw [hProd, mul_comm K']
    exact mul_le_mul_of_nonneg_left (hAux v hv hν) (Finset.prod_nonneg fun i _ => (hc i).le)
  have hCont : Continuous (fun ε : ℝ => K' * ∏ i, (ν (y i) + ε)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => K' * ∏ i, (ν (y i) + ε)) (𝓝[>] 0)
      (𝓝 (K' * ∏ i, ν (y i))) := by
    simpa only [add_zero] using (hCont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hWeight ε hε)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
