-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVWeightedBasisNorm
import TiltedIsing.Impl.RG.UVProjectedBasisTaylor
import Mathlib.Tactic

/-! # Source rescaling for symmetric polarized Taylor words -/

public section

namespace TiltedIsing.Impl.RG.Weak51

/-- A cost paid per source slot can be absorbed by scaling the sources.
The extra factor in the operator norm is independent of their number. -/
theorem packet9UV_rescaledBasis_norm_of_ordered_bounds
    {m n : ℕ} (p : (ℂ × (Fin m → ℂ)) [×n]→L[ℂ] ℂ)
    (K B η : ℝ) (hK : 0 ≤ K) (hB : 1 ≤ B) (hη : 0 ≤ η) (hη₁ : η*B ≤ 1)
    (hSym : ∀ x (e : Equiv.Perm (Fin n)), p (x ∘ e) = p x)
    (hOrdered : ∀ (q r : ℕ) (h : q+r = n) (a : Fin q → Fin m),
      let word (i : Fin (q+r)) : ℂ × (Fin m → ℂ) :=
        if hi : i.val < r then (1, 0) else (0, Pi.single (a ⟨i.val-r, by omega⟩) 1)
      ‖p (word ∘ (finCongr h).symm)‖ ≤ K*B^q) :
    let E := ℂ × (Fin m → ℂ)
    let T : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
      (((η/(m+1) : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
    ‖p.compContinuousLinearMap (fun _ => T)‖ ≤ K*2^n := by
  classical
  intro E T
  let U : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    ((η : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  have hU (x : E) : U x = (x.1, (η : ℂ) • x.2) := rfl
  let p' := p.compContinuousLinearMap (fun _ => U)
  have hBasis (i : Fin n → Unit ⊕ Fin m) : ‖p' (packet9UV_jointBasis m ∘ i)‖ ≤ K := by
    obtain ⟨q, r, e, a, he⟩ := packet9UV_reorder_jointBasisWord i
    have hl : q+r = n := by simpa using Fintype.card_congr e
    subst n
    let word (j : Fin (q+r)) : E :=
      if hj : j.val < r then (1, 0) else (0, Pi.single (a ⟨j.val-r, by omega⟩) 1)
    have hWord : (packet9UV_jointBasis m ∘ i) ∘ e = word := by
      funext j
      simp only [Function.comp_apply, he]
      by_cases hj : j.val < r <;>
        simp [packet9UV_jointBasis, word, hj, Module.Basis.prod_apply, Pi.basisFun_apply]
    have hSym' (x : Fin (q+r) → E) : p' (x ∘ e) = p' x :=
      hSym (fun j => U (x j)) e
    rw [← hSym', hWord]
    let v (j : Fin (q+r)) : ℂ := if j.val < r then 1 else (η : ℂ)
    have hv (j : Fin (q+r)) : U (word j) = v j • word j := by
      by_cases hj : j.val < r
      · simp [hU, word, v, hj]
      · rw [hU, show word j = (0, Pi.single (a ⟨j.val-r, by omega⟩) 1) by
            exact dite_eq_right hj, show v j = (η : ℂ) from ite_eq_right hj]
        change (0, (η : ℂ) • Pi.single (a ⟨j.val-r, by omega⟩) 1) =
          ((η : ℂ) * 0, (η : ℂ) • Pi.single (a ⟨j.val-r, by omega⟩) 1)
        rw [mul_zero]
    have hProd : ∏ j, v j = (η : ℂ)^q := by
      let e' : Fin r ⊕ Fin q ≃ Fin (q+r) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm r q))
      rw [← Equiv.prod_comp e', Fintype.prod_sum_type]
      have hLeft (j : Fin r) : v (e' (.inl j)) = 1 := ite_eq_left j.isLt
      have hRight (j : Fin q) : v (e' (.inr j)) = (η : ℂ) :=
        ite_eq_right (show ¬ r+j.val < r by omega)
      simp [hLeft, hRight]
    change ‖p (fun j => U (word j))‖ ≤ _
    simp_rw [hv]
    change ‖p.toMultilinearMap (fun j => v j • word j)‖ ≤ _
    rw [MultilinearMap.map_smul_univ, hProd, norm_smul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hη]
    have h := hOrdered q r rfl a
    change ‖p word‖ ≤ K*B^q at h
    calc
      _ ≤ η^q * (K*B^q) := mul_le_mul_of_nonneg_left h (pow_nonneg hη _)
      _ = K*(η*B)^q := by rw [mul_pow]; ac_rfl
      _ ≤ K := (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (mul_nonneg hη (zero_le_one.trans hB)) hη₁) hK).trans_eq (mul_one _)
  let V : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    ((((1 : ℝ)/(m+1) : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  have hT (x : E) : U (V x) = T x := by
    change (x.1, (η : ℂ) • ((((1 : ℝ)/(m+1) : ℝ) : ℂ) • x.2)) =
      (x.1, ((η/(m+1) : ℝ) : ℂ) • x.2)
    rw [smul_smul, ← Complex.ofReal_mul, mul_one_div]
  have h := (packet9UV_sourceScaled_jointBasis_bounds p' K 1 hK zero_le_one le_rfl hBasis).1
  change ‖p'.compContinuousLinearMap (fun _ => V)‖ ≤ _ at h
  have he : p'.compContinuousLinearMap (fun _ => V) = p.compContinuousLinearMap (fun _ => T) := by
    ext x
    simp only [p', ContinuousMultilinearMap.compContinuousLinearMap_apply, hT]
  rwa [he] at h

end TiltedIsing.Impl.RG.Weak51
