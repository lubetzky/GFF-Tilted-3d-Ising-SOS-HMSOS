-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVScalarSliceDerivative

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Coupling-order summation of a finite UV source derivative -/

public section

open scoped NNReal ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- A symmetric joint power series can be evaluated at a coupling
before or after taking the ordered mixed source derivative. Its order
(r) term uses the slots of the original joint series, with the
multiplicity for choosing the coupling slots and ordering the sources. -/
theorem packet9UV_mixedDerivative_slice_hasSum_of_symmetricSeries
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ≥0} {x : E} (hx : ‖x‖₊ < R) (T : (Fin m → ℂ) →L[ℂ] E)
    {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hf : HasFPowerSeriesOnBall f p 0 R)
    (hSym : ∀ n (z : Fin n → E) (σ : Equiv.Perm (Fin n)), p n (z ∘ σ) = p n z) :
    let v (i : Fin m) := T (Pi.single i 1)
    HasSum (fun r => ((m.factorial : ℂ) * ((m+r).choose r : ℂ)) *
      p (m+r) (fun i => Sum.elim (fun _ => x) v ((finSumFinEquiv.trans (finCongr (Nat.add_comm r m))).symm i)))
      (gmt20MixedDerivative (fun t => f (x + T t))) := by
  classical
  intro v
  have hx' : (‖x‖₊ : ℝ≥0∞) < p.radius :=
    (ENNReal.coe_lt_coe.mpr hx).trans_le hf.r_le
  have hShift := (hf.changeOrigin (ENNReal.coe_lt_coe.mpr hx)).hasFPowerSeriesAt
  have hZero : HasFPowerSeriesAt (fun y => f (y + x)) (p.changeOrigin x) 0 := by
    simpa only [zero_add, add_neg_cancel, sub_neg_eq_add, sub_self] using hShift.comp_sub (-x)
  have hT : HasFPowerSeriesAt (fun t => f (T t + x))
      ((p.changeOrigin x).compContinuousLinearMap T) 0 :=
    (show HasFPowerSeriesAt (fun y => f (y + x)) (p.changeOrigin x) (T 0) by
      simpa only [map_zero] using hZero).compContinuousLinearMap (u := T)
  obtain ⟨_, hBall⟩ := hT
  have hRead : gmt20MixedDerivative (fun t => f (x + T t)) =
      ∑ σ : Equiv.Perm (Fin m), p.changeOrigin x m (fun i => T (Pi.single (σ i) 1)) := by
    simpa only [gmt20MixedDerivative, FormalMultilinearSeries.compContinuousLinearMap,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply, v, add_comm x]
      using hBall.iteratedFDeriv_eq_sum_of_completeSpace (fun i => Pi.single i 1)
  rw [hRead]
  have hSum := (p.hasFPowerSeriesOnBall_changeOrigin m (zero_le.trans_lt hx')).hasSum (mem_eball_zero_iff.mpr hx')
  simp only [zero_add] at hSum
  have hEval (σ : Equiv.Perm (Fin m)) :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E) ℂ (v ∘ σ)).hasSum hSum
  have hAll := hasSum_sum (s := Finset.univ) (fun σ _ => hEval σ)
  refine hAll.congr_fun fun r => ?_
  let a : Fin r ⊕ Fin m → E := Sum.elim (fun _ => x) v
  let I := {s : Finset (Fin (m+r)) // s.card = r}
  have hTerm (σ : Equiv.Perm (Fin m)) (s : I) :
      p.changeOriginSeriesTerm m r s.val s.property (fun _ => x) (v ∘ σ) =
      p (m+r) (a ∘ (finSumFinEquiv.trans (finCongr (Nat.add_comm r m))).symm) := by
    let hs : s.valᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, s.property, add_tsub_cancel_right]
    let e := finSumEquivOfFinset s.property hs
    let e₀ : Fin r ⊕ Fin m ≃ Fin (m+r) := finSumFinEquiv.trans (finCongr (Nat.add_comm r m))
    let perm := (e.symm.trans (Equiv.sumCongr (Equiv.refl (Fin r)) σ)).trans e₀
    change ContinuousMultilinearMap.curryFinFinset ℂ E ℂ s.property hs
      (p (m+r)) (fun _ => x) (v ∘ σ) = _
    rw [ContinuousMultilinearMap.curryFinFinset_apply]
    have ha : (fun i => Sum.elim (fun _ => x) (v ∘ σ) (e.symm i)) =
        (a ∘ e₀.symm) ∘ perm := by
      funext i
      simp only [Function.comp_apply, perm, Equiv.trans_apply, Equiv.symm_apply_apply]
      cases e.symm i <;> rfl
    rw [ha, hSym]
  simp only [ContinuousMultilinearMap.apply_apply, FormalMultilinearSeries.changeOriginSeries,
    ContinuousMultilinearMap.sum_apply, hTerm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hI : Fintype.card I = (m+r).choose r := by
    simpa only [I, Fintype.card_fin] using Fintype.card_finset_len (α := Fin (m+r)) r
  rw [hI]
  exact mul_assoc _ _ _

end TiltedIsing.Impl.RG.Weak51
end
