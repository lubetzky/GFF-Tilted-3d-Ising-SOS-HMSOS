-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredAllocationTaylor
import Mathlib.Tactic.Ring

/-! # Labelled coefficient reindexing for the vacuum row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- In positive Taylor degree the complete child product has the same
coefficient as the sum over all nonempty sets of marked children.
The global Taylor factorial is paid once, and each allocated child
retains its own factorial (§5.5.1 [`sec:bulk-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_markedProductTaylor_eq_allocations
    {I : Type*} [Fintype I] [DecidableEq I] {E : Finset CoefficientRgEdge} {m : ℕ}
    (o : I → ℂ) (p : I → CoefficientRgFiniteSource E → ℂ)
    (hp : ∀ i, AnalyticAt ℂ (p i) 0) (e : Fin (m + 1) → E) (c : ℂ) :
    let M := (Finset.univ : Finset (Finset I)).filter Finset.Nonempty
    let labels (owner : Fin (m + 1) → I) (i : I) :=
      (Fintype.equivFin {l : Fin (m + 1) // owner l = i}).symm
    coefficientRgSourceTaylorReadout (fun A => ∑ a : M,
      c * ∏ i, if i ∈ a.val then p i A else o i) e =
      ∑ owner : Fin (m + 1) → I,
        ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
          ((m + 1).factorial : ℂ)) *
        (c * ∏ i, coefficientRgSourceTaylorReadout (fun A => o i + p i A)
          (fun l => e (labels owner i l).val)) := by
  intro M labels
  let f (i : I) (A : CoefficientRgFiniteSource E) := o i + p i A
  have hf (i : I) : AnalyticAt ℂ (f i) 0 := analyticAt_const.fun_add (hp i)
  have hProd (A : CoefficientRgFiniteSource E) :
      (∑ a : M, c * ∏ i, if i ∈ a.val then p i A else o i) =
        c * (∏ i, f i A) - c * ∏ i, o i := by
    let term (a : Finset I) := ∏ i, if i ∈ a then p i A else o i
    calc
      (∑ a : M, c * term a.val) = ∑ a ∈ M, c * term a :=
        Finset.sum_coe_sort M (fun a => c * term a)
      _ = _ := ?_
    rw [← Finset.mul_sum]
    have hSet : M = (Finset.univ : Finset (Finset I)).erase ∅ := by
      ext a
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_true]
    rw [hSet]
    have hExpand : (∏ i, f i A) =
        ∑ a : Finset I, ∏ i, if i ∈ a then p i A else o i := by
      rw [show (∏ i, f i A) = ∏ i, (p i A + o i) from
        Finset.prod_congr rfl (fun i _ => add_comm _ _), Finset.prod_add]
      rw [Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
    rw [hExpand, ← Finset.sum_erase_add _ _ (Finset.mem_univ ∅), mul_add]
    simp only [term, Finset.notMem_empty, ite_false, add_sub_cancel_right]
  simp only [hProd]
  have hConst :
      coefficientRgSourceTaylorReadout
        (fun A => c * (∏ i, f i A) - c * ∏ i, o i) e =
      coefficientRgSourceTaylorReadout (fun A => c * ∏ i, f i A) e := by
    unfold coefficientRgSourceTaylorReadout
    have hA : AnalyticAt ℂ (fun A => c * ∏ i, f i A) 0 :=
      analyticAt_const.fun_mul (Finset.univ.analyticAt_fun_prod fun i _ => hf i)
    let F (A : CoefficientRgFiniteSource E) := c * ∏ i, f i A
    let O (_ : CoefficientRgFiniteSource E) := c * ∏ i, o i
    change ((↑(m + 1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (m + 1) (F - O) 0 _) = _
    rw [iteratedFDeriv_sub_apply (f := F) (g := O) hA.contDiffAt contDiffAt_const]
    dsimp only [O]
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp only [Pi.zero_apply, sub_zero, F]
  rw [hConst, hmsosSampledShell_productTaylor_eq_canonicalAllocations f hf e c, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  rw [Finset.prod_mul_distrib, div_eq_mul_inv]
  ac_rfl

/-- Taylor readout commutes with a finite sum of analytic terms. -/
theorem hmsosSampledShell_vacuumTaylorReadout_sum
    {I : Type*} [Fintype I] {E : Finset CoefficientRgEdge} {m : ℕ}
    (f : I → CoefficientRgFiniteSource E → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (e : Fin m → E) :
    coefficientRgSourceTaylorReadout (fun A => ∑ i, f i A) e =
      ∑ i, coefficientRgSourceTaylorReadout (f i) e := by
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hf i).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]

/-- A finite quotient table may be summed before or after its absolute
position fibres. The same equivalence retains any extra image index. -/
theorem hmsosSampledShell_vacuumTsum_eq_sum_fibres
    {X Y : Type*} [Fintype Y] (project : X → Y) (f : X → ℂ)
    (h : ∀ y : Y, Summable (fun x : {x // project x = y} => ‖f x.val‖)) :
    Summable (fun x => ‖f x‖) ∧
      (∑' x, f x) = ∑ y, ∑' x : {x // project x = y}, f x.val := by
  let eqv := Equiv.sigmaFiberEquiv project
  let g (a : Σ y, {x // project x = y}) := f a.2.val
  have hg : Summable (fun a => ‖g a‖) :=
    (summable_sigma_of_nonneg (fun a => norm_nonneg (g a))).mpr
      ⟨h, (hasSum_fintype _).summable⟩
  have hs : Summable (fun x => ‖f x‖) := eqv.summable_iff.mp hg
  refine ⟨hs, ?_⟩
  calc
    _ = ∑' a, g a := (eqv.tsum_eq f).symm
    _ = _ := hg.of_norm.tsum_sigma.trans (tsum_fintype _)

end TiltedIsing.Impl.Transfer

end
