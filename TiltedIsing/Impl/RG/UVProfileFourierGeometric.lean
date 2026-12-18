-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProfileTransferMass
import TiltedIsing.Impl.Reference.LabelTupleInterchange
import Mathlib.Tactic

/-! # Geometric control of products of Schwartz source amplitudes -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- Repetitions of calibrated Schwartz profiles cost a fixed factor per source
slot. The coupling slots have mass one. -/
theorem packet9UV_profileTransferWord_mass_le_pow
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (d : ℤˣ → ℂ) :
    ∃ B ≥ (1 : ℝ), ∀ q r : ℕ, ∀ a : Fin q → Fin m,
      let s (i : Fin (q+r)) : Option (Fin m) :=
        if hi : i.val < r then none else some (a ⟨i.val-r, by omega⟩)
      (∑' x : Fin (q+r) → Option ((ℤ × ℤ) × ℤˣ),
        ∏ i, ‖packet9UV_transferAmplitude D L ((s i).map (packet9BareProfileFourier J d)) (x i)‖)
        ≤ B^q := by
  classical
  let α := Option ((ℤ × ℤ) × ℤˣ)
  let f (j : Option (Fin m)) (p : α) :=
    ‖packet9UV_transferAmplitude D L (j.map (packet9BareProfileFourier J d)) p‖
  have hNone : HasSum (f none) 1 := by
    have h : HasSum (f none) (f none none) := by
      apply hasSum_single (none : α)
      intro b hb
      cases b <;> simp_all [f, packet9UV_transferAmplitude]
    simpa only [f, Option.map_none, packet9UV_transferAmplitude, Option.elim_none, norm_one]
      using h
  have hf (j : Option (Fin m)) : Summable (f j) := by
    cases j with
    | none => exact hNone.summable
    | some j =>
      let e : α ≃ ((ℤ × ℤ) × ℤˣ) ⊕ Unit := Equiv.optionEquivSumPUnit _
      apply e.symm.summable_iff.mp
      apply Summable.sum
      · let swap : ℤˣ × (ℤ × ℤ) ≃ (ℤ × ℤ) × ℤˣ := Equiv.prodComm _ _
        apply swap.summable_iff.mp
        change Summable (fun p : ℤˣ × (ℤ × ℤ) =>
          ‖packet9BareProfileFourier J d j p.1 (packet8UVTransfer D L p.2) / (L : ℂ)^2‖)
        exact (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
          ⟨fun w => packet9BareProfileFourier_sample_norm_summable D J d hL j w,
            (hasSum_fintype _).summable⟩
      · exact (hasSum_fintype _).summable
  let W (j : Option (Fin m)) := ∑' p, f j p
  have hW j : 0 ≤ W j := tsum_nonneg fun _ => norm_nonneg _
  let B := 1 + ∑ j : Fin m, W (some j)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hW (some j))
  refine ⟨B, hB, ?_⟩
  intro q r a s
  have hprod : (∑' x : Fin (q+r) → α, ∏ i, f (s i) (x i)) = ∏ i, W (s i) := by
    have h := Packet7R1.hasSum_pi_prod_of_hasSum_dep (fun _ : Fin (q+r) => α)
      (fun i p => (f (s i) p : ℂ)) (fun i => (W (s i) : ℂ))
      (fun i => Complex.hasSum_ofReal.mpr (hf (s i)).hasSum)
    simp only [← Complex.ofReal_prod] at h
    exact (Complex.hasSum_ofReal.mp h).tsum_eq
  change (∑' x : Fin (q+r) → α, ∏ i, f (s i) (x i)) ≤ B^q
  rw [hprod, ← Equiv.prod_comp (finSumFinEquiv.trans (finCongr (Nat.add_comm r q))),
    Fintype.prod_sum_type]
  have hLeft (i : Fin r) :
      W (s ((finSumFinEquiv.trans (finCongr (Nat.add_comm r q))) (.inl i))) = 1 := by
    have hi : ((finSumFinEquiv.trans (finCongr (Nat.add_comm r q))) (.inl i)).val < r := i.isLt
    rw [show s _ = none from dif_pos hi]
    exact hNone.tsum_eq
  simp only [hLeft, Finset.prod_const_one, one_mul]
  rw [← Fin.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => hW _)
  intro i _
  cases hj : s ((finSumFinEquiv.trans (finCongr (Nat.add_comm r q))) (.inr i)) with
  | none =>
    change (∑' p, f none p) ≤ B
    rwa [hNone.tsum_eq]
  | some j =>
    exact (Finset.single_le_sum (f := fun a => W (some a)) (fun a _ => hW (some a))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

end TiltedIsing.Impl.RG.Weak51
