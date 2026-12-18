-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CompatibleFamily
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Product of absolutely summable group activities -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem interfaceGas_product_norm {A B : Type*} (f : A → ℝ) (g : B → ℝ)
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖)) :
    Summable (fun p : A × B => ‖f p.1 * g p.2‖) :=
  Summable.mul_norm hf hg

/-- A finite dependent product of absolutely convergent real series factors. -/
theorem interfaceGas_tsum_finPi_prod :
    ∀ (k : ℕ) (α : Fin k → Type*) (f : ∀ i, α i → ℝ),
      (∀ i, Summable (fun a => ‖f i a‖)) →
      Summable (fun x : ∀ i, α i => ‖∏ i, f i (x i)‖) ∧
        (∑' x : ∀ i, α i, ∏ i, f i (x i)) = ∏ i, ∑' a, f i a := by
  intro k
  induction k with
  | zero =>
    intro α f hf
    haveI : Unique (∀ i : Fin 0, α i) := ⟨⟨fun i => Fin.elim0 i⟩, fun x => by
      funext i
      exact Fin.elim0 i⟩
    exact ⟨(hasSum_fintype _).summable, by simp⟩
  | succ k ih =>
    intro α f hf
    obtain ⟨hs, he⟩ := ih (fun i => α i.succ) (fun i => f i.succ) (fun i => hf i.succ)
    let e := finPiSuccEquiv α
    let g : α 0 × (∀ i : Fin k, α i.succ) → ℝ :=
      fun p => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)
    let h : (∀ i : Fin k, α i.succ) → ℝ := fun x => ∏ i, f i.succ (x i)
    have hh : Summable (fun x => ‖h x‖) := hs
    have hzero : Summable (fun x => ‖f 0 x‖) := hf 0
    have hg : Summable (fun p : α 0 × (∀ i : Fin k, α i.succ) => ‖g p‖) := by
      change Summable (fun p : α 0 × (∀ i : Fin k, α i.succ) => ‖f 0 p.1 * h p.2‖)
      exact interfaceGas_product_norm (f 0) h hzero hh
    have hr (x : ∀ i, α i) : (∏ i, f i (x i)) = g (e x) := by
      rw [Fin.prod_univ_succ]
      rfl
    constructor
    · simp_rw [hr]
      exact (Equiv.summable_iff (f := fun p => ‖g p‖) e).mpr hg
    · simp_rw [hr]
      rw [Equiv.tsum_eq e g, Fin.prod_univ_succ, ← he]
      change (∑' p : α 0 × (∀ i : Fin k, α i.succ), f 0 p.1 * h p.2) =
        (∑' a, f 0 a) * (∑' x, h x)
      exact (tsum_mul_tsum_of_summable_norm hzero hh).symm

/-- Finite-index version of the signed product/series interchange. -/
theorem interfaceGas_tsum_pi_prod {ι : Type*} [Fintype ι]
    (α : ι → Type*) (f : ∀ i, α i → ℝ)
    (hf : ∀ i, Summable (fun a => ‖f i a‖)) :
    (∑' x : ∀ i, α i, ∏ i, f i (x i)) = ∏ i, ∑' a, f i a := by
  let e := (Fintype.equivFin ι).symm
  let E := Equiv.piCongrLeft α e
  calc
    _ = ∑' x : ∀ j : Fin (Fintype.card ι), α (e j), ∏ j, f (e j) (x j) := by
      rw [← E.tsum_eq]
      apply tsum_congr
      intro x
      rw [← e.prod_comp]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Equiv.piCongrLeft_apply_apply]
    _ = ∏ j : Fin (Fintype.card ι), ∑' a, f (e j) a :=
      (interfaceGas_tsum_finPi_prod _ _ _ (fun j => hf (e j))).2
    _ = _ := e.prod_comp (fun i => ∑' a : α i, f i a)

end
end TiltedIsing.Impl.Interface
