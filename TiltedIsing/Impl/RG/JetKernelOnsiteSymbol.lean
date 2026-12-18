-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-! # Fourier symbols of local jet monomials (§5.4.1 [`sec:infrared-scales`]) -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- On-site support is a property of the full position kernel. -/
@[expose] def JetKernel.IsOnsite {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  ∀ n a x, ¬ (∀ i j, x i = x j) → K.value n a x = 0

/-- Canonical local monomials have on-site support. -/
theorem JetKernel.onsite_isOnsite (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) :
    (JetKernel.onsite p d hd he b hb hm c).IsOnsite := by
  intro n a x hx
  simp only [onsite]
  split_ifs <;> simp_all

/-- Finite sums of on-site kernels retain exact on-site support. -/
theorem JetKernel.IsOnsite.finSum {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (hK : ∀ i, (K i).IsOnsite) :
    (JetKernel.finSum K).IsOnsite := by
  intro n a x hx
  simp only [JetKernel.finSum, (hK _ n a x hx), Finset.sum_const_zero]

/-- Sums of on-site kernels retain exact on-site support. -/
theorem JetKernel.IsOnsite.add {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (hK : K.IsOnsite) (hL : L.IsOnsite) : (K.add L).IsOnsite := by
  intro n a x hx
  simp only [JetKernel.add, hK n a x hx, hL n a x hx, add_zero]

/-- The pinned Fourier series of an on-site kernel is its literal
coefficient at the all-zero tuple. -/
theorem JetKernel.IsOnsite.fourier_eq {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    (hK : K.IsOnsite) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (q : Fin (n + 1) → ℝ × ℝ) :
    (∑' x : RGAnchoredPositionTuple n,
      K.value (n + 1) a x.val * Complex.exp (Complex.I *
        ((∑ i, jetLabelSign (a i).1 *
          momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))) =
      K.value (n + 1) a (fun _ => 0) := by
  let z : RGAnchoredPositionTuple n := ⟨fun _ => 0, rfl⟩
  rw [tsum_eq_single z]
  · simp [z, rgIntegerDisplacement, momentumPairing]
  · intro x hx
    have hd : ¬ ∀ i j, x.val i = x.val j := by
      intro he
      apply hx
      apply Subtype.ext
      funext i
      exact (he i 0).trans x.property
    rw [hK _ _ _ hd, zero_mul]

/-- The jet symbol of an on-site kernel is a finite polynomial. -/
theorem JetKernel.IsOnsite.symbol_eq {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    (hK : K.IsOnsite) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ) :
    K.symbol n α q = ∑ m : Fin (n + 1) → JetMultiIndex,
      K.value (n + 1) (fun i => (α i, m i)) (fun _ => 0) *
        jetWordMultiplier α m q := by
  unfold JetKernel.symbol
  congr 1
  funext m
  rw [hK.fourier_eq]

/-- Symbol addition is exact on on-site kernels. -/
theorem JetKernel.IsOnsite.symbol_add {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (hK : K.IsOnsite) (hL : L.IsOnsite) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ) :
    (K.add L).symbol n α q = K.symbol n α q + L.symbol n α q := by
  rw [(hK.add hL).symbol_eq, hK.symbol_eq, hL.symbol_eq]
  simp only [JetKernel.add, add_mul, Finset.sum_add_distrib]

/-- Symbols commute with finite sums of on-site kernels. -/
theorem JetKernel.IsOnsite.symbol_finSum {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (hK : ∀ i, (K i).IsOnsite)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    (JetKernel.finSum K).symbol n α q = ∑ i, (K i).symbol n α q := by
  rw [(JetKernel.IsOnsite.finSum K hK).symbol_eq]
  simp_rw [(hK _).symbol_eq]
  simp only [JetKernel.finSum, Finset.sum_mul]
  exact Finset.sum_comm

end TiltedIsing.Impl.RG
