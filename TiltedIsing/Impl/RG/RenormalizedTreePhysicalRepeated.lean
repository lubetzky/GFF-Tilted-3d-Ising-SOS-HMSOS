-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalRemainders
import Mathlib.Tactic

/-! # First-order gain of repeated-flavor physical quartics

§5.4.1 [`sec:infrared-scales`]. Exchanges of identical labels must be
performed on the conserving Fourier carrier before taking absolute
values. Their Fermi shifts cancel in the momentum difference.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Repeated-label physical coefficients have a first-order gain. This
holds in every degree, including a repeated-label quartic, and includes
arithmetic resonances among the Fermi points. -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_repeated_gain
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : RenormalizedPhysicalMomenta W α)
    (i j : Fin (k + 1)) (hij : i ≠ j) (hα : α i = α j)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ l, momentumNorm (q.quasi l) ≤ s) :
    ‖W.physicalFourier k α q.quasi‖ ≤ rgOrderedKernelSpatialMoment W.lattice k 1 * s := by
  let σ := Equiv.swap i j
  have ha (l : Fin (k + 1)) : α (σ l) = α l := by
    by_cases hi : l = i
    · subst l; simpa only [σ, Equiv.swap_apply_left] using hα.symm
    · by_cases hj : l = j
      · subst l; simpa only [σ, Equiv.swap_apply_right] using hα
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hac : α ∘ σ = α := funext ha
  let p := infraredPhysicalMomenta W.fermiPoint α q.quasi
  have hd (l : Fin (k + 1)) : momentumNorm (p l - p (σ l)) ≤ 2 * s := by
    dsimp [p, infraredPhysicalMomenta]
    rw [ha]
    by_cases hc : (α l).val % 2 = 0
    · simp only [infraredSignedMomentum, hc, ↓reduceIte]
      have he : (W.fermiPoint (infraredLabelFlavor (α l)) + q.quasi l) -
          (W.fermiPoint (infraredLabelFlavor (α l)) + q.quasi (σ l)) =
          q.quasi l - q.quasi (σ l) := by abel
      rw [he]
      have ht := infraredMomentumNorm_sub_le (q.quasi l) (q.quasi (σ l))
      linarith [hq l, hq (σ l)]
    · simp only [infraredSignedMomentum, hc, ↓reduceIte]
      have he : -(W.fermiPoint (infraredLabelFlavor (α l)) + q.quasi l) -
          -(W.fermiPoint (infraredLabelFlavor (α l)) + q.quasi (σ l)) =
          q.quasi (σ l) - q.quasi l := by abel
      rw [he]
      have ht := infraredMomentumNorm_sub_le (q.quasi (σ l)) (q.quasi l)
      linarith [hq l, hq (σ l)]
  have hp := infraredPhysicalFourier_permute W.lattice k σ α p q.conservation
  rw [hac] at hp
  have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap hij]
  rw [hsign, Int.cast_neg, Int.cast_one, neg_one_mul] at hp
  have hb := infraredFourier_difference_bound W.lattice k α p (p ∘ σ)
    (s := 2 * s) (by positivity) hd
  rw [hp] at hb
  have he : ‖rgOrderedKernelFourier W.lattice k α p -
      -rgOrderedKernelFourier W.lattice k α p‖ =
      2 * ‖rgOrderedKernelFourier W.lattice k α p‖ := by
    have hx : rgOrderedKernelFourier W.lattice k α p -
        -rgOrderedKernelFourier W.lattice k α p =
        (2 : ℂ) * rgOrderedKernelFourier W.lattice k α p := by ring
    rw [hx, norm_mul]
    norm_num
  rw [he] at hb
  rw [W.physicalFourier_eq k α q]
  change ‖rgOrderedKernelFourier W.lattice k α p‖ ≤ _
  linarith

end TiltedIsing.Impl.RG
