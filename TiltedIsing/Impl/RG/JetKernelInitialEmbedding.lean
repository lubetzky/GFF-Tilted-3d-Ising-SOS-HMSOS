-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
public import TiltedIsing.Impl.RG.JetKernelWordMass
import Mathlib.Tactic

/-!
# Initial interactions as zero-jet kernels

 This embedding keeps the actual unpinned Fermi-phase
kernel. It neither selects conserving flavors nor projects external legs.
The constant term is outside the source-free nonconstant carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The pair-ordered lattice interaction has the full permutation law,
obtained from its transposition law without a distinct-label premise. -/
theorem RGTranslationInvariantOrderedKernel.coefficient_permute
    (W : RGTranslationInvariantOrderedKernel) (n : ℕ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    W.coefficient n (α ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) * W.coefficient n α x := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap π i j hij ih =>
    change W.coefficient n ((α ∘ π) ∘ Equiv.swap i j)
      ((x ∘ π) ∘ Equiv.swap i j) = _
    rw [show W.coefficient n ((α ∘ π) ∘ Equiv.swap i j)
      ((x ∘ π) ∘ Equiv.swap i j) = -W.coefficient n (α ∘ π) (x ∘ π) from
        W.alternating n i j hij (α ∘ π) (x ∘ π), ih]
    simp [map_mul, Equiv.Perm.sign_swap hij]

/-- Fermi decomposition preserves the full exterior sign exactly. -/
theorem RenormalizedQuasiparticleInteraction.kernel_permute
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    W.kernel n (α ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) * W.kernel n α x := by
  have hp : infraredFermiPhase W.fermiPoint (α ∘ π) (x ∘ π) =
      infraredFermiPhase W.fermiPoint α x := by
    unfold infraredFermiPhase
    congr 2
    exact Equiv.sum_comp π (fun i => (sourceMomentumDot
      (infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))))
        (rgIntegerDisplacement (x i)) : ℂ))
  rw [kernel, W.lattice.coefficient_permute, hp, kernel]
  ring

/-- The actual initial interaction, with zero derivatives on each leg.
Balance and exterior covariance come from the physical input. -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.toJetKernel
    (W : RenormalizedQuasiparticleInteraction) : JetKernel W.fermiPoint where
  value n a x := if 2 ≤ n ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
    W.kernel n (fun i => (a i).1) x else 0
  antisymmetric n a x π := by
    have he : (∀ i, (a (π i)).2 = JetMultiIndex.zero) ↔
        ∀ i, (a i).2 = JetMultiIndex.zero := by
      constructor
      · intro h i
        simpa using h (π.symm i)
      · intro h i
        exact h (π i)
    simp only [Function.comp_apply, he]
    split_ifs
    · exact W.kernel_permute n (fun i => (a i).1) x π
    · simp
  support n a h x := by
    split_ifs with ha
    · have hb : ¬ InfraredBalancedLabels (fun i => (a i).1) := by
        intro hb
        obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ hb
        exact h ⟨ha.1, ⟨m, by omega⟩, hb⟩
      simp [kernel, W.balanced n _ hb]
    · rfl
  translate n a x z := by
    split_ifs
    · exact W.kernel_translate n _ x z
    · simp

/-- On every nonconstant zero-jet word the embedding is exactly the
original physical kernel, including cross-flavor quadratic sectors. -/
theorem RenormalizedQuasiparticleInteraction.toJetKernel_zeroJets
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ) (hn : 2 ≤ n)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    W.toJetKernel.value n (fun i => (α i, JetMultiIndex.zero)) x = W.kernel n α x := by
  simp [toJetKernel, hn]

/-- The embedding has no derivative coefficients. This fact is needed
for the sharper initial trimming bound, rather than the scale-gap bound. -/
theorem RenormalizedQuasiparticleInteraction.toJetKernel_derivative
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ) (a : Fin n → JetLeg)
    (ha : ∃ i, (a i).2 ≠ JetMultiIndex.zero) (x : Fin n → ℤ × ℤ) :
    W.toJetKernel.value n a x = 0 := by
  have hh : ¬ ∀ i, (a i).2 = JetMultiIndex.zero := by simpa using ha
  simp [toJetKernel, hh]

/-- The embedding introduces no multiplicity from derivative words.
The full degree factorial remains explicit for comparison with the
source endpoint's nonroot factorial. -/
theorem RenormalizedQuasiparticleInteraction.toJetKernel_degreeNorm
    (W : RenormalizedQuasiparticleInteraction) (κ s : ℝ) (n : ℕ) :
    W.toJetKernel.degreeNorm κ s n =
      (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        ∑ α : Fin (n + 2) → Fin 4, ∑' z : RGAnchoredPositionTuple (n + 1),
          ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ * jetPositionWeight κ s z.val) := by
  unfold JetKernel.degreeNorm
  rw [tsum_fintype]
  congr 1
  have he (a : Fin (n + 2) → JetLeg) :
      W.toJetKernel.sectorNorm κ s (n + 1) a =
        if (∀ i, (a i).2 = JetMultiIndex.zero) then
          ∑' z : RGAnchoredPositionTuple (n + 1),
            ENNReal.ofReal (‖W.kernel (n + 2) (fun i => (a i).1) z.val‖ *
              jetPositionWeight κ s z.val) else 0 := by
    rw [W.toJetKernel.sectorNorm_eq_at κ s (n + 1) a 0]
    by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
    · have ho : jetWordOrder a = 0 := by
        simp [jetWordOrder, ha, JetMultiIndex.order, JetMultiIndex.zero]
      simp [toJetKernel, ha, ho]
    · simp [toJetKernel, ha]
  simp_rw [he]
  exact jetWord_sum_prescribed_derivatives (M := ENNReal) (n + 2)
    (fun _ => JetMultiIndex.zero) (fun α => ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ * jetPositionWeight κ s z.val))

end TiltedIsing.Impl.RG
