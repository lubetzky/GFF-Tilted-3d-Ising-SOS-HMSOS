-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-!
# Exact initial symbol representation

 [`sec:infrared-scales`]. The zero-jet
embedding has exactly the source's physical Fourier coefficient.
This equality holds before restricting to the conserving carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Signed physical momentum splits into Fermi momentum and the signed
quasi-momentum, with the source's black/white convention. -/
theorem jetPhysicalMomentum_pairing (p q x : ℝ × ℝ) (α : Fin 4) :
    sourceMomentumDot (infraredSignedMomentum α (p + q)) x =
      sourceMomentumDot (infraredSignedMomentum α p) x +
        jetLabelSign α * momentumPairing q x := by
  unfold infraredSignedMomentum jetLabelSign momentumPairing sourceMomentumDot
  split_ifs <;> simp <;> ring

/-- The initial jet symbol is the source Fourier coefficient at every
momentum. There is no norm comparison or change of representative here.

`n≥1` excludes the constant/linear degrees outside the
nonconstant carrier; `α,q` are arbitrary. Restriction to the physical
carrier gives the source's effective-action identity at the initial scale. -/
theorem RenormalizedQuasiparticleInteraction.toJetKernel_symbol
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ) (hn : 1 ≤ n)
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    W.toJetKernel.symbol n α q =
      rgOrderedKernelFourier W.lattice n α (infraredPhysicalMomenta W.fermiPoint α q) := by
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    unfold rgOrderedKernelFourier
    apply tsum_congr
    intro x
    rw [W.toJetKernel_zeroJets _ (by omega)]
    unfold RenormalizedQuasiparticleInteraction.kernel infraredFermiPhase
      rgOrderedKernelFourierPhase infraredPhysicalMomenta
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal (jetPhysicalMomentum_pairing _ _ _ _).symm
  · intro m _ hm
    have hm' : ∃ i, m i ≠ JetMultiIndex.zero := by
      by_contra hh
      push_neg at hh
      exact hm (funext hh)
    have hz (x : RGAnchoredPositionTuple n) :
        W.toJetKernel.value (n + 1) (fun i => (α i, m i)) x.val = 0 :=
      W.toJetKernel_derivative _ _ hm' _
    simp only [hz, zero_mul, tsum_zero]
  · simp

/-- On the physical carrier the embedding is exactly the previously
registered Fourier interaction. -/
theorem RenormalizedQuasiparticleInteraction.toJetKernel_symbol_physical
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ) (hn : 1 ≤ n)
    (α : Fin (n + 1) → Fin 4) (q : RenormalizedPhysicalMomenta W α) :
    W.toJetKernel.symbol n α q.quasi = W.fourier n α q :=
  W.toJetKernel_symbol n hn α q.quasi

end TiltedIsing.Impl.RG
