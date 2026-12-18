-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolLowCongruence
public import TiltedIsing.Impl.RG.JetKernelReduction
import Mathlib.Tactic

/-! # Deletion of null quadratic sectors on all actual low families

§5.4.1 [`sec:infrared-scales`]. Separation is
part of the physical interaction data. No flavor conservation of its
lattice coefficients is assumed. The result concerns every finite jet
kernel on the same physical carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Deletion leaves the physical symbol unchanged, even if the raw
cross-flavor coefficients themselves are nonzero. -/
theorem JetKernel.reduce_symbolEquivalent (W : RenormalizedQuasiparticleInteraction)
    (K : JetKernel W.fermiPoint) : K.reduce.SymbolEquivalent W.radius K := by
  intro n α q hq
  unfold JetKernel.symbol
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply tsum_congr
  intro z
  by_cases hc : jetCrossQuadratic (fun i => (α i, m i))
  · have hn : n = 1 := by have := hc.1; omega
    subst n
    by_cases hb : InfraredBalancedLabels α
    · have hne := (jetCrossQuadratic_two _).mp hc
      have hp : RenormalizedPhysicalMomenta W α := ⟨q, hq.1, hq.2⟩
      exact False.elim (hne (hp.quadratic_sameFlavor hb))
    · have hz : K.value 2 (fun i => (α i, m i)) z.val = 0 :=
        K.support 2 _ (fun h => hb h.2.2) _
      simp only [JetKernel.reduce, if_pos hc, hz]
  · simp only [JetKernel.reduce, if_neg hc]

/-- The full statement on the actual finite-norm carrier, with all field,
derivative and spectral sums retained in the low form. -/
theorem JetKernel.FiniteAt.reduce_lowEquivalent
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hRπ : W.radius < Real.pi) :
    K.reduce.LowEquivalent W.radius K := by
  have hred : K.reduce.FiniteAt κ ρ s := (K.reduce_normAt_le κ ρ s).trans_lt hK
  exact (K.reduce_symbolEquivalent W).lowEquivalent_of_finiteAt W.radius_pos hRπ
    hred hK hκ hρ hs

end TiltedIsing.Impl.RG
