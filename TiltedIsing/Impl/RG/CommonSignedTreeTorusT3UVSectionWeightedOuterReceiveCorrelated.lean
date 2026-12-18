-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLeg
import Mathlib.Tactic

/-! # Keep the outgoing-site and receiver-column pairing in a weighted outer row

The uncorrelated outer-receive estimate is useful when the outgoing constants are uniform in the
site. For a spatial weight, retain the receiver column belonging to each outgoing site; this is the
finite convolution form needed for a volume-uniform pinned-leg estimate.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The weighted outer-receive sum is bounded by the sum of the outgoing-site column masses times
their matching receiver masses, without replacing the matched receiver columns by a global sum. -/
theorem uvOuterReceive_weighted_pinnedSum_correlated_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) {m d : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {ι : Type*} [Fintype ι]
    (v : ι → GeneratorSpace d) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (l : JetLeg × Q[T]) :
    ∑ i, weight i *
      ‖uvFieldNativeSection_outerReceive G ix C J rB rW out (v i) l‖ ≤
      ∑ j, (∑ i, weight i *
        ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) *
        (∑ w : Fin 2,
          ‖uvFieldNativeSection_receive ix C J
            ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
              torusFirstStepModeQuotientEquiv T (out j).1) l‖) := by
  classical
  let u (jw : Fin (2 * d) × Fin 2) : JetLeg × Q[T] :=
    ((if (out jw.1).2 then jetWhiteLabel jw.2 else jetBlackLabel jw.2, JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T (out jw.1).1)
  let S (j : Fin (2 * d)) : ℝ := ∑ w : Fin 2,
    ‖uvFieldNativeSection_receive ix C J (u (j, w)) l‖
  have hS (j : Fin (2 * d)) : 0 ≤ S j :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hstep :
      ∑ i, weight i *
        ‖uvFieldNativeSection_outerReceive G ix C J rB rW out (v i) l‖ ≤
      ∑ i, ∑ j, (weight i *
        ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * S j := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      weight i * ‖uvFieldNativeSection_outerReceive G ix C J rB rW out (v i) l‖ ≤
          weight i * ∑ j, ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW
            (out j).2‖ * S j :=
        mul_le_mul_of_nonneg_left
          (uvOuterReceive_norm_le G ix C J rB rW out (v i) l) (hw i)
      _ = ∑ j, (weight i *
          ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * S j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hswap :
      ∑ i, ∑ j, (weight i *
        ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * S j =
      ∑ j, (∑ i, weight i *
        ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * S j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul]
  simpa only [u, S] using hstep.trans_eq hswap

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
