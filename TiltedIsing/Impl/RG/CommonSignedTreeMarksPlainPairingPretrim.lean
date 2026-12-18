-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorBranchPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelUnits
import Mathlib.Tactic

/-! # Ordinary non-carry addresses of a varied plain covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- Bound the canonical unary rows at an arbitrary old-unit pairing.
The outgoing normalization retains the exact occurrence indices. This is
the ordinary pretrim estimate used on the complex covariance disc, with
the normalization convention of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelRoots.self_joinedPretrimMass_of_joined {p} (U : KernelRoots p)
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hU : ∀ i, wickJoinedNormAt (U.term i) κ b s < ⊤) :
    (∑' a : JetKernelOneStepCanonicalSelfIndex × U.Ix,
      (wickJoinedReweight
        ((JetKernel.oneStepCanonicalSelf g a.1 (U.term a.2)).normalize ζ) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) *
        (∑' i, wickJoinedNormAt (U.term i) κ b s) := by
  let f (a : JetKernelOneStepCanonicalSelfIndex × U.Ix) :=
    (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf g a.1 (U.term a.2)).normalize ζ)
      κ s).pretrimNorm κ b s
  let L := ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2)
  have hpoint (i : U.Ix) :
      (∑' d, f (d, i)) ≤ L * wickJoinedNormAt (U.term i) κ b s :=
    wickJoined_canonical_self_pretrim_estimate_of_finite S hb hκ ζ hz hreserve (U.term i) (hU i)
  change (∑' a, f a) ≤ L * _
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm (f := fun d i => f (d, i)),
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hpoint

/-- Bound the canonical ordered branching rows at an arbitrary old-unit
pairing. The positive sum keeps the original sibling factorial. -/
theorem KernelRoots.branch_joinedPretrimMass_of_joined {p} (U : KernelRoots p)
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hU : (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x) :
    let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
    (∑' a : B, (wickJoinedReweight (((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1
      (fun i => U.term (a.2.2 i))).smul ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ)
      κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  intro B
  let A (i : U.Ix) := wickJoinedNormAt (U.term i) κ b s
  let F (a : B) := (wickJoinedReweight (((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1
    (fun i => U.term (a.2.2 i))).smul ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ)
    κ s).pretrimNorm κ b s
  have htag : (∑' i : {i : U.Ix // U.initialR i = true}, A i.val) ≤ ENNReal.ofReal x :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective A).trans hU
  apply (U.branchSeries_le_of_tuple_mass g A (c₁ / cΓ) x x
    (div_nonneg S.line_pos.le S.gram_pos.le) hx hx hsmall hU htag F ?_).1
  intro r a
  have hf i : A (a i) < ⊤ := (ENNReal.le_tsum (a i)).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  dsimp only [F]
  have h := wickJoined_canonical_branching_pretrim_estimate_of_finite S hb hκ ζ
    (r := r + 1) (by omega) hζ hreserve (fun i => U.term (a i)) hf
  simpa only [show r + 1 + 1 = r + 2 from rfl, show r + 2 - 1 = r + 1 by omega,
    one_div, inv_pow] using h

end TiltedIsing.Impl.RG.Packet3
