-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryWickBranchStep

import Mathlib.Tactic

/-! # Closing the inherited branch series from the canonical arity comparison -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Summing the canonical arity estimate keeps the two possibilities
for a required tag. The marked child can already contain the tag, or
a different child can supply it. Setting the sibling tag budget to
zero yields the single-mark series. -/
theorem ordinaryWickMarkMass_branch_le_of_arityMass {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop)
    (lam x m q mt : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hq : 0 ≤ q) (hmt : 0 ≤ mt) (hsmall : lam * x ≤ 1)
    (hArityMass : ∀ r : ℕ, X.ordinaryWickMarkMassAtArity Y F j r κ b τ keep ≤
      ENNReal.ofReal
        (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
          ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal mt * ENNReal.ofReal x ^ (r + 1)) +
          ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
            (ENNReal.ofReal m * ENNReal.ofReal q * ENNReal.ofReal x ^ r))) :
    X.ordinaryWickMarkMass Y F j false κ b τ keep ≤
      ENNReal.ofReal (2 * lam * x * mt + 2 * lam * m * q) := by
  rw [X.ordinaryWickMarkMass_branch_eq_tsum_arity Y F j κ b τ keep]
  refine (ENNReal.tsum_le_tsum hArityMass).trans ?_
  simp only [mul_add, ENNReal.tsum_add]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (sineBranch_taggedSeries_le lam x mt hlam hx hmt hsmall)
    (item5_ordinaryBranch_distinctTag_series_le lam x m q hlam hx hm hq hsmall)

/-- Conditional inherited induction at the actual cutoff. The only
branching premise is the canonical arity comparison on the outgoing
occurrences. The unary term uses the earlier allocated mass. -/
theorem addressRemainderChange_ordinary_induction_of_arityMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hv : D.sampler.Valid D.shell (j + 2)) {κ b c₁ cΓ Ctrim E : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hE : 0 ≤ E) (htrim₀ : 0 ≤ Ctrim)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 / 96)
    (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1))
    (g : JetKernelOneStepPairingData D.p)
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell (j + 1)) c₁ cΓ)
    (hp : X.paired (j + 1) = rescalePairing g (1 + (X.history (j + 1)).2))
    (hζ : (1 + (X.history (j + 1)).2) ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history (j + 1)).2‖) +
      Real.sqrt cΓ / b ≤ 4 / 5)
    (lam x m q : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hsmall : lam * x ≤ 1)
    (hgap : Ctrim * ((4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) * E +
        (2 * lam * x * E + 2 * lam * m * q)) ≤
      ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) * E) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w
    ∀ (htrim : ∀ f : Item5OrdinaryRow → ENNReal,
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) f) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass f κ b s t)
    (hIH : Item5OrdinaryRow.mass A κ b s s ≤ ENNReal.ofReal E)
    (hArityMass : ∀ r : ℕ, X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ keep ≤
      ENNReal.ofReal
        (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
          ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal x ^ (r + 1)) +
          ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
            (ENNReal.ofReal m * ENNReal.ofReal q * ENNReal.ofReal x ^ r))),
    Item5OrdinaryRow.mass
      (fun r => (X.addressRemainderChange Y (j + 2) r.slot).cutoffMass F w) κ b t t ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * E) := by
  intro s t w A htrim hIH hArityMass
  have hBranchMass := X.ordinaryWickMarkMass_branch_le_of_arityMass Y F (j + 1)
    κ b τ keep lam x m q E hlam hx hm hq hE hsmall hArityMass
  exact X.addressRemainderChange_ordinary_induction_of_branchMass Y j F τ keep hv
    hκ hb hE (by positivity) htrim₀ hz hh hg g S hp hζ hreserve hgap htrim hIH hBranchMass

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
