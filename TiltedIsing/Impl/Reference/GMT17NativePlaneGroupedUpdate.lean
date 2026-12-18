-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedTrees
import Mathlib.Tactic

/-! # Ordered sums of renormalized plane coefficients

The order is the number of children of the root, as in (6.52) and (6.58).
At the top scale there is no renormalization of a child tree. The
unconditional inner sum is then over the connected top-shell Pfaffians
with their bare words. At later scales the unconditional inner sum is
over the signed tree groups from (6.58)–(6.65), with all finite field
choices of the remainders summed through the contractions inside each
group. The alternating extraction is from the resulting finite group.
The outer sum over insertion counts is unconditional. It uses the
factorial of (6.52) and excludes the no-fast linear carry.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- One signed, renormalized positive-external-degree insertion order. -/
noncomputable def planeGroupedConnectedOrder (K : ℕ → PlaneKernel)
    (j s m : ℕ) (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  match j with
  | 0 => planeRawConnectedOrder 0 (K 0) s m w
  | j + 1 => ∑' D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum (j + 1)) (s + 1) m,
      planeGroupedRootTerm K (j + 1) w D

/-- The convergence guard for the inner sum at one order. -/
def PlaneGroupedConnectedOrderSummable (K : ℕ → PlaneKernel)
    (j s m : ℕ) (w : Fin (2 * (m + 1)) → Leg) : Prop :=
  match j with
  | 0 => Summable (fun D : PlaneWickDatum (s + 1) m =>
      planeWickTerm (planeCovariance 0 (planeRatio (K 0))) (planePrepared (K 0)) w D)
  | j + 1 => Summable (fun D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum (j + 1)) (s + 1) m =>
      planeGroupedRootTerm K (j + 1) w D)

/-- Coefficientwise sum of (6.52), grouped by the renormalized children
of (6.58). The history is used only through the input scale j. The
linear carry is the prepared action in (6.46). -/
def PlaneGroupedConnectedUpdate (K : ℕ → PlaneKernel) (j : ℕ) (U : PlaneKernel) : Prop :=
  ∀ m w, (∀ s, PlaneGroupedConnectedOrderSummable K j s m w) ∧
    HasSum (fun s => planeGroupedConnectedOrder K j s m w) (U m w - planePrepared (K j) m w)

/-- The top child in (6.58) is the bare prepared word, so the original
Pfaffian sum and its convergence clause apply verbatim. -/
theorem planeGroupedConnectedUpdate_top {K : ℕ → PlaneKernel} {U : PlaneKernel} :
    PlaneGroupedConnectedUpdate K 0 U ↔ PlaneRawConnectedUpdate 0 (K 0) U :=
  Iff.rfl

/-- A lower-shell order has the alternating representative of (6.6). -/
theorem planeGroupedConnectedOrder_succ_alternating (K : ℕ → PlaneKernel) (j s m : ℕ)
    (w : Fin (2 * (m + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    planeGroupedConnectedOrder K (j + 1) s m (w ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeGroupedConnectedOrder K (j + 1) s m w := by
  simp only [planeGroupedConnectedOrder, planeGroupedRootTerm_alternating, tsum_mul_left]

theorem planeGroupedConnectedOrder_congr_prefix {K H : ℕ → PlaneKernel}
    (j : ℕ) (h : ∀ k ≤ j, K k = H k) (s m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
    planeGroupedConnectedOrder K j s m w = planeGroupedConnectedOrder H j s m w := by
  cases j with
  | zero => simp only [planeGroupedConnectedOrder, h 0 le_rfl]
  | succ j =>
    simp only [planeGroupedConnectedOrder]
    exact tsum_congr (planeGroupedRootTerm_congr_prefix _ h w)

/-- At any finite prefix the order sum determines the complete output
kernel uniquely. -/
theorem planeGroupedConnectedUpdate_unique_of_prefix {K H : ℕ → PlaneKernel} {j : ℕ}
    {U V : PlaneKernel} (h : ∀ k ≤ j, K k = H k)
    (hU : PlaneGroupedConnectedUpdate K j U) (hV : PlaneGroupedConnectedUpdate H j V) : U = V := by
  funext m w
  have hs := (hU m w).2
  simp_rw [planeGroupedConnectedOrder_congr_prefix j h, h j le_rfl] at hs
  exact sub_left_injective (hs.unique (hV m w).2)

theorem planeGroupedConnectedUpdate_zero (j : ℕ) :
    PlaneGroupedConnectedUpdate (fun _ => 0) j 0 := by
  cases j with
  | zero => exact planeGroupedConnectedUpdate_top.mpr (planeRawConnectedUpdate_zero 0)
  | succ j =>
    intro m w
    simp [PlaneGroupedConnectedOrderSummable, planeGroupedConnectedOrder]

/-- The summed fast contribution on the domain of the guarded update. -/
noncomputable def planeGroupedFastContribution (K : ℕ → PlaneKernel) (j : ℕ) : PlaneKernel :=
  fun m w => ∑' s, planeGroupedConnectedOrder K j s m w

theorem planeGroupedConnectedUpdate_apply {K : ℕ → PlaneKernel} {j : ℕ} {U : PlaneKernel}
    (h : PlaneGroupedConnectedUpdate K j U) (m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
    U m w = planePrepared (K j) m w + planeGroupedFastContribution K j m w := by
  rw [planeGroupedFastContribution, (h m w).2.tsum_eq, add_sub_cancel]

theorem planeGroupedFastContribution_congr_prefix {K H : ℕ → PlaneKernel}
    (j : ℕ) (h : ∀ k ≤ j, K k = H k) :
    planeGroupedFastContribution K j = planeGroupedFastContribution H j := by
  funext m w
  exact tsum_congr (fun s => planeGroupedConnectedOrder_congr_prefix j h s m w)

end TiltedIsing.Impl.Reference.GMT17Native
