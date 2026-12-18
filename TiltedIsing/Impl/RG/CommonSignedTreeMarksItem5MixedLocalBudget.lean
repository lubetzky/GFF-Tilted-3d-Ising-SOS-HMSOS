-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
import Mathlib.Tactic

/-! # The retained activity of a prescribed ordinary endpoint

The centered positive-shell decomposition uses separate old-slope and
kinetic-subtraction coefficients. Their common dimensionless budget
comes from the tagged local vector and ratio of the mixed cursor.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The ordinary local cost on the actual chronological cursor pays
the activity of the tagged endpoint. Both terms of the split slope
are included before using the sine line estimates. -/
theorem mixed_oldUnitWeightedLocalCost_le_of_tag {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (cursor : ℕ)
    {κWide b ρ Cend Cz Cs c₁ cΓ M δ η q : ℝ} {J t : ℕ} {tags : Set (Option ℕ)}
    (hb : 1 ≤ b) (hSmall : max δ (Cz * δ ^ 2) ≤ 1)
    (hX : X.Admissible κWide b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hx : X.OrdinaryEndpointBudget κWide b J tags q)
    (hy : Y.OrdinaryEndpointBudget κWide b J tags q) (ht : t ≤ J) (htag : some t ∈ tags) :
    let c := ((X.toPrimitive.replaceBefore Y.toPrimitive cursor).history t).1
    let z := ((X.toPrimitive.replaceBefore Y.toPrimitive cursor).history t).2
    D.oldUnitWeightedLocalCost b c z ≤
      (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) * q := by
  rw [← X.toPrimitive_replaceBefore Y cursor]
  let P := X.replaceBefore Y cursor
  let c := (P.history t).1
  let z := (P.history t).2
  change D.oldUnitWeightedLocalCost b c z ≤ _
  have htagged : ‖c‖ + ‖z‖ ≤ q := (ordinaryEndpointBudget_replaceBefore hx hy cursor).2 t ht htag
  obtain ⟨hc, hz, _⟩ := (admissible_replaceBefore hX hY cursor).2.2.2.2.2.2 t ht
  let ε := min q 1
  have hcb : ‖c‖ ≤ ε :=
    le_min (le_trans (le_add_of_nonneg_right (norm_nonneg z)) htagged)
      (hc.trans ((le_max_left _ _).trans hSmall))
  have hzb : ‖z‖ ≤ ε :=
    le_min (le_trans (le_add_of_nonneg_left (norm_nonneg c)) htagged)
      (hz.trans ((le_max_right _ _).trans hSmall))
  refine (sineLocalCost_le D b hb c z ε (min_le_right _ _)
    (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le c).trans hcb))
    (fun w a => (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans
      ((norm_fst_le c.2).trans ((norm_snd_le c).trans hcb))))
    ((norm_snd_le c.2).trans ((norm_snd_le c).trans hcb)) hzb).trans ?_
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
