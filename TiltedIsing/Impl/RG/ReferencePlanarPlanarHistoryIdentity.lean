-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBlockHistoryLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusOrderedBlockEncoding
import Mathlib.Tactic

/-! # The actual fixed-cutoff planar increment in its history expansion -/

public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- A full block family has a block owning any chosen bare label. -/
theorem referencePlanar_incomingFamily_nonempty {r q : ℕ} [Nonempty (Fin (r+q))]
    (S : referenceUV_incomingFamilies (r := r) (q := q)) : S.val.Nonempty := by
  classical
  let order : ReferenceUVOrderedIncomingFamilies (Fin (r+q)) (2*(r+q)) (Fintype.card S.val) :=
    ⟨⟨S.val, referenceUV_incomingFamily_full S⟩, (Fintype.equivFin S.val).symm⟩
  let b := referenceUV_orderedIncomingOwner order (Classical.choice inferInstance)
  exact ⟨(order.2 b).val, (order.2 b).property⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual planar shell increment at fixed upper cutoff, paired on
a fixed signed chart, equals the finite sum of incoming block readouts.
Each readout keeps the original polarization and sums the connected
histories of its active balanced placements. -/
theorem referencePlanar_p115_shellIncrement_wrappedPair_eq_histories
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (N : ℕ) (hh : h + (N : ℤ) ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let P := referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+N) j -
      referencePlanar_widthCoefficient (r := r) w χ α h N j
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor L₀ j P]) =
      ∑ S ∈ A.attach, referencePlanar_p115_blockHistoryPair w h N S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
        (referencePlanar_incomingFamily_nonempty S) χ u α j L₀ F := by
  classical
  intro A P
  have hactual := referencePlanar_widthShellBlockDifferences_wrappedPair_tendsto (r := r)
    w hw M h N hh χ u α j L₀ F hF K hFb
  dsimp only at hactual
  have hhist := tendsto_finsetSum A.attach fun S _ =>
    referencePlanar_p115_blockHistoryPair_tendsto w hw M h N hh S.val
      (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
      (referencePlanar_incomingFamily_nonempty S) χ u α j L₀ F hF K hK hFb
  apply tendsto_nhds_unique hactual
  refine hhist.congr' ?_
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
  let R := referencePlanar_side k / w
  have hR : 0 < R := div_pos (referencePlanar_side_pos k) hw
  let L := w * R
  have hL : 0 < L := mul_pos hw hR
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  let v := referencePlanar_widthTorusPotential R w hR hw
  have hv : Continuous v := (hpot R hR ((one_le_div hw).2 hk)).continuous
  have he := referencePlanar_torusShellIncrement_eq_blockDifferences (r := r)
    L hL M h N hh v hv χ u α j
  have hsum := referencePlanar_torusShellIncrement_wrappedPair_eq_sum (r := r)
    L hL M h N hh v hv χ u α j L₀ F hF K hFb
  dsimp only at he hsum ⊢
  rw [← he]
  exact hsum.symm

end TiltedIsing.Impl.RG
