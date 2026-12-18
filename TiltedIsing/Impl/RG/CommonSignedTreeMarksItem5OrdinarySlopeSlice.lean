-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAddressActivity

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport
import Mathlib.Tactic

/-! # The slope slices of the actual ordinary Wick cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- The chosen orientation carries exactly the requested labels and
direction. Its coefficient is a unit because the actual local amplitude
is stored separately in the centered child. -/
theorem item5OrientedSlope_spec {i : Fin (r + 1)}
    {α : Fin (q + q + n) → JetLeg} {w axis : Fin 2} {L : WickSineLeaf a i}
    (h : item5OrientedSlope a i α w axis = some L) :
    L.flavor = w ∧ L.axis = axis ∧ L.coefficient = 1 ∧
      (fun k : Fin 2 => α ((a.words i).get (Fin.cast L.length_eq.symm (L.order k)))) =
        jetQuadraticWord w JetMultiIndex.zero := by
  classical
  let P (leaf : WickSineLeaf a i) : Prop :=
    leaf.flavor = w ∧ leaf.axis = axis ∧ leaf.coefficient = 1 ∧
      (fun k : Fin 2 => α ((a.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord w JetMultiIndex.zero
  change (if h : ∃ leaf, P leaf then some (Classical.choose h) else none) = some L at h
  split at h
  · rename_i hex
    have he := Option.some.inj h
    subst L
    exact Classical.choose_spec hex
  · cases h

/-- On a complete label, the actual centered child depends on the
position only through its relative two-site word. Pinning the fixed
slot identifies it with the established on-site slope slice. -/
theorem item5CenteredChild_slope_eq_centeredInput
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt)
    (w axis : Fin 2) (c : ℂ) (L : WickSineLeaf a i)
    (hL : item5OrientedSlope a i (Prod.fst ∘ z) w axis = some L)
    (V : Raw) :
    let input : Item5InputComponent.Value := ⟨V, some ((w, axis), c)⟩
    let x k := (z ((a.words i).get k)).2
    let y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0} :=
      ⟨fun k => ((z ((a.words i).get k)).1, x k - x L.fixed), sub_self _⟩
    let L' : WickSineLeaf a i := { L with coefficient := c }
    ∀ (D : KernelChart) (s : ℝ),
      (item5CenteredChild a mask input i z).2 =
        wickSineCenteredInput s mask (fun _ => JetKernel.zero D.p) (some L') L.fixed y := by
  classical
  intro input x y L' D s
  obtain ⟨hflavor, _, hcoef, hword⟩ := item5OrientedSlope_spec hL
  have hamp : c * L.amplitude = L'.amplitude := by
    simp only [WickSineLeaf.amplitude, hcoef, one_mul, L', mul_assoc]
  have hcenter : x L.moving = x L.fixed ↔ y = L'.center := by
    constructor
    · intro hx
      apply L'.eq_center_of_matching y (sub_eq_zero.mpr hx)
      simpa only [L', hflavor, y, Function.comp_apply] using hword
    · intro hy
      exact sub_eq_zero.mp (congrArg (fun v => (v.val L.moving).2) hy)
  change (item5CenteredChild a mask ⟨V, some ((w, axis), c)⟩ i z).2 = _
  unfold item5CenteredChild wickSineCenteredInput
  simp only [hL, hamp]
  change (if mask i (fun k => (y.val k).1) ∧ x L.moving = x L.fixed then L'.amplitude else 0) =
    if y = L'.center ∧ mask i (fun k => (L'.center.val k).1) then L'.amplitude else 0
  by_cases hy : y = L'.center
  · have hx := hcenter.mpr hy
    have hlabels := congrArg (fun v => fun k => (v.val k).1) hy
    by_cases hm : mask i (fun k => (L'.center.val k).1)
    · have hm' : mask i (fun k => (y.val k).1) := hlabels.symm ▸ hm
      exact (ite_eq_left ⟨hm', hx⟩).trans (ite_eq_left ⟨hy, hm⟩).symm
    · have hm' : ¬ mask i (fun k => (y.val k).1) := hlabels.symm ▸ hm
      exact (ite_eq_right (fun h => hm' h.1)).trans (ite_eq_right (fun h => hm h.2)).symm
  · have hx : x L.moving ≠ x L.fixed := fun h => hy (hcenter.mp h)
    simp only [hx, and_false, hy, false_and, ite_false]

/-- The primitive jet and displacement factors of a complete channel
charge each moved child exactly once, including a move on a surviving
minor slot. -/
theorem item5CenteredLegCost_product
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf a i))
    (R s : ℝ) (l m : Fin q → JetLeg) :
    let α i := wickSineAxis L (Fin.castAdd n (Fin.castAdd q i))
    let β j := wickSineAxis L (Fin.castAdd n (Fin.natAdd q j))
    ((∏ i, item5CenteredLegCost R s (α i) (l i)) *
      ∏ j, item5CenteredLegCost R s (β j) (m j)) =
      (∏ i, (L i).elim 1 (fun _ => R)) * s ^ (jetWordOrder l + jetWordOrder m) := by
  exact wickSineAxis_jetFactor_product L R s l m

/-- Each actual old-local or kinetic slope costs its own normalized
coefficient with the radius paid at the moving contracted field. -/
theorem item5_centeredSlope_activity_le {s R M : ℝ}
    (b : ℝ) (hs : 0 < s) (hR : 0 ≤ R) (hcap : R ≤ M * s)
    (w : Fin 2) (c : ℂ) :
    wickSineLabelActivity b s (fun _ l => R * wickSineSlopeLabelSlice w c l) ≤
      ENNReal.ofReal (M * (b ^ 2 * ‖c‖)) := by
  refine (wickSineLabelActivity_slope_le b s R hs hR w c).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    b ^ 2 * (R / s) * ‖c‖ = (R / s) * (b ^ 2 * ‖c‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hcap) (by positivity)

/-- The two prescribed slopes at a positive shell use the same incoming
field ratio but retain their separate coefficient budgets. Charging the
displacement radius makes both budgets dimensionless. -/
theorem item5_centeredSlope_activities_le {D : KernelChart} {j : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (w axis : Fin 2)
    (b : ℝ) {R M : ℝ} (hR : 0 ≤ R) (hcap : R ≤ M * infraredScale D.shell j) :
    let V := Item5CenteredState.localState D
    let s := infraredScale D.shell j
    let z := KernelChart.z H
    let c := (H (Fin.last j)).1
    let A (kind : Item5InputComponent) := wickSineLabelActivity b s (fun _ l =>
      ((V.component H Γ [] kind).slope.elim 0 (fun p => R * wickSineSlopeLabelSlice p.1.1 p.2 l)))
    A (.oldSlope w axis) ≤
      ENNReal.ofReal (M * (b ^ 2 * (‖(1 + z)⁻¹‖ * ‖c.2.1 w axis + z * D.unitJet w axis‖))) ∧
    A (.kinetic w axis) ≤
      ENNReal.ofReal (M * (b ^ 2 * (‖(1 + z)⁻¹‖ * ‖z * D.unitJet w axis‖))) := by
  intro V s z c A
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  constructor
  · simpa only [A, Item5CenteredState.component, Option.elim_some, norm_mul] using
      item5_centeredSlope_activity_le b hs hR hcap w ((1 + z)⁻¹ * (c.2.1 w axis + z * D.unitJet w axis))
  · simpa only [A, Item5CenteredState.component, Option.elim_some, norm_mul, norm_neg] using
      item5_centeredSlope_activity_le b hs hR hcap w ((1 + z)⁻¹ * -(z * D.unitJet w axis))

end TiltedIsing.Impl.RG.Packet3
