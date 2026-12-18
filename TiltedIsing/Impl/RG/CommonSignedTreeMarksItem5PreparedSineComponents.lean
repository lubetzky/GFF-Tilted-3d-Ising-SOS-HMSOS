-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredPrefix

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import Mathlib.Tactic

/-! # Physical coefficients of the selected centered input components -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Restore the raw kernel of a single centered component. A slope's
amplitude is stored in the original incoming field units. -/
noncomputable def Item5InputComponent.Value.displacedRaw
    (p : Fin 2 → ℝ × ℝ) (U : Item5InputComponent.Value) : Raw :=
  match U.slope with
  | none => U.regular
  | some ((w, a), c) => ((sineSlope p w a).smul c).value

/-- In the grouped raw Wick formula, the prepared slope is already in
the stored jet units and can be inserted at jet scaling one. -/
theorem Item5InputComponent.Value.displacedRaw_eq_slope_of_some
    (p : Fin 2 → ℝ × ℝ) (U : Item5InputComponent.Value)
    (w a : Fin 2) (c : ℂ) (hs : U.slope = some ((w, a), c)) :
    U.displacedRaw p = (((sineSlope p w a).smul c).rescaleJets 1).value := by
  rw [displacedRaw, hs]
  funext n l x
  simp only [JetKernel.rescaleJets, Complex.ofReal_one, one_pow, one_mul]

private theorem item5_sum_inputComponents (f : Item5InputComponent → ℂ) :
    (∑ c ∈ Item5InputComponent.all, f c) =
      f .regular + f .quartic + (∑ w, f (.mass w)) +
        (∑ wa : Fin 2 × Fin 2, f (.oldSlope wa.1 wa.2)) +
        (∑ wa : Fin 2 × Fin 2, f (.kinetic wa.1 wa.2)) := by
  have hm : Function.Injective Item5InputComponent.mass := fun _ _ h => Item5InputComponent.mass.inj h
  have ho : Function.Injective (fun wa : Fin 2 × Fin 2 => Item5InputComponent.oldSlope wa.1 wa.2) :=
    fun i k h => Prod.ext (Item5InputComponent.oldSlope.inj h).1 (Item5InputComponent.oldSlope.inj h).2
  have hk : Function.Injective (fun wa : Fin 2 × Fin 2 => Item5InputComponent.kinetic wa.1 wa.2) :=
    fun i k h => Prod.ext (Item5InputComponent.kinetic.inj h).1 (Item5InputComponent.kinetic.inj h).2
  unfold Item5InputComponent.all
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_union,
    Finset.sum_image (fun a _ b _ h => hm h),
    Finset.sum_image (fun a _ b _ h => ho h),
    Finset.sum_image (fun a _ b _ h => hk h),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  all_goals
    apply Finset.disjoint_left.mpr
    intro a
    cases a <;> simp

/-- For each allocated word the selected centered components reconstruct
the actual prepared coefficient. In particular an empty child of a
positive-source sine branch uses the normalized regular remainder and
both separate slope terms. -/
theorem Item5CenteredState.prepared_eq_sum_displacedRaw
    {D : KernelChart} {j : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    V.prepared H Γ e n a x =
      ∑ c ∈ selection D j e, ((V.component H Γ e c).displacedRaw D.p) n a x := by
  by_cases h : D.loc = .sine ∧ j ≠ 0 ∧ e = []
  · obtain ⟨hD, hj, rfl⟩ := h
    let c := (H (Fin.last j)).1
    let z := KernelChart.z H
    let s := infraredScale D.shell j
    let ξ := (1 + z)⁻¹ ^ (n / 2)
    have hs : D.loc = .sine ∧ j ≠ 0 ∧ ([] : SourceWord) = [] := ⟨hD, hj, rfl⟩
    have hSel : selection D j [] = Item5InputComponent.all := ite_eq_left hs
    have hReg : (V.component H Γ [] .regular).displacedRaw D.p = (V.ordinary.normalize (1 + z)).value :=
      ite_eq_left hs
    rw [hSel, item5_sum_inputComponents, hReg]
    simp only [prepared, KernelChart.sourceInput, ordinaryInput, ite_eq_right hj]
    change (D.input H ((D.oldLocal H).add V.ordinary)).value n a x =
      ξ * V.ordinary.value n a x + (jetLocalQuartic D.p c.2.2).value n a x +
        (∑ w, ξ * (jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)).value n a x) +
        (∑ wa : Fin 2 × Fin 2, ((1 + z)⁻¹ * (c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2)) *
          (sineSlope D.p wa.1 wa.2).value n a x) +
        ∑ wa : Fin 2 × Fin 2, ((1 + z)⁻¹ * -(z * D.unitJet wa.1 wa.2)) *
          (sineSlope D.p wa.1 wa.2).value n a x
    simp only [KernelChart.input, JetKernel.add, JetKernel.normalize, hj, ite_false]
    rw [D.oldLocal_sine_value hD H n a x, D.kin_sub_sine_value hD j z n a x]
    have hquadratic (w b : Fin 2) :
        ξ * (sineSlope D.p w b).value n a x =
          (1 + z)⁻¹ * (sineSlope D.p w b).value n a x := by
      by_cases hn : n = 2
      · subst n
        simp [ξ]
      · rw [sineSlope_value_eq_zero_of_ne_two _ _ _ hn, mul_zero, mul_zero]
    have hnorm (d : ℂ) (w b : Fin 2) :
        ξ * (d * (sineSlope D.p w b).value n a x) =
          ((1 + z)⁻¹ * d) * (sineSlope D.p w b).value n a x := by
      calc
        _ = d * (ξ * (sineSlope D.p w b).value n a x) := by ring
        _ = _ := by rw [hquadratic]; ring
    change ξ * ((_ + _) + _) + _ = _
    simp only [mul_add, Finset.mul_sum, hnorm]
    ring
  · simp only [selection, component, ite_eq_right h, Finset.sum_singleton,
      Item5InputComponent.Value.displacedRaw]

/-- Expand the actual prepared Wick product at one ordered allocation.
The same color mask acts on the full kernel and on every selected
component, including each slope on an empty allocated subword. -/
theorem Item5CenteredState.preparedProduct_eq_sum_displacedRaw
    {D : KernelChart} {j r q n : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (owner : Fin e.length → Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    jetKernelOneStepInputProduct d
      (sourceRGRawMaskedInput d mask (fun i => V.prepared H Γ (subword e owner i))) z =
    ∑ c ∈ Finset.univ.pi (fun i => selection D j (subword e owner i)),
      jetKernelOneStepInputProduct d (sourceRGRawMaskedInput d mask
        (fun i => ((V.component H Γ (subword e owner i) (c i (Finset.mem_univ i))).displacedRaw D.p))) z := by
  let S (i : Fin (r + 1)) := selection D j (subword e owner i)
  let P (i : Fin (r + 1)) (c : Item5InputComponent) :=
    sourceRGRawMaskedInput d mask
      (fun k => (V.component H Γ (subword e owner k) c).displacedRaw D.p) i
      (fun k => (z ((d.words i).get k)).1) (fun k => (z ((d.words i).get k)).2)
  have h (i : Fin (r + 1)) :
      sourceRGRawMaskedInput d mask (fun k => V.prepared H Γ (subword e owner k)) i
        (fun k => (z ((d.words i).get k)).1) (fun k => (z ((d.words i).get k)).2) =
        ∑ c ∈ S i, P i c := by
    dsimp only [P]
    by_cases hm : mask i (fun k => (z ((d.words i).get k)).1)
    · simp only [sourceRGRawMaskedInput, ite_eq_left hm]
      exact V.prepared_eq_sum_displacedRaw H Γ _ _ _ _
    · simp only [sourceRGRawMaskedInput, ite_eq_right hm, Finset.sum_const_zero]
  simp only [jetKernelOneStepInputProduct, h]
  rw [Finset.prod_sum Finset.univ S P]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.prod_attach Finset.univ (fun i => P i (c i (Finset.mem_univ i)))

end TiltedIsing.Impl.RG.Packet3
