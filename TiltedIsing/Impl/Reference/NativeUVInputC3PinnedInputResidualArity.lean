-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputResidualDegrees
import TiltedIsing.Impl.RG.ReferencePlanarArityAllocation
import TiltedIsing.Impl.RG.ReferencePlanarAritySeries
import all TiltedIsing.Impl.RG.WardFixedPlaneRawShellInputMass

/-! # Coupling-order allocation of the source-free planar residual -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open scoped Classical in
/-- The occupied families of one arity with the residual budgets of the
selected exterior degrees. -/
@[expose] noncomputable def nativeUVC3PlanarResidualArityBudget
    {d : ℕ} (a : ℝ) (top : NativeUVC3TopDilation) (M h r b : ℕ)
    (U : Finset (Finset (Fin (2*d)))) (δ Γ μ f : ℝ) (E : ℝ≥0∞) : ℝ≥0∞ :=
  let A := referenceUV_incomingFamilies (r := r) (q := 0)
  ∑ S ∈ A.attach, if S.val.card = b then
    ∑ u ∈ U, ENNReal.ofReal (f^u.card) * ∑ α,
      nativeUVC3PlanarResidualBlockBudget a top M h S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
        u α δ Γ (ENNReal.ofReal μ) E
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- Sum the source-free allocations in coupling order at fixed arity. -/
theorem nativeUVC3PlanarResidualArityBudget_orderSum_le
    {d : ℕ} (a : ℝ) (top : NativeUVC3TopDilation) (M h b : ℕ) (hb : 0 < b)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn Finset.card (↑U : Set (Finset (Fin (2*d)))))
    (δ Γ μ f A : ℝ) (γ E : ℝ≥0∞) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (hf : 0 ≤ f) (hA : 0 < A)
    (hres : f + 4 * Real.sqrt Γ ≤ A) (hres₁ : f/A + Real.sqrt Γ/A ≤ 4/5) :
    let c := if b = 1 then 25 * (Real.sqrt Γ/A)^2
      else ((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)
    (b.factorial : ℝ≥0∞) *
      (∑' r, γ^r * nativeUVC3PlanarResidualArityBudget a top M h r b U δ Γ μ f E) ≤
      ENNReal.ofReal c * (E * (∑' r, ∑' l, γ^r * unwrappedPlaneInputMass a top M (h+1) δ A r l)^b) := by
  classical
  intro c
  let V (r : ℕ) := {S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) (2*(r+0))) //
    referenceUV_fullIncomingFamily S}
  let Z (r : ℕ) (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) (2*(r+0))))
      (hS : referenceUV_fullIncomingFamily S) :=
    ∑ u ∈ U, ENNReal.ofReal (f^u.card) * ∑ α,
      nativeUVC3PlanarResidualBlockBudget a top M h S
        (referenceUV_incomingBlockEnumeration S hS) u α δ Γ (ENNReal.ofReal μ) E
  let P (r _ l : ℕ) := unwrappedPlaneInputMass a top M (h+1) δ A r l
  let W (r q : ℕ) := if q = 0 then nativeUVC3PlanarResidualArityBudget a top M h r b U δ Γ μ f E else 0
  have ha₀ (r : ℕ) : nativeUVC3PlanarResidualArityBudget a top M h r b U δ Γ μ f E =
      ∑ S : V r, if S.val.card = b then Z r S.val S.property else 0 := by
    let I := referenceUV_incomingFamilies (r := r) (q := 0)
    let e : I ≃ V r := (Equiv.refl _).subtypeEquiv (fun S => by
      change S ∈ I ↔ referenceUV_fullIncomingFamily S
      simp [I, referenceUV_incomingFamilies, referenceUV_fullIncomingFamily])
    unfold nativeUVC3PlanarResidualArityBudget
    dsimp only
    rw [Finset.attach_eq_univ]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hz {I : Type} [Fintype I] : referenceUV_markedAllocationProduct
      (fun _ : I => 0) (fun _ => 0) = 0 := by
    unfold referenceUV_markedAllocationProduct
    simp only [ite_self]
    apply Finset.sum_eq_zero
    intro i _
    exact Finset.prod_eq_zero (Finset.mem_univ i) rfl
  have H := referencePlanar_p115_aritySeries_le_of_allocationBounds b (fun r q => 2*(r+q))
    γ 0 (ENNReal.ofReal c) E (fun _ _ _ => 0) (fun _ _ _ => 0) P W
  dsimp only at H
  suffices Hbound : _ by
    have hh := H Hbound
    simp only [uvJointMass_at_zero_source, P] at hh
    have hw (r : ℕ) : (∑' q, γ^r * (0 : ℝ≥0∞)^q * W r q) =
        γ^r * nativeUVC3PlanarResidualArityBudget a top M h r b U δ Γ μ f E := by
      rw [tsum_eq_single 0]
      · simp [W]
      · intro q hq
        simp [W, hq]
    simp_rw [hw] at hh
    simpa only [mul_zero, zero_mul, tsum_zero, zero_add] using hh
  intro r q
  by_cases hq : q = 0
  swap
  · simp [W, hq]
  subst q
  simp only [W, ite_true, ha₀]
  apply referencePlanar_p115_arityBudget_le_of_blockBounds (r := r) (q := 0)
    b (ENNReal.ofReal c) E (fun _ _ _ => 0) (fun _ _ _ => 0) (fun r q l => P r q l) (Z r)
  intro S hS
  have hne : S.val.Nonempty := Finset.card_pos.mp (hS.symm ▸ hb)
  have hh := nativeUVC3PlanarResidualBlockBudget_weighted_le a top M h S.val
    (referenceUV_incomingBlockEnumeration S.val S.property) hne U hU δ Γ μ f A E hΓ hμ hf hA hres hres₁
  dsimp only at hh
  simp only [hS] at hh
  refine hh.trans_eq ?_
  dsimp only
  rw [hz, zero_add]
  unfold P
  ac_rfl

end TiltedIsing.Impl.Reference
