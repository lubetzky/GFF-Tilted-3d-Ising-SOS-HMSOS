-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialProduction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCutoffMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteExpansionMass

/-! # Reduce the initial vacuum cutoff bound to complete endpoint labels -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5CenteredState

private theorem item5_localChild_zero (D : KernelChart) (H : Hist 0)
    (hz : KernelChart.z H = 0) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) (e : SourceWord) :
    (localState D).childPart H Γ e .regular a mask i z (.inr ()) = 0 := by
  cases e with
  | nil => exact item5_localChild_ordinary_zero D H hz Γ a mask i z
  | cons e es =>
    simp only [childPart, component, ne_eq, not_true_eq_false, and_false, false_and, ite_false,
      item5CenteredChild, localState, prepared, KernelChart.sourceInput, sourceRGRawAdd,
      sourceRGRawNormalize, mul_zero, add_zero, ite_self]

private theorem Item5CenteredUnmarkedAddress.mass_expandChildren_zero {D : KernelChart}
    {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hz : KernelChart.z H = 0)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (A : Item5RemainderSlot → Item5FiniteExpansion)
    (hA : ∀ s, (A s).mass = ‖(A s).value‖)
    (hc : ∀ i, addr.2.2.2 i (Finset.mem_univ i) = .regular) :
    (addr.expandChildren (D := D) H Γ mask g l x A).mass =
      ‖(addr.expandChildren (D := D) H Γ mask g l x A).value‖ := by
  unfold expandChildren
  rw [Item5FiniteExpansion.mass_scale, Item5FiniteExpansion.value_scale, norm_mul,
    Item5FiniteExpansion.mass_product, Item5FiniteExpansion.value_product, norm_prod]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  let p := addr.childSlot l x i
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let k : ℂ := if mask i (fun k => (z ((a.words i).get k)).1)
    then (1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2) else 0
  have hreq : addr.childRequests (D := D) H Γ mask l x i =
      [.localTerm 0, .oldRemainder p k] := by
    unfold childRequests
    simp only [hc, item5_localChild_zero D H hz, true_and, p, k, z]
  rw [hreq]
  have hzero : (Item5FiniteExpansion.single 0).mass = 0 := by
    simp [Item5FiniteExpansion.mass, Item5FiniteExpansion.single]
  simp [Item5ChildRequest.expandList, Item5FiniteExpansion.mass_bind, Fin.sum_univ_two,
    Item5ChildRequest.expand, Item5FiniteExpansion.mass_scale, hA, hzero]

/-- At the initial shell every selected vacuum label has a single possibly
nonzero product of terminal input coefficients. Its absolute occurrence
mass is exactly the modulus of its complete signed label coefficient. -/
theorem Item5PrimitivePrefix.vacuumLabelRows_zero_cutoffMass_eq
    {D : KernelChart} (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1)) (hz : (B.history 0).2 = 0)
    (e : PosWord) (d : Item5VacuumColor) (a : d.Label e) (F : Item5Cutoff)
    (hc : ∀ i, a.2.2.2 i (Finset.mem_univ i) = .regular) :
    (B.vacuumLabelRows 0 e d a).cutoffMass F (fun _ _ _ => 1) =
      ‖a.coefficient d.2.mask (B.paired 0).value
        (fun f _ => (B.centeredPrefix F.1 0).component
          (fun i : Fin 1 => B.history i.val) (B.source 0) f)
        (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)‖ₑ := by
  let A (s : Item5RemainderSlot) := (B.addressRemainder 0 s).restrict F
  have hA (s : Item5RemainderSlot) : (A s).mass = ‖(A s).value‖ := by
    have h : A s = Item5FiniteExpansion.single (s.read ⟨B.ordinary, B.initial⟩) := by
      unfold A Item5PrimitivePrefix.addressRemainder
      split <;> rfl
    rw [h, Item5FiniteExpansion.value_single]
    simp [Item5FiniteExpansion.mass, Item5FiniteExpansion.single]
  let M := B.vacuumLabelRows 0 e d a
  have hM : (M.restrict F).mass = ‖(M.restrict F).value‖ := by
    unfold M Item5PrimitivePrefix.vacuumLabelRows
    rw [Item5CenteredUnmarkedAddress.restrict_addressChildren]
    let H : Hist 0 := fun i => B.history i.val
    have hζ : KernelChart.z H = 0 := hz
    exact a.mass_expandChildren_zero H (B.source 0) hζ _ _ _ _ A hA hc
  change M.cutoffMass F (fun _ _ _ => 1) = _
  have hcut : M.cutoffMass F (fun _ _ _ => 1) = ENNReal.ofReal (M.restrict F).mass := by
    unfold Item5AddressFamily.cutoffMass Item5AddressFamily.restrict Item5FiniteExpansion.mass
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [mul_one, ofReal_norm]
  rw [hcut, hM, ofReal_norm]
  exact congrArg enorm (B.vacuumLabelRows_value hValid 0 e d a F)

/-- The sum of the initial complete label moduli bounds every one-sided
vacuum occurrence cutoff, with only the regular components selected. -/
theorem Item5PrimitivePrefix.addressVacuumRows_zero_cutoffMass_le
    {D : KernelChart} (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1)) (hz : (B.history 0).2 = 0)
    (e : PosWord) (F : Item5Cutoff) :
    let row (d : Item5VacuumColor) (a : d.Label e) :=
      if ∀ i, a.2.2.2 i (Finset.mem_univ i) = .regular then
        ‖a.coefficient d.2.mask (B.paired 0).value
          (fun f _ => (⟨B.ordinary, B.initial⟩ : Item5CenteredState D).component
            (fun i : Fin 1 => B.history i.val) (B.source 0) f)
          (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)‖ₑ
      else 0
    (B.addressVacuumRows 0 e).cutoffMass F (fun _ _ _ => 1) ≤ ∑' d, ∑' a, row d a := by
  intro row
  simp only [Item5PrimitivePrefix.addressVacuumRows, Item5AddressFamily.cutoffMass_bind]
  calc
    _ ≤ ∑ d ∈ (F.1.lattice 0).vacuum, ∑ a ∈ Item5VacuumColor.labelWindow D 0 e d F, row d a := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro a ha
      have hsel : a.2.2.2 ∈ Finset.univ.pi (fun i =>
          Item5CenteredState.selection D 0 (subword (e.1 :: e.2) a.1 i)) := by
        simp only [Item5VacuumColor.labelWindow, hd, ite_true, Item5CenteredUnmarkedAddress.window,
          Finset.mem_sigma, Finset.mem_univ, true_and] at ha
        exact (Finset.mem_product.mp ha).2
      have hc (i) : a.2.2.2 i (Finset.mem_univ i) = .regular := by
        have h := Finset.mem_pi.mp hsel i (Finset.mem_univ i)
        simpa [Item5CenteredState.selection] using h
      exact (B.vacuumLabelRows_zero_cutoffMass_eq hValid hz e d a F hc).trans_le
        (ite_eq_left hc).symm.le
    _ ≤ ∑ d ∈ (F.1.lattice 0).vacuum, ∑' a, row d a :=
      Finset.sum_le_sum fun d _ => ENNReal.sum_le_tsum (Item5VacuumColor.labelWindow D 0 e d F)
    _ ≤ _ := ENNReal.sum_le_tsum _

end TiltedIsing.Impl.RG.Packet3
