-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedNormalization

import Mathlib.Tactic

/-! # Canonical colour slices of the actual tested scalar row -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem testedCoverLabelMass_cast
    {m n n' : ℕ} (hn : n = n') (l : Fin n → JetLeg)
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) :
    packet9TestedCoverLabelMass U A κ b s l =
      packet9TestedCoverLabelMass U A κ b s
        ((Equiv.arrowCongr (finCongr hn) (Equiv.refl JetLeg)) l) := by
  subst n'
  rfl

/-- Reindex the actual sourced child labels by their canonical vacuum
colour degree. This uses all labels in the mask and keeps the same
ordered source tests. -/
theorem packet9_vacuumTestedCoverMask_sum_eq
    {r m : ℕ} (d : SourceRGVacuumColorDatum r) (i : Fin r)
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) :
    (∑ l, if d.mask i l then packet9TestedCoverLabelMass U A κ b s l else 0) =
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then packet9TestedCoverLabelMass U A κ b s l else 0 := by
  let E := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
  refine Fintype.sum_equiv E _ _ fun l => ?_
  have hm : d.mask i l ↔ jetKernelOneStepWordColorMask (d.color i) (E l) := by
    unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h t
      simpa [E] using h (Fin.cast (d.length i).symm t)
    · intro h t
      simpa [E] using h (Fin.cast (d.length i) t)
  exact if_congr hm (testedCoverLabelMass_cast (d.length i) l U A κ b s) rfl

/-- The actual inherited scalar history after both placement sums.
Its coefficient is ready for the Wick history and degree count on the
canonical child masks. -/
theorem packet9_vacuumInherited_testedSum_le_of_color
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hH : Y.history (j + 1) = X.history (j + 1)) (hΓ' : Y.source (j + 1) = X.source (j + 1))
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M) :
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let U i := if i = k then packet9RemainderCutoffKernel D F τ (keep i) (X.addressRemainderChange Y J)
      else packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i)
        (if i < k then Y.addressRemainder J else X.addressRemainder J)
    let ordinary i := Item5BranchPlacementLabel.emptyChildLabelMass X Y j F κ τ b (M * s) (keep i) k i (c i)
    let mass := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    let ζ := 1 + KernelChart.z H
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    ζ ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (keep i) k i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ (keep i) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
      Item5VacuumRootedLabel.parentMass X Y J d u v (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
          ∏ i, (Real.sqrt (cΓ / ‖ζ‖) / b) ^ (d.degree i + 2)) *
        ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0 := by
  intro J H s I P U ordinary mass ζ p hζ hc hregular htaylor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have htree : h.1.val.toList.length = r :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hqr : r ≤ vacuumPairs d := by
    have hdeg : (∑ i, (d.degree i + 2)) = vacuumPairs d + vacuumPairs d := d.sum_degree_eq
    have hmin : (∑ _i : Fin (r + 1), 2) ≤ ∑ i, (d.degree i + 2) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmin
    change (r + 1) * 2 ≤ _ at hmin
    rw [hdeg] at hmin
    omega
  let α i := (d.family.words i).length
  let g i := if i ∈ Set.range owner then b ^ α i / (α i).factorial * s ^ ((α i : ℝ) / 2)
    else sineBranchDegreeWeight b s (α i)
  let w i := ‖ζ⁻¹ ^ (α i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹
  let B i := if i ∈ Set.range owner then
    ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
    else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then ordinary i (d.degree i) l else 0
  let B' i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  have hB i : B i = B' i := by
    by_cases hi : i ∈ Set.range owner
    · have he : Even (d.degree i) := by
        obtain ⟨t, ht⟩ := d.even i
        exact ⟨t - 1, by omega⟩
      simpa only [B, B', mass, packet9AllocatedCoverLabelMass, ite_eq_left hi, ite_eq_left he] using
        packet9_vacuumTestedCoverMask_sum_eq d i (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
    · simp only [B, B', mass, packet9AllocatedCoverLabelMass, ite_eq_right hi]
  let Q := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
    ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - r))
  let L :=
    ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
      (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
      ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)
  have hbound := packet9_vacuumInherited_testedSum_le_of_labelSlices X Y j d owner h c k
    F keep A hb hκ hRate hWide hθ hθ' h₁.le hΓ.le hM hH hΓ' hg hζ hc hregular htaylor
  simp only [htree] at hbound
  change _ ≤ Q * ((∏ i, w i * B i) * L) at hbound
  refine hbound.trans_eq ?_
  rw [Finset.prod_mul_distrib, show Q * (((∏ i, w i) * ∏ i, B i) * L) =
    (Q * L * ∏ i, w i) * ∏ i, B i by ac_rfl]
  have hfactor := packet9_vacuumTested_colorFactor d owner (θ := θ) ζ hb hs h₁ hΓ hζ hqr
  change Q * L * (∏ i, w i) = _ at hfactor
  simp only [d.length] at hfactor
  rw [hfactor]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => hB i)

end TiltedIsing.Impl.RG.Weak51
end
