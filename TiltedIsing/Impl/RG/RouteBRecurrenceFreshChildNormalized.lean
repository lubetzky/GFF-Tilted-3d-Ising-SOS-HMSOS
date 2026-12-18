-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldEngineering
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildPivots

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import Mathlib.Tactic

/-! # Colour units for the fresh child at a fixed Wick history -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Convert the spatial estimate to the engineering units of the colour
sum. The degree allowance stays on each child label array. -/
theorem packet9_fieldBirth_colorFactor_with_degreeAllowance {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2)) (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (hw : rest.length = m) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (C : Fin (r + 2) → ENNReal)
    {b s c₁ cΓ θ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let n i := (d.family.words i).length
    let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
      else sineBranchDegreeWeight b s (n i)
    let cap i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹ *
      (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * C i)
    let t := s / 2
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let S (v : {v : Fin (r + 2) // v ≠ owner 0}) := v.val ∈ Set.range owner
    let p := (Finset.univ.filter S).card
    let a := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
    let l := c₁ / s
    let L := ENNReal.ofReal (∏ _v : {v // S v}, a) * ENNReal.ofReal (∏ _v : {v // ¬ S v}, l)
    ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
      ((E * ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) * ((∏ i, cap i) * L)) =
      ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
          (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      ∏ i, ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * C i := by
  intro word alloc n g cap t N E S p a l L
  have ht : 0 < t := by unfold t; positivity
  have htree : h.1.val.toList.length = r + 1 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  let R i := ‖ζ⁻¹ ^ (n i / 2)‖ * (g i)⁻¹
  let W := b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))
  let E₀ := (d.external.factorial : ℝ)⁻¹ * W * ‖N‖
  let gram := (cΓ * s) ^ (d.pairs - (r + 1))
  let O := t ^ (2 - ((m + 1 : ℕ) : ℝ))
  let L₀ := ∏ v, if S v then a else l
  have hgpos (i) : 0 < g i := by unfold g sineBranchDegreeWeight; split <;> positivity
  have hcap (i) : cap i = ENNReal.ofReal (R i) *
      (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * C i) := by
    unfold cap R
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_inv_of_pos (hgpos i), ofReal_norm]
  have hE : E = ENNReal.ofReal E₀ := by
    unfold E E₀
    have hf : 0 < (d.external.factorial : ℝ) := by positivity
    have hW : 0 ≤ W := by unfold W; positivity
    change _ * ENNReal.ofReal W * ‖N‖ₑ = _
    rw [← ofReal_norm N, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hf,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hf.le), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hf.le) hW)]
  have hL : L = ENNReal.ofReal L₀ := by
    unfold L L₀
    have ha : 0 ≤ a := by unfold a; positivity
    rw [show (∏ _v : {v // S v}, a) = ∏ v : {v // S v}, if S v.val then a else l by
      exact Finset.prod_congr rfl fun v _ => (ite_eq_left v.property).symm,
      show (∏ _v : {v // ¬ S v}, l) = ∏ v : {v // ¬ S v}, if S v.val then a else l by
        exact Finset.prod_congr rfl fun v _ => (ite_eq_right v.property).symm,
      ← ENNReal.ofReal_mul (by exact Finset.prod_nonneg fun v _ => by rw [ite_eq_left v.property]; exact ha),
      ← Fintype.prod_subtype_mul_prod_subtype S]
  rw [htree, hE, hL]
  simp_rw [hcap]
  rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hgpos i).le))]
  have hcoeff := packet9_fieldTested_colorFactor_eq (r := r + 1) d first rest hw owner
    (θ := θ) ζ hb hs h₁ hΓ hζ
  dsimp only at hcoeff
  change O * E₀ * (gram * L₀) * (∏ i, R i) = _ at hcoeff
  have ho : 0 ≤ O := Real.rpow_nonneg ht.le _
  have he : 0 ≤ E₀ := by unfold E₀ W; positivity
  have hg₀ : 0 ≤ gram := by unfold gram; positivity
  have hl : 0 ≤ L₀ := Finset.prod_nonneg fun _ _ => by unfold a l; split <;> positivity
  rw [← hcoeff, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ho he) (mul_nonneg hg₀ hl)),
    ENNReal.ofReal_mul (mul_nonneg ho he), ENNReal.ofReal_mul ho, ENNReal.ofReal_mul hg₀]
  let prices := ENNReal.ofReal (∏ i, R i)
  let labels := ∏ i, ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * C i
  change ENNReal.ofReal O * ((ENNReal.ofReal E₀ * ENNReal.ofReal gram) *
    ((prices * labels) * ENNReal.ofReal L₀)) =
      ENNReal.ofReal O * ENNReal.ofReal E₀ * (ENNReal.ofReal gram * ENNReal.ofReal L₀) *
        prices * labels
  ac_rfl

/-- The actual child-marked cutoff columns have the colour and degree
prices used by the fresh branching sum. -/
theorem packet9_fieldBirth_testedColumns_le_colorFactor
    {D : KernelChart} {r m : ℕ} (P₀ Q₀ : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)

    (hg : D.item5ShellControl (j + 1) ((P₀.replaceBefore Q₀ (j + 1)).paired (j + 1)) κWide c₁ cΓ M) :
    let J := j + 1
    let X := P₀.replaceBefore Q₀ J
    let Y := P₀.replaceBefore Q₀ (J + 1)
    let Z i := if i < k then Y else X
    let K (V : Item5PrimitivePrefix D) : Hist J := fun a => V.history a.val
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let t := s / 2
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let p := (Finset.univ.filter (fun v : {v : Fin (r + 2) // v ≠ owner 0} =>
      v.val ∈ Set.range owner)).card
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z (K Y)
    let U i := if i = k then packet9SourcedBirthCutoffInput X Y J F τ (fun _ => True)
      else packet9SourcedCutoffInput (D := D) (K (Z i)) ((Z i).source J) F τ (fun _ => True)
        ((Z i).addressRemainder J)
    let A₀ i := fun a : Fin (item5AllocationSlots owner i).length =>
      A (item5AllocationSlotsEquiv owner i a).val
    let C i := ∑ l, if d.mask i l then
      if i = k then
        packet9TestedCoverLabelMass ((Item5CenteredState.localState D).prepared H
          (fun e v w => Y.source J e v w - X.source J e v w)) (A₀ i) κ b s l +
        ENNReal.ofReal (18 * ‖ξ - ζ‖) *
          packet9TestedCoverLabelMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
            (X.addressRemainder J)) (A₀ i) κ b s l
      else packet9TestedCoverLabelMass (U i) (A₀ i) κ b s l
      else 0
    let labels i :=
      if i ∈ Set.range owner then C i
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        if i = k then emptyBirthSelectedLabelMass X H (K Y) F κ τ b (M * s) (fun _ => True)
          (c i) (d.degree i) l
        else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M * s) (fun _ => True) k i (c i)
          (d.degree i) l
        else 0
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (k ∉ Set.range owner → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      let a₀ := (rootedEquiv (u := 0) pivot).symm v
      ∑' w : (childFamily X Y J d a₀).Ix,
        item5RelativeOccurrenceRow (X.sourceWickAddresses Y J false)
          (D.item5PositiveAddressTransport.wick X Y J false m) F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u
          (originalColumn X Y J d a₀ w) * ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
          (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      ∏ i, ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * labels i := by
  intro J X Y Z K H s I P t word alloc p ζ ξ U A₀ C labels hlo hmax hξlo hξmax hc hselectedMass hregular
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := half_pos hs
  have hts : t ≤ s := half_le_self hs.le
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo)
  have hcolumns := packet9_fieldBirth_testedColumns_le_of_labelSlices P₀ Q₀ j d pivot π owner h c k F A
    hb hκ hτ ht hts hRate hWide hθ hθ' h₁.le hΓ.le hM hg hlo hmax hξlo hξmax hc hselectedMass hregular
  have hnorm := packet9_fieldBirth_colorFactor_with_degreeAllowance d first rest hw owner h labels
    (θ := θ) ζ hb hs h₁ hΓ hζ
  dsimp only at hcolumns hnorm
  simp only [mul_assoc] at hcolumns hnorm
  simpa only [mul_assoc] using (mul_le_mul' le_rfl hcolumns).trans_eq hnorm

end TiltedIsing.Impl.RG.Weak51
end
