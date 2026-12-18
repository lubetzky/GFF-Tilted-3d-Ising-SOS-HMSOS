-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptyRelativeSlice
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumn

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelected

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialUnary
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnaryCovariance
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioForward
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
import Mathlib.Tactic

/-! # Selected ordinary unary birth columns at their retained-field pin -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel

private theorem selectedUnary_wickFactor_eq_regular
    {D : KernelChart} {q n j : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (h : ChannelIx a) (z : Fin (q + q) → JetLeg × Pt)
    (C : (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent)
    (hc : C 0 (Finset.mem_univ 0) ∈ Item5CenteredState.selection D j [])
    (hdegree : 2 < (a.words 0).length) (hj : j ≠ 0)
    (H K : Hist j) (hζ : 1 + KernelChart.z H ≠ 0)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let v : Item5CenteredAddress a [] := ⟨fun u => u.elim0, h, z, C, .inl 0⟩
    let u : Item5CenteredAddress a [] := ⟨fun u => u.elim0, h, z, fun _ _ => .regular, .inl 0⟩
    v.wickFactor (D := D) H K Γ Γ' mask g g' l x =
      u.wickFactor (D := D) H H Γ Γ mask g g l x := by
  intro v u
  rw [childWickFactor_eq_old v H K Γ Γ' mask g g' l x rfl]
  let pos := jetKernelOneStepOccurrences z l x
  have horient :
      (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
        (subword [] v.1 i) (v.2.2.2.1 i (Finset.mem_univ i))) i pos).1) = fun _ => none := by
    funext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    exact congrArg Prod.fst (item5_centeredChild_unary_of_selection
      a 0 hdegree mask H hj hζ Γ _ hc pos)
  have hregular :
      (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
        (subword [] u.1 i) (u.2.2.2.1 i (Finset.mem_univ i))) i pos).1) = fun _ => none := rfl
  unfold Item5CenteredAddress.wickFactor
  dsimp only
  rw [show _ = (fun _ => none) from horient, show _ = (fun _ => none) from hregular]

/-- The selected child is the only request in the unary product. The
old covariance supplies the complete Wick coefficient, and the input
mass uses the original selected child cutoff. -/
theorem ordinaryBirth_selectedUnary_column_le
    {D : KernelChart} {j : ℕ} (hj : j ≠ 0)
    (P Q : Item5PrimitivePrefix D) (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (p : Fin (d.datum.family.words 0).length)
    (hpin : (jetKernelOneStepOccurrences z l x ((d.datum.family.words 0).get p)).2 = 0)
    (C : (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent)
    (hc : C 0 (Finset.mem_univ 0) ∈ Item5CenteredState.selection D j [])
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell j
    let n := d.datum.external
    let N := d.1 + 2
    let a := d.datum.family
    let pos := jetKernelOneStepOccurrences z l x
    let r : Item5CenteredAddress a [] := ⟨fun u => u.elim0, h, z, C, .inl 0⟩
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    JetKernelTreeShellControl (X.paired j) κ s c₁ (‖ζ‖ * cΓ) →
    ‖ζ⁻¹ ^ (N / 2)‖ₑ *
      (ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
        ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) *
        (r.addressChildren (D := D) H K (X.source j) (Y.source j) d.datum.mask
          (X.paired j).value (Y.paired j).value l x (X.addressRemainder j)
          (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w) ≤
      item5PositiveUnaryColumnWeight d 0 ζ b cΓ *
        ENNReal.ofReal (sineBranchDegreeWeight b s N) *
        emptyBirthRelativeMass X H K (X.source j) (Y.source j) a d.datum.mask 0
          (C 0 (Finset.mem_univ 0)) (Prod.fst ∘ pos)
          (Prod.snd ∘ pos ∘ (a.words 0).get) F κ τ keep := by
  intro X Y H K ζ ξ s n N a pos r w hζ hξ hmax S
  let R (i : Fin 1) := Item5ChildRequest.addressList (X.addressRemainder j)
    (Y.addressRemainder j) (X.addressRemainderChange Y j) none
    (r.childRequests (D := D) H K (X.source j) (Y.source j) d.datum.mask l x i)
  let W := r.wickFactor (D := D) H K (X.source j) (Y.source j) d.datum.mask
    (X.paired j).value (Y.paired j).value l x
  let r₀ : Item5CenteredAddress a [] := ⟨fun u => u.elim0, h, z, fun _ _ => .regular, .inl 0⟩
  let v := r₀.childSlot l x 0
  have hlen := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hlinks : item5WickLinks j h.2.val (Prod.snd ∘ pos) = [] :=
    List.length_eq_zero_iff.mp (List.length_ofFn.trans hlen)
  have hmass :
      (r.addressChildren (D := D) H K (X.source j) (Y.source j) d.datum.mask
        (X.paired j).value (Y.paired j).value l x (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w =
      ‖W‖ₑ * (R 0).cutoffMass F w := by
    have he : r.addressChildren (D := D) H K (X.source j) (Y.source j) d.datum.mask
        (X.paired j).value (Y.paired j).value l x (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) =
        ((Item5AddressFamily.product R).scale W).withWickLinks
          (item5WickLinks j h.2.val (Prod.snd ∘ pos)) := by
      have hsite (i : Fin 1) :
          (if j ≠ 0 ∧ subword [] r.1 i = [] ∧ decide (i = 0) = false
            then some j else none) = none := by
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp
      unfold Item5CenteredAddress.addressChildren
      dsimp only
      simp only [show r.2.2.2.2 = .inl 0 from rfl, hsite]
      rfl
    rw [he, hlinks, show ∀ A : Item5AddressFamily, A.withWickLinks [] = A by
      intro A
      cases A
      rfl, cutoffMass_unaryProduct_scale]
  have hdegree : 2 < (a.words 0).length := by
    have ht := d.datum.total_degree
    simp only [Fin.sum_univ_one] at ht
    change 2 < (d.datum.family.words 0).length
    rw [d.datum.length 0, ht]
    exact (show 2 < 1 + 1 + 2 by decide).trans_le
      (Nat.add_le_add (Nat.add_le_add d.pairs_pos d.pairs_pos) d.datum.nonconstant)
  have hz : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
  have hW : W = r₀.wickFactor (D := D) H H (X.source j) (X.source j) d.datum.mask
      (X.paired j).value (X.paired j).value l x :=
    selectedUnary_wickFactor_eq_regular h z C hc hdegree hj H K hz
      (X.source j) (Y.source j) d.datum.mask _ _ l x
  have hchild := r.cutoffMass_ordinaryBirthChild_le_relativeMass P Q d.datum.mask l x 0
    rfl p F κ τ keep hζ hξ hmax
  have hpos : (fun i => (pos ((a.words 0).get i)).2 - (pos ((a.words 0).get p)).2) =
      Prod.snd ∘ pos ∘ (a.words 0).get := by
    funext i
    rw [show (pos ((a.words 0).get p)).2 = 0 from hpin, sub_zero]
    rfl
  have hchild' :
      ENNReal.ofReal (s ^ jetWordOrder v.legs *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s v.positions))) *
        (R 0).cutoffMass F w ≤
      emptyBirthRelativeMass X H K (X.source j) (Y.source j) a d.datum.mask 0
        (C 0 (Finset.mem_univ 0)) (Prod.fst ∘ pos) (Prod.snd ∘ pos ∘ (a.words 0).get)
        F κ τ keep := by
    have he := congrArg (fun x => emptyBirthRelativeMass X H K (X.source j) (Y.source j)
      a d.datum.mask 0 (C 0 (Finset.mem_univ 0)) (Prod.fst ∘ pos) x F κ τ keep) hpos
    exact hchild.trans_eq he
  have hprice := r₀.weighted_wickFactor_positiveUnary_column_le d H (X.source j)
    S hκ hb hz l x rfl rfl
  have hsites : wickSpatialSites s (Fin.append v.positions (anchor ∘ v.word.get)) =
      wickSpatialSites s v.positions := by
    have he : v.word = [] := by simp [v, Item5CenteredAddress.childSlot, subword]
    have go (e : SourceWord) (he : e = []) :
        wickSpatialSites s (Fin.append v.positions (anchor ∘ e.get)) =
          wickSpatialSites s v.positions := by
      subst e
      exact Item5PrimitivePrefix.initialUnary_sites s v.positions _
    exact go v.word he
  have hv : v.degree = N := d.datum.length 0
  have heng (m : ℕ) : -engineeringDimension m 0 = (m : ℝ) / 2 - 2 := by
    simp [engineeringDimension]
  let I := s ^ jetWordOrder v.legs *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s v.positions))
  let O := ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
    ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))))
  let G := sineBranchDegreeWeight b s N
  let B := item5PositiveUnaryColumnWeight d 0 ζ b cΓ
  have hprice' : O * (‖W‖ₑ * ‖ζ⁻¹ ^ (N / 2)‖ₑ) ≤ B * ENNReal.ofReal (G * I) := by
    rw [hW]
    dsimp only at hprice
    simp only [List.length_nil, heng, Item5PrimitivePrefix.initialUnary_sites] at hprice
    change _ * (_ * ‖ζ⁻¹ ^ (v.degree / 2)‖ₑ) ≤
      B * ENNReal.ofReal (_ * (s ^ jetWordOrder v.legs * Real.exp
        (κ * wickSpatialLength (wickSpatialSites s (Fin.append v.positions (anchor ∘ v.word.get)))))) at hprice
    have hnorm := congrArg (fun n : ℕ => ‖ζ⁻¹ ^ (n / 2)‖ₑ) hv
    rw [hnorm, hsites] at hprice
    have hG : G = b ^ N * s ^ ((N : ℝ) / 2 - 2) / N.factorial := by
      unfold G sineBranchDegreeWeight
      ring
    rw [hG]
    with_reducible exact hprice
  have hG₀ : 0 ≤ G := by unfold G sineBranchDegreeWeight; positivity [S.scale_pos]
  rw [hmass]
  change ‖ζ⁻¹ ^ (N / 2)‖ₑ * (O * (‖W‖ₑ * (R 0).cutoffMass F w)) ≤ _
  calc
    _ = (O * (‖W‖ₑ * ‖ζ⁻¹ ^ (N / 2)‖ₑ)) * (R 0).cutoffMass F w := by ac_rfl
    _ ≤ (B * ENNReal.ofReal (G * I)) * (R 0).cutoffMass F w := mul_le_mul' hprice' le_rfl
    _ = (B * ENNReal.ofReal G) * (ENNReal.ofReal I * (R 0).cutoffMass F w) := by
      rw [ENNReal.ofReal_mul hG₀]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hchild'

end TiltedIsing.Impl.RG.Packet3
