-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchSlice

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchLabelPlacement
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCanonicalMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorColorMass
import Mathlib.Tactic

/-! # Complete ordinary color weights at shell zero -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem ordinaryInitialLabelSlice_nonneg {D : KernelChart} (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (n : ℕ) (l : Fin n → JetLeg) :
    0 ≤ X.ordinaryInitialLabelSlice F κ τ keep n l := by
  rcases n with _ | _ | n
  · exact le_rfl
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- The position sum at a first-shell complete label is bounded by the
unchanged regular endpoint activity. The tag remains at its supplied location. -/
theorem item5_ordinaryInitialBranch_tagged_labelPlacement_le_of_mass
    {D : KernelChart} (X : Item5PrimitivePrefix D) {r q n : ℕ}
    (hz₀ : (X.history 0).2 = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (root : Fin (r + 1))
    (sibling : Fin (r + 1) → Fin (r + 1)) (hsibling : ∀ i, i ≠ sibling i)
    (hdegree : ∀ i, 2 ≤ (a.words i).length)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (pin : Fin n)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let H : Hist 0 := fun i => X.history i.val
    let g := (X.paired 0).value
    let ζ := 1 + KernelChart.z H
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i :=
      fun v : Item5OrdinaryRow => (X.addressRemainder 0 v.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ (keep p i))
    let B (p i : Fin (r + 1)) :=
      let l := α ∘ (a.words i).get
      if mask i l then X.ordinaryInitialLabelSlice F κ τ (keep p i) _ l else 0
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr : Item5CenteredUnmarkedAddress a [] :=
          ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
        if Prod.fst ∘ z = α then
          ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H (X.source 0) mask g l v
              (X.addressRemainder 0)).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
        else 0) ≤
      ∑ p, ENNReal.ofReal
        (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
          ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i) := by
  intro s t H g ζ keep A B hζ hA
  let V (p i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
    (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
      X.ordinaryPinnedBranchInput X 0 F κ τ (keep p i) a mask (fun _ => .regular)
        (sibling i) i α y.val else 0).toReal
  have hchild (p i : Fin (r + 1)) :
      Summable (V p i) ∧ (∑' y, V p i y) = ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i := by
    have hh := X.ordinaryPinnedBranchInput_initial_activity_of_mass hz₀ F κ τ b hb
      (keep p i) a mask (sibling i) i (hsibling i) (hdegree i) (pivot i) α (hA p i)
    have hunit : ζ = 1 := by change 1 + (X.history 0).2 = _; rw [hz₀, add_zero]
    simpa only [hunit, inv_one, one_pow, norm_one, one_mul] using hh
  let ep := item5WickAnchorEquiv a pin root pivot hp
  rw [← ep.symm.tsum_eq]
  have hspatial := item5_ordinaryInitialBranch_tagged_fixedLabel_le_of_summable
    X hz₀ a h mask root sibling hsibling pivot F tags hκ hτ S α (fun p i => (hchild p i).1)
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let K := t ^ e / s ^ (f + e)
  have hs : 0 < s := S.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell 0
  have htpos : 0 < t := by rw [ht]; positivity
  have ht_le : t ≤ s := by rw [ht]; linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcancel : K * s ^ f ≤ 1 := item5_ordinaryBranch_jetRatio_le hs htpos.le ht_le e f
  dsimp only at hspatial
  have heq (z : Fin (q + q + n) → JetLeg × Pt) (hz : Prod.fst ∘ z = α) :
      ENNReal.ofReal K * ENNReal.ofReal
        (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) /
          t ^ jetWordOrder (Prod.fst ∘ z ∘ Fin.natAdd (q + q))) = 1 := by
    rw [show (∑ i, jetWordOrder (α ∘ (a.words i).get)) = f + e from
      item5_ordinaryBranch_jetOrder a α]
    rw [show jetWordOrder (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) = e from
      congrArg (fun u : Fin (q + q + n) → JetLeg => jetWordOrder (u ∘ Fin.natAdd (q + q))) hz]
    rw [← ENNReal.ofReal_mul hK]
    unfold K
    rw [div_mul_div_comm, mul_comm (t ^ e), div_self
      (mul_ne_zero (pow_pos hs _).ne' (pow_pos htpos _).ne'), ENNReal.ofReal_one]
  refine le_trans ?_ (le_trans (mul_le_mul_right hspatial (ENNReal.ofReal K)) ?_)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro u
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm u).val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredUnmarkedAddress a [] :=
      ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
    let O := ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
      (addr.addressChildren (D := D) H (X.source 0) mask g l v
        (X.addressRemainder 0)).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
    change (if Prod.fst ∘ z = α then O else 0) ≤ ENNReal.ofReal K *
      (if Prod.fst ∘ z = α then ENNReal.ofReal
        (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) / t ^ jetWordOrder l) * O else 0)
    by_cases hz : Prod.fst ∘ z = α
    · have hk : ENNReal.ofReal K * ENNReal.ofReal
          (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) / t ^ jetWordOrder l) = 1 :=
        heq z hz
      rw [ite_eq_left hz, ite_eq_left hz, ← mul_assoc, hk, one_mul]
    · simp only [hz, ite_false, mul_zero, le_refl]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    let P := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
    let C i := ∑' y, V p i y
    change ENNReal.ofReal K * ENNReal.ofReal (P * s ^ f * ∏ i, C i) ≤
      ENNReal.ofReal (P * ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i)
    rw [← ENNReal.ofReal_mul hK, ← show ∏ i, C i = _ from Finset.prod_congr rfl (fun i _ => (hchild p i).2)]
    have hP : 0 ≤ P := by unfold P; positivity [S.gram_pos, S.line_pos]
    have hC (i : Fin (r + 1)) : 0 ≤ C i := tsum_nonneg fun _ => ENNReal.toReal_nonneg
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K * s ^ f) * (P * ∏ i, C i) := by ac_rfl
      _ ≤ 1 * (P * ∏ i, C i) := by
        exact mul_le_mul_of_nonneg_right hcancel (mul_nonneg hP (Finset.prod_nonneg fun i _ => hC i))
      _ = _ := one_mul _

/-- Sum the complete pinned placement over all labels. The canonical
product of complete child-label slices has one factor per original
child and keeps the selected tag index outside the product. -/
theorem item5_ordinaryInitialBranch_tagged_labels_le_of_mass
    {D : KernelChart} (X : Item5PrimitivePrefix D) {r q n : ℕ}
    (hz₀ : (X.history 0).2 = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (root : Fin (r + 1))
    (sibling : Fin (r + 1) → Fin (r + 1)) (hsibling : ∀ i, i ≠ sibling i)
    (hdegree : ∀ i, 2 ≤ (a.words i).length)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (pin : Fin n)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let H : Hist 0 := fun i => X.history i.val
    let g := (X.paired 0).value
    let ζ := 1 + KernelChart.z H
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i (v : Item5OrdinaryRow) := (X.addressRemainder 0 v.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ (keep p i))
    let B (p i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg) :=
      if mask i l then X.ordinaryInitialLabelSlice F κ τ (keep p i) _ l else 0
    let V := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) * ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr : Item5CenteredUnmarkedAddress a [] :=
          ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
        ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
          (addr.addressChildren (D := D) H (X.source 0) mask g l v (X.addressRemainder 0)).cutoffMass
              F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ∑ p, ENNReal.ofReal (V * ∏ i, ∑ l, B p i l) := by
  intro s t H g ζ keep A B V hζ hA
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let L := Fin (q + q + n) → JetLeg
  let row (u : Z) :=
    let z := u.val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredUnmarkedAddress a [] :=
          ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
    ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
      (addr.addressChildren (D := D) H (X.source 0) mask g l v (X.addressRemainder 0)).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
  let C (α : L) (p : Fin (r + 1)) := ∏ i, B p i (fun j => α ((a.words i).get j))
  have hB p i l : 0 ≤ B p i l := by
    unfold B
    split_ifs
    · exact ordinaryInitialLabelSlice_nonneg X F κ τ _ _ l
    · exact le_rfl
  have hV : 0 ≤ V := by unfold V; positivity [S.gram_pos, S.line_pos, S.scale_pos]
  have hα (α : L) :
      (∑' z : Z, if Prod.fst ∘ z.val = α then row z else 0) ≤
        ∑ p, ENNReal.ofReal (V * C α p) := by
    have hh := item5_ordinaryInitialBranch_tagged_labelPlacement_le_of_mass X
      hz₀ a h mask root sibling hsibling hdegree pivot pin hp F tags hκ hτ hb S α hζ hA
    refine hh.trans_eq ?_
    apply Finset.sum_congr rfl
    intro p _
    let G := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
    let N i := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
    change ENNReal.ofReal (G * ∏ i, N i * B p i (fun v => α ((a.words i).get v))) =
      ENNReal.ofReal ((G * ∏ i, N i) * C α p)
    simp only [C, Finset.prod_mul_distrib, mul_assoc]
  calc
    (∑' z : Z, row z) = ∑' z : Z, ∑ α : L, if Prod.fst ∘ z.val = α then row z else 0 := by
      apply tsum_congr
      intro z
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    _ = ∑ α : L, ∑' z : Z, if Prod.fst ∘ z.val = α then row z else 0 :=
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ α : L, ∑ p, ENNReal.ofReal (V * C α p) := Finset.sum_le_sum fun α _ => hα α
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
        mul_nonneg hV (Finset.prod_nonneg fun i _ => hB p i _)), ← Finset.mul_sum]
      apply congrArg (fun t => ENNReal.ofReal (V * t))
      exact wickCompleteLabels_sum_product a (B p)

/-- The initial branch at one canonical datum uses the
old-unit branching weight. History multiplicity and all field
normalizers are included once. The row uses the retained pin, the
original descendant cutoffs and the full signed Wick factor. -/
theorem item5_ordinaryInitialBranch_tagged_color_le_of_mass
    {D : KernelChart} (X : Item5PrimitivePrefix D) {r : ℕ}
    (hz₀ : (X.history 0).2 = 0)
    (d : JetKernelOneStepColorDatum (r + 2))
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hΓ : 0 < cΓ) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let H : Hist 0 := fun i => X.history i.val
    let g := (X.paired 0).value
    let ζ := 1 + KernelChart.z H
    let q := d.pairs
    let n := d.external
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i (v : Item5OrdinaryRow) := (X.addressRemainder 0 v.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ (keep p i))
    JetKernelTreeShellControl (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) →
    let B (p i : Fin (r + 2)) := X.ordinaryInitialLabelSlice F κ τ (keep p i)
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑ h : ChannelIx d.family,
        ∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
          let z := u.val
          let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
          let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
          let addr : Item5CenteredUnmarkedAddress d.family [] :=
            ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
          ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
            ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H (X.source 0) d.mask g l v (X.addressRemainder 0)).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ∑ p, ENNReal.ofReal (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          sineBranchDegreeWeight b s (d.degree i + 2) * B p i (d.degree i + 2) l else 0) := by
  intro s t H g ζ q n pin keep A S B hζ hA
  let W := b ^ n * t ^ ((n : ℝ) / 2 - 2) / (n.factorial : ℝ)
  let V := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
    ((‖ζ‖ * cΓ * s) ^ (q - (r + 1)) * (‖ζ‖ * c₁ / s) ^ (r + 1)) *
    ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖
  let G (p i : Fin (r + 2)) :=
    ∑ l : Fin (d.degree i + 2) → JetLeg, if jetKernelOneStepWordColorMask (d.color i) l then
      B p i (d.degree i + 2) l else 0
  let T := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i))
  let I := ChannelIx d.family
  have hs := S.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell 0
  have hW : 0 ≤ W := by unfold W; rw [ht]; positivity
  have hc₁ : 0 < c₁ := pos_of_mul_pos_right S.line_pos (norm_nonneg ζ)
  have hV : 0 ≤ V := by unfold V; positivity
  have hdeg (i : Fin (r + 2)) : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  have hG (p i : Fin (r + 2)) : 0 ≤ G p i := by
    unfold G
    apply Finset.sum_nonneg
    intro l _
    split_ifs
    · exact ordinaryInitialLabelSlice_nonneg X F κ τ _ _ l
    · exact le_rfl
  by_cases he : Nonempty I
  swap
  · let empty : IsEmpty I := not_nonempty_iff.mp he
    exact le_trans (by simp [I]) bot_le
  obtain ⟨hist⟩ := he
  have hpair : r + 2 - 1 ≤ d.pairs :=
    (renormalizedVertexBBF_residual_degree hist.1.property hist.2.val).2.1
  have hcards : Nat.card I ≤ T := by
    have heq : (fun v : Fin (r + 2) => Nat.card {z : Fin q ⊕ Fin q //
          Sum.elim d.family.blackVertex d.family.whiteVertex z = v}) =
        (fun i => d.degree i + 2 - d.retained i) := funext d.capacity
    unfold I ChannelIx T
    rw [← heq]
    exact jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
  obtain ⟨root, pivot, hp⟩ := d.retained_pivot_exists pin
  have hfactor : W * V * (T : ℝ) =
      sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
        ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
    rw [show V = ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
      ((‖ζ‖ * cΓ * s) ^ (q - (r + 1)) * (‖ζ‖ * c₁ / s) ^ (r + 1)) *
        ∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ from by simp only [V, d.length]]
    have hweight := item5_ordinaryBranch_paired_engineering d hpair b s c₁ cΓ ζ hb hs hΓ hζ
    dsimp only at hweight
    rw [← hweight]
    dsimp only [W]
    rw [ht, norm_mul]
    simp only [n, q, T, show r + 2 - 1 = r + 1 by omega]
    ring
  let C (p : Fin (r + 2)) := W * V * ∏ i, G p i
  have hC p : 0 ≤ C p := mul_nonneg (mul_nonneg hW hV) (Finset.prod_nonneg fun i _ => hG p i)
  refine le_trans ?_ (show (∑ _ : I, ∑ p, ENNReal.ofReal (C p)) ≤ _ from ?_)
  · apply Finset.sum_le_sum
    intro h _
    have hbound := item5_ordinaryInitialBranch_tagged_labels_le_of_mass X hz₀ d.family h
      d.mask root sibling hsibling hdeg pivot pin hp F tags hκ hτ hb S hζ hA
    have hweight : ENNReal.ofReal W =
        ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ := by
      dsimp only [W]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul]
      · rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      · rw [ht]; positivity
    simp_rw [← hweight, mul_assoc]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hbound _).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← ENNReal.ofReal_mul hW]
    congr 1
    change W * (V * ∏ i, ∑ l, if d.mask i l then B p i _ l else 0) = C p
    simp_rw [item5_sineBranch_childColorSum]
    exact (mul_assoc ..).symm
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC p), Finset.sum_const]
    simp only [Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (T : ℝ) * C p := mul_le_mul_of_nonneg_right (by exact_mod_cast hcards) (hC p)
      _ = (W * V * (T : ℝ)) * ∏ i, G p i := by unfold C; ring
      _ = _ := by
        rw [hfactor, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        unfold G
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> simp

end TiltedIsing.Impl.RG.Packet3
