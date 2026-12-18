-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAllocatedTests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedNormalizedColorSum

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFullOrder

import all TiltedIsing.Impl.RG.RouteBAllocatedTests
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthCofactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRows
import Mathlib.Tactic

/-! # Tested field labels in the Route B tail

The label slices sum the ordered source occurrences and absolute field
positions while keeping the complete colour mask (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
-/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The tested mass at one complete field label, retaining the weights
of the fully tested positive-field norm. -/
@[expose] noncomputable def packet9TestedFieldLabelMass {m n : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ)
    (l : Fin n → JetLeg) : ENNReal :=
  ∑' e : Fin m → CoefficientRgEdge, ∑' x : Fin n → Pt,
    ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
      ∏ j, ‖A j (e j)‖)

/-- In the canonical colour count, degree index `n` denotes `n + 2`
fields. Take the even sectors used in the tested positive-field norm. -/
theorem packet9_tsum_testedFieldLabelMass {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) :
    (∑' n : ℕ, ∑ l : Fin (n + 2) → JetLeg,
      if Even n then packet9TestedFieldLabelMass U A κ b s l else 0) =
      packet9TestedPositiveFieldMass U A κ b s := by
  let f (n : ℕ) := ∑ l : Fin (n + 2) → JetLeg,
    if Even n then packet9TestedFieldLabelMass U A κ b s l else 0
  have hf (q : ℕ) : (∑ l : Fin (2 * q + 2) → JetLeg,
      packet9TestedFieldLabelMass U A κ b s l) = f (2 * q) := by
    have he : Even (2 * q) := ⟨q, two_mul q⟩
    simp [f, he]
  unfold packet9TestedPositiveFieldMass
  change (∑' n, f n) = _
  rw [show (∑' n, f n) = ∑' q : ℕ, f (2 * q) from ?_]
  · apply tsum_congr
    intro q
    rw [← hf]
    simp only [Nat.mul_succ, packet9TestedFieldLabelMass]
    rw [← tsum_fintype (L := .unconditional _)]
    exact ENNReal.tsum_comm
  · apply tsum_eq_tsum_of_ne_zero_bij (fun q : Function.support (fun q : ℕ => f (2 * q)) => 2 * q.val)
    · intro a b h
      apply Subtype.ext
      change 2 * a.val = 2 * b.val at h
      omega
    · intro n hn
      have hEven : Even n := by
        by_contra! he
        exact hn (by simp [f, he])
      obtain ⟨q, hq⟩ := hEven
      have hnq : 2 * q = n := by omega
      exact ⟨⟨q, by simpa only [Function.mem_support, hnq] using hn⟩, hnq⟩
    · intro q
      rfl

/-- For the actual pivot and relative request of a Wick child, a
complete colour mask can be imposed before summing the restored
positions. The profile tests and the mask are both transported by the
same reindexing. -/
theorem packet9_allocatedChild_testedLabelMass
    {r N m o n : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o)
    (hn : (a.words i).length = n)
    (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (κ b s : ℝ) (mask : (Fin n → JetLeg) → Prop) :
    let slots := (finCongr ho.symm).trans (item5AllocationSlotsEquiv owner i)
    let deg := finCongr hn.symm
    (∑' (x : Pt) (z : Item5ChildAllocation (L := JetLeg) a pivot owner i),
      let E := fun j => item5TranslateSource x (z.2 (slots j))
      let l := fun j => (z.1.val (deg j)).1
      let p := fun j => (z.1.val (deg j)).2 + x
      if mask l then
        ENNReal.ofReal (‖U (List.ofFn E) n l p‖ * (b ^ n / n.factorial) *
          s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p (anchor ∘ E))) *
          ∏ j, ‖A (slots j).val (E j)‖)
      else 0) =
      ∑ l, if mask l then packet9TestedFieldLabelMass U (fun j => A (slots j).val) κ b s l else 0 := by
  intro slots deg
  let f (l : Fin n → JetLeg) (e : Fin o → CoefficientRgEdge) (p : Fin n → Pt) :=
    if mask l then ENNReal.ofReal (‖U (List.ofFn e) n l p‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p (anchor ∘ e))) *
      ∏ j, ‖A (slots j).val (e j)‖) else 0
  let E := absoluteChildEquiv a pivot owner i ho hn
  calc
    _ = ∑' (e : Fin o → CoefficientRgEdge) (l : Fin n → JetLeg) (p : Fin n → Pt), f l e p := by
      simp only [← ENNReal.tsum_prod]
      exact E.tsum_eq (fun v => f v.2.1 v.1 v.2.2)
    _ = ∑' (l : Fin n → JetLeg) (e : Fin o → CoefficientRgEdge) (p : Fin n → Pt), f l e p :=
      ENNReal.tsum_comm
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : mask l <;> simp [f, h, packet9TestedFieldLabelMass]

/-- In a fixed allocation, source-free children retain their anchored
label masses. A sourced child uses the tested absolute mass on its own
ordered source slots. -/
@[expose] noncomputable def packet9AllocatedColorLabelMass {r m : ℕ}
    (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s : ℝ) (i : Fin r) (n : ℕ) (l : Fin (n + 2) → JetLeg) : ENNReal :=
  if i ∈ Set.range owner then
    if Even n then packet9TestedFieldLabelMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s l else 0
  else ordinary i n l

/-- Summing the colour inputs returns the tested mass at precisely
the profiles carried by the child. On an ordinary child it returns the
anchored mass. -/
theorem packet9_tsum_allocatedColorLabelMass {r m : ℕ}
    (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s : ℝ) (i : Fin r) :
    (∑' n, ∑ l, packet9AllocatedColorLabelMass owner U A ordinary κ b s i n l) =
      if i ∈ Set.range owner then
        packet9TestedPositiveFieldMass (U i)
          (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s
      else ∑' n, ∑ l, ordinary i n l := by
  by_cases h : i ∈ Set.range owner
  · simpa only [packet9AllocatedColorLabelMass, ite_eq_left h] using
      packet9_tsum_testedFieldLabelMass (U i)
        (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s
  · simp only [packet9AllocatedColorLabelMass, ite_eq_right h]

/-- At a fixed allocation the full positive-field colour sum is
controlled by the product of the child masses. The masks on the
tested absolute sectors are the same masks as in the canonical Wick
count, so the degree reserve is spent once. -/
theorem packet9_branchColor_count_of_testedMass {r m : ℕ} (hr : 2 ≤ r)
    (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    {κ b s a θ lam : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hreserve : a + 4 * θ ≤ 1)
    (B : Fin r → ENNReal) (hB : ∀ i, B i < ⊤)
    (hOrd : ∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i)
    (hTest : ∀ i ∈ Set.range owner, packet9TestedPositiveFieldMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s ≤ B i) :
    let M := packet9AllocatedColorLabelMass owner U A ordinary κ b s
    (∑' d : JetKernelOneStepColorDatum r, ENNReal.ofReal (sineBranchWeight d a θ lam) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0) ≤
      ENNReal.ofReal (4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, B i := by
  intro M
  have hM (i : Fin r) : (∑' n, ∑ l, M i n l) ≤ B i := by
    rw [packet9_tsum_allocatedColorLabelMass]
    split_ifs with hi
    · exact hTest i hi
    · exact hOrd i hi
  refine (item5_sineBranch_count_le_of_normalizedLabelMass hr ha hθ hlam hreserve M
    (fun i => (hM i).trans_lt (hB i))).trans ?_
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hM i) _

/-- The scalar colour sum below the restart also counts the choices of
a marked tree line or residual determinant entry. The degree reserve
absorbs those choices before taking the product of tested child masses. -/
theorem packet9_vacuumMarkedColor_count_of_testedMass :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r m : ℕ} (owner : Fin m → Fin (r + 1)) (U : Fin (r + 1) → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    {κ b s θ lam : ℝ}, 0 ≤ θ → 0 ≤ lam → 4 * θ ≤ 1 / 4 → 0 < b → 0 < s →
    ∀ (B : Fin (r + 1) → ENNReal), (∀ i, B i < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveFieldMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s ≤ B i) →
    let M := packet9AllocatedColorLabelMass owner U A ordinary κ b s
    (∑' d : SourceRGVacuumColorDatum (r + 1),
      ENNReal.ofReal ((↑(r + (vacuumPairs d - r) ^ 2) : ℝ) *
        ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
          ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0) ≤
      ENNReal.ofReal (C * (lam ^ r * (1 / 2 : ℝ) ^ r)) * ∏ i, B i := by
  obtain ⟨C, hC, hcount⟩ := Item5VacuumRootedLabel.vacuumCovariance_count_le_of_normalizedSlices
  refine ⟨C, hC, ?_⟩
  intro r m owner U A ordinary κ b s θ lam hθ hlam hreserve hb hs B hB hOrd hTest M
  have hM (i : Fin (r + 1)) : (∑' n, ∑ l, M i n l) ≤ B i := by
    rw [packet9_tsum_allocatedColorLabelMass]
    split_ifs with hi
    · exact hTest i hi
    · exact hOrd i hi
  refine (hcount hθ hlam hreserve hb hs M (fun i => (hM i).trans_lt (hB i))).trans ?_
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hM i) _

/-- At a merger with at least two sourced children, each tested slot list
is a nonempty strict subword. Bounds at those lower orders give one
factor of the scale decay per sourced child in the product of label
masses. The ordinary children contribute their anchored activities. -/
theorem packet9_merger_testedLabelMass_prod_le
    {r m : ℕ} (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s : ℝ) (K : ℕ → ℝ) (D : ENNReal)
    (hLower : ∀ (i : Fin r) (o : ℕ) (slots : Fin o ↪ Fin m), 0 < o → o < m →
      packet9TestedPositiveFieldMass (U i) (A ∘ slots) κ b s ≤ ENNReal.ofReal (K o) * D) :
    let n i := (item5AllocationSlots owner i).length
    let sourced := Finset.univ.filter fun i => 0 < n i
    2 ≤ sourced.card →
    (∏ i, ∑' f, ∑ l, packet9AllocatedColorLabelMass owner U A ordinary κ b s i f l) ≤
      (∏ i, if i ∈ sourced then ENNReal.ofReal (K (n i)) else ∑' f, ∑ l, ordinary i f l) *
        D ^ sourced.card := by
  intro n sourced hsplit
  let P i := if i ∈ sourced then ENNReal.ofReal (K (n i)) else ∑' f, ∑ l, ordinary i f l
  let d i := if i ∈ sourced then D else 1
  have hmem (i : Fin r) : i ∈ Set.range owner ↔ i ∈ sourced := by
    change i ∈ Set.range owner ↔ i ∈ Finset.univ.filter (fun j => 0 < n j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact (Nat.zero_le _).trans_lt ((item5AllocationSlotsEquiv owner i).symm ⟨j, hj⟩).isLt
    · intro hi
      let j := item5AllocationSlotsEquiv owner i ⟨0, hi⟩
      exact ⟨j.val, j.property⟩
  have hstrict (i : Fin r) (hi : i ∈ sourced) : 0 < n i ∧ n i < m := by
    have hpos : 0 < n i := (Finset.mem_filter.mp hi).2
    have hsum : (∑ i, n i) = m := Item5BranchPlacementLabel.allocationLength_sum m r owner
    have hle : n i ≤ m := (Finset.single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
    refine ⟨hpos, lt_of_le_of_ne hle fun hf => ?_⟩
    have hs : sourced ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hji
      exact (Nat.ne_of_gt (Finset.mem_filter.mp hj).2)
        (Item5BranchPlacementLabel.allocationLength_eq_zero_of_full owner hf hji)
    have hcard := Finset.card_le_card hs
    rw [Finset.card_singleton] at hcard
    omega
  have hpart (i : Fin r) :
      (∑' f, ∑ l, packet9AllocatedColorLabelMass owner U A ordinary κ b s i f l) ≤ P i * d i := by
    rw [packet9_tsum_allocatedColorLabelMass]
    simp only [hmem]
    by_cases hi : i ∈ sourced
    · simp only [P, d, ite_eq_left hi]
      let slots := (item5AllocationSlotsEquiv owner i).toEmbedding.trans
        (Function.Embedding.subtype fun j => owner j = i)
      exact hLower i (n i) slots (hstrict i hi).1 (hstrict i hi).2
    · simp [P, d, hi]
  calc
    _ ≤ ∏ i, P i * d i := Finset.prod_le_prod fun i _ => hpart i
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      congr 1
      simp [d, Finset.prod_const]

/-- A pinned ordinary covariance entry uses the centered Gram vectors
at the original labels and sites. The same leg prices appear in the
integrated bounds for free parent lines. -/
theorem packet9_centeredLine_pointwise {G : KernelChart} (j : ℕ)
    {g : JetKernelOneStepPairingData G.p} {κ c₁ cΓ M : ℝ}
    (hg : G.item5ShellControl j g κ c₁ cΓ M) (hΓ : 0 ≤ cΓ)
    (α β : Option (Fin 2)) (l r : JetLeg × Pt)
    (haxes : G.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale G.shell j
    ‖sineWickCovariance g.value α β l r‖ ≤ (cΓ * s) *
      item5CenteredLegCost (M * s) s α l.1 * item5CenteredLegCost (M * s) s β r.1 := by
  intro s
  have haxes' : G.loc = .sine ∧ 0 < j ∨
      (∀ _ : Fin 1, α = none) ∧ (∀ _ : Fin 1, β = none) :=
    haxes.imp_right fun h => ⟨fun _ => h.1, fun _ => h.2⟩
  obtain ⟨V, N, I, L, R, hLR, hL, hR⟩ :=
    centeredPairing_has_gram j hg (fun _ : Fin 1 => α) (fun _ => β) (fun _ => l) (fun _ => r) haxes'
  letI group := N
  letI space := I
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  rw [hLR 0 0]
  calc
    _ ≤ ‖L 0‖ * ‖R 0‖ := norm_inner_le_norm _ _
    _ ≤ (Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s α l.1) *
        (Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s β r.1) :=
      mul_le_mul (hL 0) (hR 0) (norm_nonneg _) ((norm_nonneg _).trans (hL 0))
    _ = _ := by
      rw [show (Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s α l.1) *
          (Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s β r.1) =
          (Real.sqrt (cΓ * s)) ^ 2 *
            item5CenteredLegCost (M * s) s α l.1 * item5CenteredLegCost (M * s) s β r.1 by ring,
        Real.sq_sqrt (mul_nonneg hΓ hs.le)]

/-- At a tested pin the marked line retains its pointwise scale power.
Undoing the old field units costs the same covariance and ratio
activities as the integrated marked parent line. -/
theorem packet9_pairedLine_difference_pointwise {G : KernelChart}
    (X Y : Item5PrescribedExpansion G) (j : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : G.item5ShellControl j (X.oldPair j) κ c₁ cΓ M) (hΓ : 0 ≤ cΓ)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (α β : Option (Fin 2)) (l r : JetLeg × Pt)
    (haxes : G.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale G.shell j
    ‖sineWickCovariance (Y.toPrimitive.paired j).value α β l r -
      sineWickCovariance (X.toPrimitive.paired j).value α β l r‖ ≤
      (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) *
        ((cΓ * s) * item5CenteredLegCost (M * s) s α l.1 * item5CenteredLegCost (M * s) s β r.1) := by
  intro s
  have hpoint := (hXY α β haxes).2 l r
  have hold := packet9_centeredLine_pointwise j hX hΓ α β l r haxes
  dsimp only at hpoint hold
  rw [X.centeredPaired_sub Y j]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ‖1 + (Y.history j).2‖ * ((d * cΓ * s) * item5CenteredLegCost (M * s) s α l.1 *
          item5CenteredLegCost (M * s) s β r.1) +
        ‖(Y.history j).2 - (X.history j).2‖ * ((cΓ * s) * item5CenteredLegCost (M * s) s α l.1 *
          item5CenteredLegCost (M * s) s β r.1) :=
      add_le_add (mul_le_mul_of_nonneg_left hpoint (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hold (norm_nonneg _))
    _ = _ := by ring

/-- A full-order allocation tests the incoming child with the original
profiles in their original order. All siblings then use the ordinary
anchored label masses. -/
theorem packet9_fullAllocation_testedLabelMass_prod_eq
    {r m : ℕ} (hm : 0 < m) (owner : Fin m → Fin r) (i : Fin r)
    (hfull : (item5AllocationSlots owner i).length = m)
    (U : Fin r → SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) (κ b s : ℝ) :
    (∏ j, ∑' n, ∑ l, packet9AllocatedColorLabelMass owner U A ordinary κ b s j n l) =
      packet9TestedPositiveFieldMass (U i) A κ b s *
        ∏ j ∈ Finset.univ.erase i, ∑' n, ∑ l, ordinary j n l := by
  have ho (p : Fin m) : owner p = i := by
    by_contra hpi
    have hz := Item5BranchPlacementLabel.allocationLength_eq_zero_of_full owner hfull hpi
    exact ((finCongr hz) ((item5AllocationSlotsEquiv owner (owner p)).symm ⟨p, rfl⟩)).elim0
  have hmap : (item5AllocationSlots owner i).map Subtype.val = List.finRange m := by
    unfold item5AllocationSlots
    rw [List.map_filterMap]
    simp [ho]
  have hslot (j : Fin (item5AllocationSlots owner i).length) :
      (item5AllocationSlotsEquiv owner i j).val = Fin.cast hfull j := by
    have hget := congrArg (fun l : List (Fin m) => l[j.val]?) hmap
    have hjm : j.val < m := j.isLt.trans_le hfull.le
    have he : (item5AllocationSlotsEquiv owner i j).val = (⟨j.val, hjm⟩ : Fin m) := by
      simpa [item5AllocationSlotsEquiv, List.Nodup.getEquivOfForallMemList,
        List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem (by simpa using hjm :
          j.val < (List.finRange m).length)] using hget
    exact he.trans (Fin.ext rfl)
  have htest : packet9TestedPositiveFieldMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s =
      packet9TestedPositiveFieldMass (U i) A κ b s := by
    simp_rw [hslot]
    have hcast {n : ℕ} (h : n = m) :
        packet9TestedPositiveFieldMass (U i) (fun j => A (Fin.cast h j)) κ b s =
          packet9TestedPositiveFieldMass (U i) A κ b s := by subst n; rfl
    exact hcast hfull
  have hrange : i ∈ Set.range owner := ⟨⟨0, hm⟩, ho _⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), packet9_tsum_allocatedColorLabelMass,
    ite_eq_left hrange, htest, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [packet9_tsum_allocatedColorLabelMass, ite_eq_right]
  rintro ⟨p, hp⟩
  exact hj' (hp.symm.trans (ho p))

/-- In the full-order part of the inherited branch series, the same
fully tested input appears linearly. Summing the original allocation
factorials and arities costs one ordinary activity and a constant
independent of source order. -/
theorem packet9_fullOrderBranchSeries_le_of_testedMass {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1)
    (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (ordinary : ∀ r, (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    {κ b s lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (hOrd : ∀ r i, (∑' n, ∑ l, ordinary r i n l) ≤ ENNReal.ofReal δ) :
    let B := fun r owner (_k : Fin (r + 2)) (_tag : Bool) i =>
      ∑' n, ∑ l, packet9AllocatedColorLabelMass owner (fun _ => U) A (ordinary r) κ b s i n l
    Item5BranchPlacementLabel.inheritedFullOrderSeries word hw lam false B ≤
      packet9TestedPositiveFieldMass U A κ b s * ENNReal.ofReal (2 * lam * δ) := by
  intro B
  let T := packet9TestedPositiveFieldMass U A κ b s
  let C := fun (r : ℕ) (_owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2)) (_tag : Bool) i =>
    if i = k then T else ENNReal.ofReal δ
  have hcount := (Item5BranchPlacementLabel.inheritedFullOrderSeries_le_of_childActivities
    word hw lam δ 1 1 1 T hlam hδ zero_le_one zero_le_one hsmall C (by
      intro r owner k i _
      dsimp only [C]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, ENNReal.ofReal_le_one.mpr hδ₁])).1
  refine le_trans ?_ (by simpa using hcount)
  unfold Item5BranchPlacementLabel.inheritedFullOrderSeries
    Item5BranchPlacementLabel.inheritedBranchSeries
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun owner =>
    ENNReal.tsum_le_tsum fun k => ?_
  apply mul_le_mul_right
  by_cases hk : (item5AllocationSlots owner k).length = m + 1
  · simp only [Bool.false_eq_true, ite_false, hk, ite_true, B]
    rw [packet9_fullAllocation_testedLabelMass_prod_eq (Nat.succ_pos _) owner k hk,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), show C r owner k false k = T from ite_eq_left rfl, mul_comm _ T]
    apply mul_le_mul_right
    exact Finset.prod_le_prod fun i hi => by
      rw [show C r owner k false i = ENNReal.ofReal δ from
        ite_eq_right (Finset.mem_erase.mp hi).1]
      exact hOrd r i
  · simp [hk]

end TiltedIsing.Impl.RG.Weak51
end
