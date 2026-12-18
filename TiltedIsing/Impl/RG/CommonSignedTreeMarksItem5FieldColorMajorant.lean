-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldColorExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedInputLimit

/-! # Dominate moving field colors by their original selected occurrences -/

public section

open Classical
open Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private noncomputable def fieldColorRows (B : Item5PrimitivePrefix D)
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    (d : Item5FieldColor n) : Item5AddressFamily :=
  let H : Hist j := fun i => B.history i.val
  let L (π : Equiv.Perm (Fin n)) (i : Fin d.datum.external) := l (π (Fin.cast d.external_eq i))
  let X (π : Equiv.Perm (Fin n)) (i : Fin d.datum.external) := x (π (Fin.cast d.external_eq i))
  .bind (fun _ => Finset.univ) fun π =>
    .scale ((n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))
      (.bind (fun F =>
        let W := F.1.lattice j
        if d ∈ (W.self n).disjSum (W.branch n) then
          Item5CenteredUnmarkedAddress.window (e := e.1 :: e.2)
            (W.internalAt (X π) d.datum.pairs) (Item5CenteredState.selection D j)
        else ∅) fun t =>
        t.addressChildren (D := D) H (B.source j) d.datum.mask (B.paired j).value
          (L π) (X π) (B.addressRemainder j))

private theorem fieldColorRows_nested (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord)
    {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) (d : Item5FieldColor n) :
    (B.fieldColorRows j e l x d).Nested := by
  unfold fieldColorRows
  refine Item5AddressFamily.nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl) fun π => ?_
  apply Item5AddressFamily.Nested.scale
  refine Item5AddressFamily.nested_bind _ _ (fun F G h => ?_) fun a => ?_
  · have hcolors := Finset.disjSum_mono ((h.1 j).1 n) ((h.1 j).2.1 n)
    dsimp only
    by_cases hd : d ∈ ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n)
    · rw [ite_eq_left hd, ite_eq_left (hcolors hd)]
      unfold Item5CenteredUnmarkedAddress.window
      exact Finset.sigma_mono Finset.Subset.rfl fun _ =>
        Finset.sigma_mono Finset.Subset.rfl fun _ =>
          Finset.product_subset_product_left (LatticeWindow.internalAt_subset_of_included (h.1 j) _ _)
    · rw [ite_eq_right hd]
      exact Finset.empty_subset _
  · exact a.nested_addressChildren (D := D) _ _ _ _ _ _ (B.nested_addressRemainder j)

private theorem fieldColorRows_value (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (F : Item5Cutoff) (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    (d : Item5FieldColor n) (hd : d ∈ ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n)) :
    ((B.fieldColorRows j e l x d).restrict F).value =
      d.finiteCoefficient (j := j) (B.centeredPrefix F.1 j) (fun i => B.history i.val)
        (B.source j) (F.1.lattice j) (B.paired j) (e.1 :: e.2) l x := by
  let V := B.centeredPrefix F.1 j
  let earlier (s : Item5RemainderSlot) := (B.addressRemainder j s).restrict F
  have he (s : Item5RemainderSlot) : (earlier s).value = s.read V :=
    (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid j s F)).trans
      (B.value_expandRemainder F.1 hValid j s)
  simp only [fieldColorRows, hd, ite_true, Item5AddressFamily.restrict_bind,
    Item5AddressFamily.restrict_scale,
    Item5FiniteExpansion.value_bind, Item5FiniteExpansion.value_scale,
    Item5FieldColor.finiteCoefficient, jetKernelOneStepAlternating, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Finset.mul_sum, ← mul_assoc]
  let prefactor := (n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
  apply congrArg (prefactor * ·)
  let L (i : Fin d.datum.external) := l (π (Fin.cast d.external_eq i))
  let X (i : Fin d.datum.external) := x (π (Fin.cast d.external_eq i))
  let H : Hist j := fun i => B.history i.val
  let S := Item5CenteredState.selection D j
  let W := (F.1.lattice j).internalAt X d.datum.pairs
  let C (a : Item5CenteredUnmarkedAddress d.datum.family (e.1 :: e.2)) : ℂ :=
    a.coefficient d.datum.mask (B.paired j).value (fun v _ => V.component H (B.source j) v) L X
  calc
    _ = ∑ a ∈ Item5CenteredUnmarkedAddress.window W S, C a := by
      apply Finset.sum_congr rfl
      intro a _
      have hr := a.restrict_addressChildren (D := D) H (B.source j) d.datum.mask
        (B.paired j).value L X (B.addressRemainder j) F
      exact (congrArg Item5FiniteExpansion.value hr).trans
        (a.value_expandChildren V H (B.source j) d.datum.mask (B.paired j).value L X earlier he)
    _ = _ := Item5CenteredUnmarkedAddress.sum_window d.datum.mask W S (B.paired j).value
      (fun v _ => V.component H (B.source j) v) L X

/-- A finite absolute bound on the original unmarked field addresses
supplies a summable majorant for the moving signed field colors. The
color window and exterior permutations are the ones of the finite
production approximation. -/
theorem exists_fieldColorMajorant_of_cutoffMass (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K) :
    ∃ M : Item5FieldColor n → ℝ, Summable M ∧ (∀ d, 0 ≤ M d) ∧ ∀ F : Item5Cutoff,
      ∀ (d : Item5FieldColor n), d ∈ ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n) →
        ‖d.finiteCoefficient (j := j) (B.centeredPrefix F.1 j) (fun i => B.history i.val)
          (B.source j) (F.1.lattice j) (B.paired j) (e.1 :: e.2) l x‖ ≤ M d := by
  let A := B.fieldColorRows j e l x
  let w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal := fun _ _ _ => 1
  have hpartition (F : Item5Cutoff) :
      (∑' d, (A d).cutoffMass F w) =
        (B.addressFieldRows j ⟨e.1 :: e.2, n, l, x⟩ (B.addressRemainder j)).cutoffMass F w := by
    let W := F.1.lattice j
    let S := (W.self n).disjSum (W.branch n)
    calc
      _ = ∑ d ∈ S, (A d).cutoffMass F w := by
        apply tsum_eq_sum
        intro d hd
        simp only [A, fieldColorRows, Item5AddressFamily.cutoffMass_bind,
          Item5AddressFamily.cutoffMass_scale, S, W] at hd ⊢
        simp only [hd, ite_false, Finset.sum_empty, mul_zero, Finset.sum_const_zero]
      _ = _ := by
        unfold A fieldColorRows addressFieldRows
        simp only [Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale,
          Item5RemainderSlot.exteriorProbe]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro π _
        rw [Item5UnmarkedFieldAddress.window, Finset.sum_sigma]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [S, W] at hd
        rw [ite_eq_left hd]
        rfl
  have hC (F : Item5Cutoff) : (∑' d, (1 : ENNReal) * ∑ i ∈ (A d).select F,
      ‖(A d).coefficient i‖ₑ) ≤ K := by
    simpa only [one_mul, Item5AddressFamily.cutoffMass, w, mul_one] using
      (hpartition F).le.trans (hmass F)
  obtain ⟨hcap, hF, _⟩ := Item5AddressFamily.supportedMass_le_of_bounded_cutoffs A
    (B.fieldColorRows_nested j e l x) (fun _ => 1) K hC
  let M (d : Item5FieldColor n) := ∑' i : (A d).Supported, ‖(A d).coefficient i.val‖ₑ
  have hsum : (∑' d, M d) < ⊤ := by
    simpa only [M, one_mul] using hcap.trans_lt hK
  refine ⟨fun d => (M d).toReal, ENNReal.summable_toReal hsum.ne,
    fun _ => ENNReal.toReal_nonneg, fun F d hd => ?_⟩
  rw [← B.fieldColorRows_value hValid F j e l x d hd]
  have ht := ENNReal.toReal_mono ((ENNReal.le_tsum d).trans_lt hsum).ne (hF F d)
  simpa only [toReal_enorm] using ht

/-- Assemble the untrimmed production field limit and the signed
production color series for a positive word. The common summable
majorant comes from the original finite occurrence mass. -/
theorem tendsto_field_and_hasSum_of_cutoffMass_and_colorLimits (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt)
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y))) :
    let H : Hist j := fun i => B.history i.val
    let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
    let U := B.sourcePrepared j
    let g := B.paired j
    let f := e.1 :: e.2
    let J := orderedField g U f n l x
    (∀ d : Item5FieldColor n, Tendsto
      (fun F => d.finiteCoefficient (V F) H (B.source j) (F.1.lattice j) g f l x)
      Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g U f l x))) →
    Tendsto (fun F => (V F).field H (B.source j) (F.1.lattice j) g f n l x)
      Item5Cutoff.exhaustion (𝓝 J) ∧
      HasSum (fun d : Item5FieldColor n => d.productionCoefficient g U f l x) (J - U f n l x) := by
  intro H V U g f J hcolor
  obtain ⟨M, hM, hM₀, hdom⟩ := B.exists_fieldColorMajorant_of_cutoffMass
    hValid j e l x hK hmass
  exact Item5FieldColor.tendsto_field_and_hasSum_of_colorLimits V H (B.source j)
    g U f l x (B.tendsto_preparedInput_of_remainderLimits j hordinary hsource f n l x)
    hcolor M hM hM₀ (Eventually.of_forall hdom)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
