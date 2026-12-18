-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularCenterMajorant

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularCenterMajorant
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import Mathlib.Tactic

/-! # A center majorant for a selected complete Wick component -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem sum_centerComponent_le {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (owner : Fin e.length → Fin (r + 1)) (h : ChannelIx a)
    (S : SourceWord → Finset Item5InputComponent)
    (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
    (hc : c ∈ Finset.univ.pi (fun i => S (subword e owner i)))
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (mass : Item5CenteredUnmarkedAddress a e → ENNReal) :
    (∑ z ∈ Z, mass ⟨owner, h, z, c⟩) ≤
      ∑ a ∈ Item5CenteredUnmarkedAddress.window Z S, mass a := by
  let label (z : Fin (q + q) → JetLeg × Pt) : Item5CenteredUnmarkedAddress a e :=
    ⟨owner, h, z, c⟩
  apply Finset.sum_le_sum_of_injOn label
  · intro z _ z' _ he
    exact congrArg (fun a => a.2.2.1) he
  · intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    simp only [label, Item5CenteredUnmarkedAddress.window, Finset.mem_sigma, Finset.mem_univ,
      true_and]
    exact Finset.mem_product.mpr ⟨hz, hc⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => zero_le

/-- At a fixed color, allocation, exterior permutation and component
selection, the actual supported occurrence mass supplies a summable
majorant over contracted centers. In a slope component the signed sine
fibre is already evaluated in the row inside the norm. -/
theorem exists_componentCenterMajorant_of_cutoffMass (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (d : Item5FieldColor n)
    (l : Fin n → JetLeg) (x : Fin n → Pt) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K) :
    let c := d.datum
    let H : Hist j := fun i => B.history i.val
    let f := e.1 :: e.2
    let lπ (π : Equiv.Perm (Fin n)) (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
    let xπ (π : Equiv.Perm (Fin n)) (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
    ∀ (owner : Fin f.length → Fin (d.siblings + 1)) (π : Equiv.Perm (Fin n))
      (h : ChannelIx c.family)
      (components : (i : Fin (d.siblings + 1)) → i ∈ Finset.univ → Item5InputComponent),
      components ∈ Finset.univ.pi (fun i =>
        Item5CenteredState.selection D j (subword f owner i)) →
      ∃ M : (Fin (c.pairs + c.pairs) → JetLeg × Pt) → ℝ, Summable M ∧
        (∀ z, 0 ≤ M z) ∧ ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
          ∀ z ∈ (F.1.lattice j).internalAt (xπ π) c.pairs,
            ‖item5CenteredRow c.family h c.mask (B.paired j).value
              (fun i => (B.centeredPrefix F.1 j).component H (B.source j)
                (subword f owner i) (components i (Finset.mem_univ i)))
              (jetKernelOneStepOccurrences z (lπ π) (xπ π))‖ ≤ M z := by
  intro c H f lπ xπ owner π h components hcomponents
  let Z (F : Item5Cutoff) := (F.1.lattice j).internalAt (xπ π) c.pairs
  let S (F : Item5Cutoff) := ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n)
  let lab (z : Fin (c.pairs + c.pairs) → JetLeg × Pt) :
      Item5CenteredUnmarkedAddress c.family f := ⟨owner, h, z, components⟩
  let E (z) (_ : Unit) :=
    (lab z).addressChildren (D := D) H (B.source j) c.mask (B.paired j).value
      (lπ π) (xπ π) (B.addressRemainder j)
  let C (z) (F : Item5Cutoff) : Finset Unit :=
    if d ∈ S F ∧ z ∈ Z F then Finset.univ else ∅
  let p : ℂ := (n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
  let w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal := fun _ _ _ => 1
  let A z := (Item5AddressFamily.bind (C z) (E z)).scale p
  have hA z : (A z).Nested := by
    apply Item5AddressFamily.Nested.scale
    refine Item5AddressFamily.nested_bind _ _ (fun F G hFG => ?_) fun _ => ?_
    · by_cases hz : d ∈ S F ∧ z ∈ Z F
      · have hS := Finset.disjSum_mono ((hFG.1 j).1 n) ((hFG.1 j).2.1 n)
        have hZ := LatticeWindow.internalAt_subset_of_included (hFG.1 j) (xπ π) c.pairs
        rw [show C z F = Finset.univ from ite_eq_left hz,
          show C z G = Finset.univ from ite_eq_left ⟨hS hz.1, hZ hz.2⟩]
      · rw [show C z F = ∅ from ite_eq_right hz]
        exact Finset.empty_subset _
    · exact (lab z).nested_addressChildren (D := D) _ _ _ _ _ _ (B.nested_addressRemainder j)
  have hMass (F : Item5Cutoff) : (∑' z, (A z).cutoffMass F w) ≤ K := by
    have he : (∑' z, (A z).cutoffMass F w) =
        if d ∈ S F then ‖p‖ₑ * ∑ z ∈ Z F, (E z ()).cutoffMass F w else 0 := by
      have heq := cutoffMass_gatedScale_tsum_eq (Z F) E F w p (d ∈ S F) C (fun z => by
        by_cases hz : d ∈ S F ∧ z ∈ Z F
        · simp only [C, ite_eq_left hz]
        · simp only [C, ite_eq_right hz])
      simpa only [Fintype.sum_unique] using heq
    rw [he]
    by_cases hd : d ∈ S F
    · rw [ite_eq_left hd]
      let mass (a : Item5CenteredUnmarkedAddress c.family f) :=
        (a.addressChildren (D := D) H (B.source j) c.mask (B.paired j).value
          (lπ π) (xπ π) (B.addressRemainder j)).cutoffMass F w
      have hW := sum_centerComponent_le owner h (Item5CenteredState.selection D j)
        components hcomponents (Z F) mass
      exact (mul_le_mul_right hW ‖p‖ₑ).trans
        ((B.colorWindow_mass_le j f (List.cons_ne_nil e.1 e.2) d l x π F hd w).trans (hmass F))
    · rw [ite_eq_right hd]
      exact zero_le
  have hmass' (F : Item5Cutoff) :
      (∑' z, (1 : ENNReal) * ∑ a ∈ (A z).select F, ‖(A z).coefficient a‖ₑ) ≤ K := by
    simpa only [Item5AddressFamily.cutoffMass, w, mul_one, one_mul] using hMass F
  obtain ⟨hcap, hbound, _⟩ :=
    Item5AddressFamily.supportedMass_le_of_bounded_cutoffs A hA (fun _ => 1) K hmass'
  let M z := ∑' a : (A z).Supported, ‖(A z).coefficient a.val‖ₑ
  have hsum : (∑' z, M z) < ⊤ := by simpa only [M, one_mul] using hcap.trans_lt hK
  let N : ℂ := p * ((f.length.factorial : ℂ)⁻¹ * ((d.siblings + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization c.family *
      (∏ i, ((subword f owner i).length.factorial : ℂ)))
  have hN : N ≠ 0 := by
    have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hs : (Equiv.Perm.sign π : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
    have hnormal : jetKernelOneStepDatumNormalization c.family ≠ 0 := by
      unfold jetKernelOneStepDatumNormalization
      exact div_ne_zero (hf _) (Finset.prod_ne_zero_iff.mpr fun _ _ => hf _)
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hf _)) hs)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hf _)) (inv_ne_zero (hf _))) hnormal)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => hf _))
  have hcolor : ∀ᶠ F in Item5Cutoff.exhaustion, d ∈ S F := by
    cases d with
    | inl a =>
      filter_upwards [tendsto_atTop.mp (Item5Cutoff.tendsto_self j n) {a}] with F hF
      exact Finset.mem_disjSum.mpr (Or.inl ⟨a, hF (Finset.mem_singleton_self a), rfl⟩)
    | inr a =>
      filter_upwards [tendsto_atTop.mp (Item5Cutoff.tendsto_branch j n) {a}] with F hF
      exact Finset.mem_disjSum.mpr (Or.inr ⟨a, hF (Finset.mem_singleton_self a), rfl⟩)
  refine ⟨fun z => (M z).toReal * ‖N‖⁻¹, (ENNReal.summable_toReal hsum.ne).mul_right _,
    fun _ => mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (norm_nonneg _)), ?_⟩
  filter_upwards [hcolor] with F hd z hz
  let V := B.centeredPrefix F.1 j
  let earlier (s : Item5RemainderSlot) := (B.addressRemainder j s).restrict F
  have he (s : Item5RemainderSlot) : (earlier s).value = s.read V :=
    (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid j s F)).trans
      (B.value_expandRemainder F.1 hValid j s)
  let term := item5CenteredRow c.family h c.mask (B.paired j).value
    (fun i => V.component H (B.source j) (subword f owner i) (components i (Finset.mem_univ i)))
    (jetKernelOneStepOccurrences z (lπ π) (xπ π))
  have hr := (lab z).restrict_addressChildren (D := D) H (B.source j) c.mask
    (B.paired j).value (lπ π) (xπ π) (B.addressRemainder j) F
  have hrow := (congrArg Item5FiniteExpansion.value hr).trans
    ((lab z).value_expandChildren V H (B.source j) c.mask (B.paired j).value
      (lπ π) (xπ π) earlier he)
  have hval : ((A z).restrict F).value = N * term := by
    simp only [A, Item5AddressFamily.restrict_scale, Item5AddressFamily.restrict_bind,
      Item5FiniteExpansion.value_scale, Item5FiniteExpansion.value_bind,
      show C z F = Finset.univ from ite_eq_left ⟨hd, hz⟩, Fintype.sum_unique]
    rw [show ((E z ()).restrict F).value = _ from hrow]
    simp only [N, lab, Item5CenteredUnmarkedAddress.coefficient, term, mul_assoc]
  have ht := ENNReal.toReal_mono ((ENNReal.le_tsum z).trans_lt hsum).ne (hbound F z)
  rw [toReal_enorm, hval, norm_mul] at ht
  have hd := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (norm_nonneg N))
  rw [mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hN), one_mul] at hd
  exact hd

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
