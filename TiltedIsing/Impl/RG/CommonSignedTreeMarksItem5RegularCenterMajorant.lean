-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldColorMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegular
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import Mathlib.Tactic

/-! # Dominate the internal center sums on the regular chart -/

public section

open Classical Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem regular_mem_centerWindow {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {e : SourceWord} (owner : Fin e.length → Fin (r + 1))
    (h : ChannelIx a) {Z : Finset (Fin (q + q) → JetLeg × Pt)} {z} (hz : z ∈ Z)
    {j : ℕ} (hreg : D.loc = .taylor ∨ j = 0) :
    (⟨owner, h, z, fun _ _ => .regular⟩ : Item5CenteredUnmarkedAddress a e) ∈
      Item5CenteredUnmarkedAddress.window Z (Item5CenteredState.selection D j) := by
  have hsplit : ¬ (D.loc = .sine ∧ j ≠ 0) := by
    rcases hreg with ht | h0
    · simp [ht]
    · simp [h0]
  simp only [Item5CenteredUnmarkedAddress.window, Finset.mem_sigma, Finset.mem_univ,
    true_and, Item5CenteredState.selection, ← and_assoc, hsplit, false_and, ite_false]
  exact Finset.mem_product.mpr ⟨hz, Finset.mem_pi.mpr fun _ _ => Finset.mem_singleton_self _⟩

private theorem sum_centerChannels_le {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (owner : Fin e.length → Fin (r + 1))
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (hreg : D.loc = .taylor ∨ j = 0)
    (m : Item5CenteredUnmarkedAddress a e → ENNReal) :
    (∑ z ∈ Z, ∑ h : ChannelIx a, m ⟨owner, h, z, fun _ _ => .regular⟩) ≤
      ∑ i ∈ Item5CenteredUnmarkedAddress.window Z (Item5CenteredState.selection D j), m i := by
  let P := Z.product (Finset.univ : Finset (ChannelIx a))
  let label (zh : (Fin (q + q) → JetLeg × Pt) × ChannelIx a) :
      Item5CenteredUnmarkedAddress a e := ⟨owner, zh.2, zh.1, fun _ _ => .regular⟩
  have hm : (∑ zh ∈ P, m (label zh)) =
      ∑ z ∈ Z, ∑ h : ChannelIx a, m ⟨owner, h, z, fun _ _ => .regular⟩ :=
    Finset.sum_product Z Finset.univ _
  rw [← hm]
  apply Finset.sum_le_sum_of_injOn label
  · intro b _ c _ hbc
    exact Prod.ext (congrArg (fun k => k.2.2.1) hbc) (congrArg (fun k => k.2.1) hbc)
  · intro i hi
    obtain ⟨zh, hz, rfl⟩ := Finset.mem_image.mp hi
    exact regular_mem_centerWindow owner zh.2 (Finset.mem_product.mp hz).1 hreg
  · intro _ _
    exact le_rfl
  · exact fun _ _ _ => zero_le

private theorem colorWindow_mass_le (B : Item5PrimitivePrefix D)
    (j : ℕ) (f : SourceWord) (hf : f ≠ []) {n : ℕ} (d : Item5FieldColor n)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (π : Equiv.Perm (Fin n))
    (F : Item5Cutoff) (hd : d ∈ ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n))
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let c := d.datum
    let H : Hist j := fun i => B.history i.val
    let lπ (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
    let xπ (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
    let W := Item5CenteredUnmarkedAddress.window (d := c.family) (e := f)
      ((F.1.lattice j).internalAt xπ c.pairs) (Item5CenteredState.selection D j)
    let p : ℂ := (n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
    ‖p‖ₑ * (∑ a ∈ W, (a.addressChildren (D := D) H (B.source j) c.mask
      (B.paired j).value lπ xπ (B.addressRemainder j)).cutoffMass F w) ≤
      (B.addressFieldRows j ⟨f, n, l, x⟩ (B.addressRemainder j)).cutoffMass F w := by
  cases f with
  | nil => exact (hf rfl).elim
  | cons e es =>
    intro c H lπ xπ W p
    let X (ρ : Equiv.Perm (Fin n)) (k : Item5FieldColor n) :=
      (F.1.lattice j).internalAt (fun i : Fin k.datum.external => x (ρ (Fin.cast k.external_eq i)))
        k.datum.pairs
    let m (ρ : Equiv.Perm (Fin n)) (k : Item5FieldColor n) : ENNReal :=
      ∑ a ∈ Item5CenteredUnmarkedAddress.window (d := k.datum.family) (e := e :: es)
        (X ρ k) (Item5CenteredState.selection D j),
        (a.addressChildren (D := D) H (B.source j) k.datum.mask (B.paired j).value
          (fun i => l (ρ (Fin.cast k.external_eq i)))
          (fun i => x (ρ (Fin.cast k.external_eq i))) (B.addressRemainder j)).cutoffMass F w
    let S := ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n)
    let f (ρ : Equiv.Perm (Fin n)) : ENNReal :=
      ‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign ρ : ℂ)‖ₑ * ∑ k ∈ S, m ρ k
    have he : (B.addressFieldRows j ⟨e :: es, n, l, x⟩ (B.addressRemainder j)).cutoffMass F w =
        ∑ ρ, f ρ := by
      simp only [addressFieldRows, Item5AddressFamily.cutoffMass_bind,
        Item5AddressFamily.cutoffMass_scale, Item5RemainderSlot.exteriorProbe,
        Item5UnmarkedFieldAddress.window, f, X, m, S, H, Function.comp_def]
      apply Finset.sum_congr rfl
      intro ρ _
      let P (G : Item5Cutoff) : Finset (Item5UnmarkedFieldAddress n (e :: es)) :=
        (((G.1.lattice j).self n).disjSum ((G.1.lattice j).branch n)).sigma fun (k : Item5FieldColor n) =>
          Item5CenteredUnmarkedAddress.window
            ((G.1.lattice j).internalAt
              (fun i : Fin k.datum.external => x (ρ (Fin.cast k.external_eq i))) k.datum.pairs)
            (Item5CenteredState.selection D j)
      let Y (i : Item5UnmarkedFieldAddress n (e :: es)) := i.2.addressChildren (D := D) H
        (B.source j) i.1.datum.mask (B.paired j).value
        (fun k => l (ρ (Fin.cast i.1.external_eq k)))
        (fun k => x (ρ (Fin.cast i.1.external_eq k))) (B.addressRemainder j)
      have hP : (Item5AddressFamily.bind P Y).cutoffMass F w = ∑ k ∈ S, m ρ k :=
        (Item5AddressFamily.cutoffMass_bind P Y F w).trans
          (Finset.sum_sigma S _ (fun v => (Y v).cutoffMass F w))
      exact congrArg (‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign ρ : ℂ)‖ₑ * ·) hP
    rw [he]
    have hi : m π d ≤ ∑ k ∈ S, m π k :=
      Finset.single_le_sum (fun _ _ => zero_le) hd
    exact (mul_le_mul_right hi ‖p‖ₑ).trans
      (Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ π))

private theorem cutoffMass_gatedScale_tsum_eq {I H : Type} [Fintype H]
    (P : Finset I) (g : I → H → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (p : ℂ) (ok : Prop) [Decidable ok] [DecidableEq I] (C : I → Item5Cutoff → Finset H)
    (hC : ∀ z, C z F = if ok ∧ z ∈ P then Finset.univ else ∅) :
    let A (z : I) := (Item5AddressFamily.bind (C z) (g z)).scale p
    (∑' z, (A z).cutoffMass F w) =
      if ok then ‖p‖ₑ * ∑ z ∈ P, ∑ h : H, (g z h).cutoffMass F w else 0 := by
  classical
  intro A
  rw [tsum_eq_sum (s := P)]
  · by_cases hok : ok
    · rw [ite_eq_left hok, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have h : ok ∧ z ∈ P := ⟨hok, hz⟩
      simp only [A, Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind,
        hC z, ite_eq_left h]
    · simp only [A, Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind,
        hC, hok, false_and, ite_false, Finset.sum_empty, mul_zero, Finset.sum_const_zero]
  · intro z hz
    simp only [A, Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind,
      hC z, hz, and_false, ite_false, Finset.sum_empty, mul_zero]

private theorem sum_regularCenter_eq {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (heven : ∀ i, Even (a.words i).length) (owner : Fin e.length → Fin (r + 1))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw)
    (z : Fin (q + q) → JetLeg × Pt) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let N : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * (∏ i, ((subword e owner i).length.factorial : ℂ))
    (∑ h : ChannelIx a,
      Item5CenteredUnmarkedAddress.coefficient mask g (fun f _ _ => ⟨U f, none⟩) l x
        ⟨owner, h, z, fun _ _ => .regular⟩) =
      N * (jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask (fun i => U (subword e owner i)))
        (jetKernelOneStepOccurrences z l x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)) := by
  intro N
  rw [item5_bbf_eq_sum_channels a heven]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Item5CenteredUnmarkedAddress.coefficient, item5_centeredRow_regular]
  rfl

/-- The regular center summands are dominated by the supported mass of
the original recursive rows. Grouping the original rows by center
retains the complete BBF labels, the Taylor allocation and the exterior
permutation. -/
theorem exists_regularCenterMajorant_of_cutoffMass (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (d : Item5FieldColor n)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hreg : D.loc = .taylor ∨ j = 0) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K) :
    let c := d.datum
    let H : Hist j := fun i => B.history i.val
    let f := e.1 :: e.2
    let lπ (π : Equiv.Perm (Fin n)) (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
    let xπ (π : Equiv.Perm (Fin n)) (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
    ∀ (owner : Fin f.length → Fin (d.siblings + 1)) (π : Equiv.Perm (Fin n)),
      ∃ M : (Fin (c.pairs + c.pairs) → JetLeg × Pt) → ℝ, Summable M ∧
        (∀ z, 0 ≤ M z) ∧ ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
          ∀ z ∈ (F.1.lattice j).internalAt (xπ π) c.pairs,
            ‖jetKernelOneStepInputProduct c.family
                (sourceRGRawMaskedInput c.family c.mask
                  (fun i => (B.centeredPrefix F.1 j).prepared H (B.source j) (subword f owner i)))
                (jetKernelOneStepOccurrences z (lπ π) (xπ π)) *
              renormalizedVertexCumulant c.family (jetKernelOneStepCovariance (B.paired j).value z)‖
                ≤ M z := by
  intro c H f lπ xπ owner π
  let Z (F : Item5Cutoff) := (F.1.lattice j).internalAt (xπ π) c.pairs
  let S (F : Item5Cutoff) := ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n)
  let lab (z : Fin (c.pairs + c.pairs) → JetLeg × Pt) (h : ChannelIx c.family) :
      Item5CenteredUnmarkedAddress c.family f := ⟨owner, h, z, fun _ _ => .regular⟩
  let E (z) (h : ChannelIx c.family) :=
    (lab z h).addressChildren (D := D) H (B.source j) c.mask (B.paired j).value
      (lπ π) (xπ π) (B.addressRemainder j)
  let C (z) (F : Item5Cutoff) : Finset (ChannelIx c.family) :=
    if d ∈ S F ∧ z ∈ Z F then Finset.univ else ∅
  let p : ℂ := (n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
  let w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal := fun _ _ _ => 1
  let A z := (Item5AddressFamily.bind (C z) (E z)).scale p
  have hA z : (A z).Nested := by
    apply Item5AddressFamily.Nested.scale
    refine Item5AddressFamily.nested_bind _ _ (fun F G hFG => ?_) fun h => ?_
    · by_cases hz : d ∈ S F ∧ z ∈ Z F
      · have hS := Finset.disjSum_mono ((hFG.1 j).1 n) ((hFG.1 j).2.1 n)
        have hZ := LatticeWindow.internalAt_subset_of_included (hFG.1 j) (xπ π) c.pairs
        rw [show C z F = Finset.univ from ite_eq_left hz,
          show C z G = Finset.univ from ite_eq_left ⟨hS hz.1, hZ hz.2⟩]
      · rw [show C z F = ∅ from ite_eq_right hz]
        exact Finset.empty_subset _
    · exact (lab z h).nested_addressChildren (D := D) _ _ _ _ _ _ (B.nested_addressRemainder j)
  have hMass (F : Item5Cutoff) : (∑' z, (A z).cutoffMass F w) ≤ K := by
    have he : (∑' z, (A z).cutoffMass F w) =
        if d ∈ S F then ‖p‖ₑ * ∑ z ∈ Z F, ∑ h : ChannelIx c.family, (E z h).cutoffMass F w else 0 :=
      cutoffMass_gatedScale_tsum_eq (Z F) E F w p (d ∈ S F) C (fun z => by
        by_cases hz : d ∈ S F ∧ z ∈ Z F
        · simp only [C, ite_eq_left hz]
        · simp only [C, ite_eq_right hz])
    rw [he]
    by_cases hd : d ∈ S F
    · rw [ite_eq_left hd]
      let W := Item5CenteredUnmarkedAddress.window (d := c.family) (e := f)
        (Z F) (Item5CenteredState.selection D j)
      let m (a : Item5CenteredUnmarkedAddress c.family f) :=
        (a.addressChildren (D := D) H (B.source j) c.mask (B.paired j).value
          (lπ π) (xπ π) (B.addressRemainder j)).cutoffMass F w
      have hW : (∑ z ∈ Z F, ∑ h : ChannelIx c.family, (E z h).cutoffMass F w) ≤
          ∑ a ∈ W, m a :=
        sum_centerChannels_le owner (Z F) hreg m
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
  filter_upwards [hcolor] with F hd
  intro z hz
  let V := B.centeredPrefix F.1 j
  let earlier (s : Item5RemainderSlot) := (B.addressRemainder j s).restrict F
  have he (s : Item5RemainderSlot) : (earlier s).value = s.read V :=
    (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid j s F)).trans
      (B.value_expandRemainder F.1 hValid j s)
  let term := jetKernelOneStepInputProduct c.family
    (sourceRGRawMaskedInput c.family c.mask (fun i => V.prepared H (B.source j) (subword f owner i)))
    (jetKernelOneStepOccurrences z (lπ π) (xπ π))
  have heven (i : Fin (d.siblings + 1)) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  have hc (g : SourceWord) : V.component H (B.source j) g .regular = ⟨V.prepared H (B.source j) g, none⟩ := by
    have hsplit : ¬ (D.loc = .sine ∧ j ≠ 0) := by
      rcases hreg with ht | h0
      · simp [ht]
      · simp [h0]
    simp only [Item5CenteredState.component, ← and_assoc, hsplit, false_and, ite_false]
  have hval : ((A z).restrict F).value =
      N * (term * renormalizedVertexCumulant c.family (jetKernelOneStepCovariance (B.paired j).value z)) := by
    simp only [A, Item5AddressFamily.restrict_scale, Item5AddressFamily.restrict_bind,
      Item5FiniteExpansion.value_scale, Item5FiniteExpansion.value_bind,
      show C z F = Finset.univ from ite_eq_left ⟨hd, hz⟩]
    have hrow (h : ChannelIx c.family) :
        ((E z h).restrict F).value =
          (lab z h).coefficient c.mask (B.paired j).value (fun v _ => V.component H (B.source j) v)
            (lπ π) (xπ π) := by
      have hr := (lab z h).restrict_addressChildren (D := D) H (B.source j)
        c.mask (B.paired j).value (lπ π) (xπ π) (B.addressRemainder j) F
      exact (congrArg Item5FiniteExpansion.value hr).trans
        ((lab z h).value_expandChildren V H (B.source j) c.mask (B.paired j).value
          (lπ π) (xπ π) earlier he)
    simp only [hrow]
    have hp := sum_regularCenter_eq (a := c.family) heven owner c.mask (B.paired j).value
      (V.prepared H (B.source j)) z (lπ π) (xπ π)
    have hh (h : ChannelIx c.family) :
        (lab z h).coefficient c.mask (B.paired j).value (fun v _ => V.component H (B.source j) v)
          (lπ π) (xπ π) =
        (lab z h).coefficient c.mask (B.paired j).value
          (fun v _ _ => ⟨V.prepared H (B.source j) v, none⟩) (lπ π) (xπ π) := by
      simp only [lab, Item5CenteredUnmarkedAddress.coefficient, hc]
    simp only [hh]
    rw [hp]
    exact (mul_assoc _ _ _).symm
  have ht := ENNReal.toReal_mono ((ENNReal.le_tsum z).trans_lt hsum).ne (hbound F z)
  rw [toReal_enorm, hval, norm_mul] at ht
  have hp := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (norm_nonneg N))
  rw [mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hN), one_mul] at hp
  exact hp

/-- On a regular shell the bound on the actual finite Wick occurrences
supplies both internal center summability and outer color summability.
The production identification uses pointwise convergence of the
preceding ordinary and sourced remainders. -/
theorem tendsto_field_and_hasSum_regular_of_cutoffMass (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hreg : D.loc = .taylor ∨ j = 0) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n + 1, l, x⟩ (B.addressRemainder j)).cutoffMass F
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
    let J := orderedField g U f (n + 1) l x
    Tendsto (fun F => (V F).field H (B.source j) (F.1.lattice j) g f (n + 1) l x)
      Item5Cutoff.exhaustion (𝓝 J) ∧
      HasSum (fun d : Item5FieldColor (n + 1) => d.productionCoefficient g U f l x)
        (J - U f (n + 1) l x) := by
  intro H V U g f J
  apply B.tendsto_field_and_hasSum_of_cutoffMass_and_colorLimits hValid j e l x hK hmass
    hordinary hsource
  intro d
  let Vf := fun F : Item5Cutoff => B.centeredPrefix F.1 j
  have hinput := B.tendsto_preparedInput_of_remainderLimits j hordinary hsource
  have h := B.exists_regularCenterMajorant_of_cutoffMass hValid j e d l x hreg hK hmass
  dsimp only at h
  choose M hM hM₀ hdom using h
  exact d.tendsto_finiteCoefficient_regular_of_dominated Vf H (B.source j) g U f l x hreg
    hinput M hM hM₀ hdom

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
