-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimReadout

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Uniform column mass outside the localized singleton sector -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RelativeSourceSlot

/-- Lowering only the spatial scale in a coefficient weight costs
at most one. The scale used for engineering and jets is fixed. -/
theorem weight_spatialScale_mono {m : ℕ} (r : Item5RelativeSourceSlot m)
    {κ b t s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hts : t ≤ s)
    (u : Pt) : r.weight κ b t t u ≤ r.weight κ b s t u := by
  let p := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  let x := Fin.append p.1 (anchor ∘ p.2.val)
  let L := wickSpatialLength (wickSpatialSites s x)
  have hs : 0 < s := ht.trans_le hts
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  have hroot : Real.sqrt (t / s) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by
      rw [one_pow]
      exact (div_le_iff₀ hs).mpr (by simpa using hts)⟩
  have hcover : wickSpatialLength (wickSpatialSites t x) ≤ L :=
    (wickSpatialLength_sites_scale_le ht.le hs x).trans
      (mul_le_of_le_one_left hL hroot)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcover hκ)) (by positivity)

/-- The direct probe leaves the relative query unchanged. -/
theorem trimInput_inl {m : ℕ} (r : Item5RelativeSourceSlot m) (D : KernelChart) (j : ℕ) :
    r.trimInput D j (.inl ()) = r := by
  rcases r with ⟨n, ⟨x, e⟩, l⟩
  rfl

end Item5RelativeSourceSlot

namespace Item5PositiveTrimColumn

variable {m : ℕ} {Z : Item5SamplingWindow}

/-- An identity column preserves its input and has absolute coefficient one. -/
theorem input_and_weight_of_identity (c : Item5PositiveTrimColumn m Z)
    (D : KernelChart) (j : ℕ) (h : c.2.val = .inl ()) :
    c.input D j = c.1 ∧ ‖(c.1.relativeTrimProbe D j c.2.val).weight‖ₑ = 1 := by
  constructor
  · exact (congrArg (c.1.trimInput D j) h).trans (c.1.trimInput_inl D j)
  · rw [h]
    exact enorm_one

/-- Any selected nonidentity column has a singleton source and two fields. -/
theorem singleton_of_nonidentity (c : Item5PositiveTrimColumn m Z)
    (h : c.2.val ≠ .inl ()) : m = 0 ∧ c.1.1 = 0 := by
  have hc : c.1.posWord.2 = [] ∧ c.1.1 + 2 = 2 := by
    by_contra hn
    have hmem : c.2.val ∈ ({Sum.inl ()} : Finset Item5SourceTrimAddress) := by
      simpa only [Item5SourceTrimAddress.window, ite_eq_right hn] using
        (show c.2.val ∈ Item5SourceTrimAddress.window Z c.1.posWord (c.1.1 + 2) from c.2.property)
    exact h (Finset.mem_singleton.mp hmem)
  have he := congrArg List.length hc.1
  change (List.ofFn (fun i : Fin m => c.1.2.1.2.val i.succ)).length = 0 at he
  rw [List.length_ofFn] at he
  exact ⟨he, by omega⟩

/-- A selected column preserves the natural fermion-degree index. -/
theorem input_degree (c : Item5PositiveTrimColumn m Z) (D : KernelChart) (j : ℕ) :
    (c.input D j).1 = c.1.1 := rfl

/-- Every identity column in the positive trim is a contraction of
the spatial weight. -/
theorem identity_weight_le (c : Item5PositiveTrimColumn m Z) (D : KernelChart) (j : ℕ)
    (h : c.2.val = .inl ()) {κ b s t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (ht : 0 < t) (hts : t ≤ s) :
    c.weight D j κ b s t ≤ 1 := by
  obtain ⟨hinput, hnorm⟩ := c.input_and_weight_of_identity D j h
  change c.1.weight κ b t t 0 * ‖(c.1.relativeTrimProbe D j c.2.val).weight‖ₑ /
    (c.input D j).weight κ b s t 0 ≤ 1
  rw [hinput, hnorm, mul_one]
  apply (ENNReal.div_le_iff_le_mul
    (.inl (c.1.weight_ne_zero κ b s t hb ht 0)) (.inl (c.1.weight_ne_top κ b s t 0))).mpr
  simpa only [one_mul] using c.1.weight_spatialScale_mono hκ hb ht hts 0

/-- Outside the singleton bilinear there is at most one column with
a given input query. Its unit bound is independent of cutoff, anchor,
source order and degree. -/
theorem tsum_weight_le_of_identitySector (D : KernelChart) (j : ℕ)
    (r : Item5RelativeSourceSlot m) (hsector : m ≠ 0 ∨ r.1 ≠ 0)
    {κ b s t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hts : t ≤ s) :
    (∑' c : {c : Item5PositiveTrimColumn m Z // c.input D j = r}, c.val.weight D j κ b s t) ≤ 1 := by
  let I := {c : Item5PositiveTrimColumn m Z // c.input D j = r}
  have hI (c : I) : c.val.2.val = .inl () := by
    by_contra h
    obtain ⟨hm, hn⟩ := c.val.singleton_of_nonidentity h
    have hr : r.1 = 0 := (congrArg Sigma.fst c.property).symm.trans
      ((c.val.input_degree D j).trans hn)
    exact hsector.elim (fun h => h hm) (fun h => h hr)
  have hsub : Subsingleton I := ⟨by
    intro c d
    have hc := ((c.val.input_and_weight_of_identity D j (hI c)).1).symm.trans c.property
    have hd := ((d.val.input_and_weight_of_identity D j (hI d)).1).symm.trans d.property
    apply Subtype.ext
    rcases c with ⟨⟨a, i⟩, ha⟩
    rcases d with ⟨⟨e, k⟩, he⟩
    have eq : a = e := hc.trans hd.symm
    subst e
    exact congrArg (Sigma.mk a) (Subtype.ext ((hI ⟨⟨a, i⟩, ha⟩).trans
      (hI ⟨⟨a, k⟩, he⟩).symm))⟩
  let _ : Subsingleton I := hsub
  classical
  by_cases h : Nonempty I
  · obtain ⟨c⟩ := h
    rw [tsum_eq_single c]
    · exact c.val.identity_weight_le D j (hI c) hκ hb ht hts
    · intro d hd
      exact False.elim (hd (Subsingleton.elim _ _))
  · haveI : IsEmpty I := not_nonempty_iff.mp h
    simp

end Item5PositiveTrimColumn

/-- At source orders at least two, only the actual identity column
is selected. Transport therefore preserves the envelope cap. -/
theorem item5PositiveTrimRow_env_of_higherOrder {m : ℕ} (hm : 0 < m)
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b s t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hts : t ≤ s)
    {cap : ENNReal} (h : Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap) :
    Env (item5PositiveTrimRow (m := m) D j F A pull w κ b t) cap := by
  simpa only [one_mul] using
    item5PositiveTrimRow_env_of_columnMass D j F A pull w κ b s t hb ht
      (fun r => Item5PositiveTrimColumn.tsum_weight_le_of_identitySector D j r
        (Or.inl hm.ne') hκ hb ht hts) h

end TiltedIsing.Impl.RG.Packet3
