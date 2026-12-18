-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
public import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledTaylor
import Mathlib.Tactic

/-! # Grassmann reordering of the local contact words

A local contact word is read at a single point. Reordering its fields
multiplies the read by the sign of the permutation, a repeated bare field
gives the zero word, and on a translation-neutral read a derivative moves
from one field of a pair to the other with a minus sign. These identities
express the read of a raw ordered word through the ordered local labels
with the quadratic and quartic contact signs. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

section

variable (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)

/-- Reordering the fields of a labelled word multiplies its read by the
sign of the permutation. -/
theorem nativeOrdinaryLabelledRetainedRead_perm {n : ℕ} (β : Fin n → Bool × Bool)
    (ds : Fin n → List (ℝ × ℝ)) (y : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n)) :
    nativeOrdinaryLabelledRetainedRead c L T a read (β ∘ π) (ds ∘ π) (y ∘ π) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * nativeOrdinaryLabelledRetainedRead c L T a read β ds y := by
  unfold nativeOrdinaryLabelledRetainedRead
  have h := (ExteriorAlgebra.ιMulti ℂ n).map_perm
    (fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (ds l) (y l)) π
  change read ((ExteriorAlgebra.ιMulti ℂ n)
    ((fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (ds l) (y l)) ∘ π)) = _
  rw [h, Units.smul_def, map_zsmul, zsmul_eq_mul]

/-- A word with two equal fields at the same point is zero. -/
theorem nativeOrdinaryLabelledRetainedRead_eq_zero_of_eq {n : ℕ} (β : Fin n → Bool × Bool)
    (ds : Fin n → List (ℝ × ℝ)) (y : Fin n → ℝ × ℝ) {i j : Fin n} (hij : i ≠ j)
    (hβ : β i = β j) (hds : ds i = ds j) (hy : y i = y j) :
    nativeOrdinaryLabelledRetainedRead c L T a read β ds y = 0 := by
  unfold nativeOrdinaryLabelledRetainedRead
  rw [(ExteriorAlgebra.ιMulti ℂ n).map_eq_zero_of_eq _ (by rw [hβ, hds, hy]) hij, map_zero]

/-- The ordered positive-chirality-first quartic colors as an
enumeration of all colors. -/
@[expose] def nativePositionLocalQuarticEquiv : Fin 4 ≃ Bool × Bool where
  toFun := nativePositionLocalQuarticColors
  invFun β := ⟨nativePositionLocalColorIndex β, by
    unfold nativePositionLocalColorIndex; split_ifs <;> omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv β := by
    rcases β with ⟨_ | _, _ | _⟩ <;> rfl

/-- The quartic sign at the canonical ordered colors. -/
theorem nativePositionQuarticContactSign_canonical (β : Fin 4 → Bool × Bool) :
    nativePositionQuarticContactSign β nativePositionLocalQuarticColors =
      ∑ π : Equiv.Perm (Fin 4),
        if β = nativePositionLocalQuarticColors ∘ π then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0 := by
  unfold nativePositionQuarticContactSign
  simp only [ite_true]

/-- A bare quartic word at one point is the signed sum of its ordered
local labels. -/
theorem nativeOrdinaryLabelledRetainedRead_quartic_eq_signedSum
    (β : Fin 4 → Bool × Bool) (y : ℝ × ℝ) :
    nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => y) =
      ∑ γ : Fin 4 → Bool × Bool, nativePositionQuarticContactSign β γ *
        nativeOrdinaryLabelledRetainedRead c L T a read γ (fun _ => []) (fun _ => y) := by
  classical
  let can := nativePositionLocalQuarticColors
  rw [Fintype.sum_eq_single can (fun γ hγ => by
    simp [nativePositionQuarticContactSign, can, hγ]),
    nativePositionQuarticContactSign_canonical, Finset.sum_mul]
  by_cases hInj : Function.Injective β
  · -- β is a reordering of the canonical colors
    let e : Fin 4 ≃ Bool × Bool := Equiv.ofBijective β
      ((Fintype.bijective_iff_injective_and_card β).mpr ⟨hInj, by simp⟩)
    let π : Equiv.Perm (Fin 4) := e.trans nativePositionLocalQuarticEquiv.symm
    have hβ : β = nativePositionLocalQuarticColors ∘ π := by
      funext i
      change β i = nativePositionLocalQuarticEquiv (nativePositionLocalQuarticEquiv.symm (e i))
      rw [Equiv.apply_symm_apply]
      rfl
    rw [Fintype.sum_eq_single π (fun σ hσ => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hσ (Equiv.ext fun i => by
        have h2 : nativePositionLocalQuarticEquiv (σ i) = nativePositionLocalQuarticEquiv (π i) :=
          congrFun (h.symm.trans hβ) i
        exact nativePositionLocalQuarticEquiv.injective h2)), zero_mul]),
      ite_eq_left_of_eq_true _ _ (eq_true hβ)]
    conv_lhs => rw [hβ]
    exact nativeOrdinaryLabelledRetainedRead_perm c L T a read nativePositionLocalQuarticColors
      (fun _ => []) (fun _ => y) π
  · -- a repeated color gives the zero word on both sides
    obtain ⟨i, j, hβ, hij⟩ : ∃ i j, β i = β j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hInj
      obtain ⟨i, j, h, hne⟩ := hInj
      exact ⟨i, j, h, hne⟩
    rw [nativeOrdinaryLabelledRetainedRead_eq_zero_of_eq c L T a read β _ _ hij hβ rfl rfl]
    symm
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hInj (by
      rw [h]
      exact nativePositionLocalQuarticEquiv.injective.comp π.injective)), zero_mul]

/-- The color index is injective. -/
theorem nativePositionLocalColorIndex_injective :
    Function.Injective nativePositionLocalColorIndex := by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> first | rfl | (simp [nativePositionLocalColorIndex] at h)

/-- The bare quadratic sign selects the strictly ordered colors, with the
transposition sign for a reversed raw word. -/
theorem nativePositionQuadraticContactSign_bare (β γ : Fin 2 → Bool × Bool) :
    nativePositionQuadraticContactSign β γ (fun _ => []) (fun _ => []) =
      if nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1) then
        (if β = γ then 1 else if (fun i => β (Equiv.swap 0 1 i)) = γ then -1 else 0)
      else 0 := by
  unfold nativePositionQuadraticContactSign
  have hinj : nativePositionLocalColorIndex (γ 0) = nativePositionLocalColorIndex (γ 1) →
      γ 0 = γ 1 := fun h => nativePositionLocalColorIndex_injective h
  by_cases hlt : nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1)
  · have hne : γ 0 ≠ γ 1 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    simp only [hlt, ite_true, not_lt.mpr hlt.le, ne_eq, not_true_eq_false, hne, false_and,
      or_self, ite_false]
  · have hc : nativePositionLocalColorIndex (γ 1) < nativePositionLocalColorIndex (γ 0) ∨
        γ 0 = γ 1 := by
      rcases Nat.lt_or_ge (nativePositionLocalColorIndex (γ 1))
        (nativePositionLocalColorIndex (γ 0)) with h | h
      · exact .inl h
      · exact .inr (hinj (by omega))
    rcases hc with hc | hc <;> simp [hc, hlt]

/-- A bare quadratic word at one point is the signed sum of its ordered
local labels. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum
    (β : Fin 2 → Bool × Bool) (y : ℝ × ℝ) :
    nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => y) =
      ∑ γ : Fin 2 → Bool × Bool,
        nativePositionQuadraticContactSign β γ (fun _ => []) (fun _ => []) *
          nativeOrdinaryLabelledRetainedRead c L T a read γ (fun _ => []) (fun _ => y) := by
  classical
  simp_rw [nativePositionQuadraticContactSign_bare]
  let idx := nativePositionLocalColorIndex
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hswap : (fun i => β (sw i)) 0 = β 1 ∧ (fun i => β (sw i)) 1 = β 0 := by
    simp [sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rcases lt_trichotomy (idx (β 0)) (idx (β 1)) with h | h | h
  · rw [Fintype.sum_eq_single β (fun γ hγ => by
      by_cases hlt : idx (γ 0) < idx (γ 1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_right_of_eq_false _ _ (eq_false hγ.symm)]
        by_cases hs : (fun i => β (sw i)) = γ
        · rw [← hs, hswap.1, hswap.2] at hlt
          omega
        · change (if (fun i => β (sw i)) = γ then (-1 : ℂ) else 0) * _ = 0
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs), zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), zero_mul])]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  · have hβ : β 0 = β 1 := nativePositionLocalColorIndex_injective h
    rw [nativeOrdinaryLabelledRetainedRead_eq_zero_of_eq c L T a read β _ _
      (show (0 : Fin 2) ≠ 1 by decide) hβ rfl rfl]
    symm
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases hlt : idx (γ 0) < idx (γ 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      by_cases h1 : β = γ
      · rw [← h1] at hlt
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases hs : (fun i => β (sw i)) = γ
        · rw [← hs, hswap.1, hswap.2] at hlt
          omega
        · change (if (fun i => β (sw i)) = γ then (-1 : ℂ) else 0) * _ = 0
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs), zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), zero_mul]
  · let γ₀ : Fin 2 → Bool × Bool := fun i => β (sw i)
    have hne : β ≠ γ₀ := fun e => by
      have := congrFun e 0
      rw [show γ₀ 0 = β 1 from hswap.1] at this
      rw [this] at h
      exact lt_irrefl _ h
    rw [Fintype.sum_eq_single γ₀ (fun γ hγ => by
      by_cases hlt : idx (γ 0) < idx (γ 1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        by_cases h1 : β = γ
        · rw [← h1] at hlt
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          change (if γ₀ = γ then (-1 : ℂ) else 0) * _ = 0
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hγ)), zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), zero_mul])]
    have hlt : idx (γ₀ 0) < idx (γ₀ 1) := by
      rw [show γ₀ 0 = β 1 from hswap.1, show γ₀ 1 = β 0 from hswap.2]
      exact h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_right_of_eq_false _ _ (eq_false hne)]
    change _ = (if γ₀ = γ₀ then (-1 : ℂ) else 0) * _
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hp := nativeOrdinaryLabelledRetainedRead_perm c L T a read β (fun _ => []) (fun _ => y) sw
    have hsign : ((Equiv.Perm.sign sw : ℤ) : ℂ) = -1 := by
      simp [sw]
    rw [hsign] at hp
    change nativeOrdinaryLabelledRetainedRead c L T a read γ₀ (fun _ => []) (fun _ => y) = _ at hp
    rw [hp]
    ring

/-- The ordered local contact atoms of one trimmed row, read on a
coordinate. -/
@[expose] noncomputable def nativePositionContactAtomRead {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m.val dirs)
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) : ℂ :=
  ∑ l : NativePositionLocalLabel m, read (nativeSuccessorPairedJetWord c L T a
    (nativePositionLocalWordLabels.colors m l) (nativePositionLocalWordLabels.directions m l)
    (VectorMeasure.dirac
      (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ)
      (nativePositionContactAmplitude trim geometry β ζ V l)))

private theorem dirs_eq_nil_of_order_zero' {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (h : ordinaryJetOrder dirs = 0) : dirs = fun _ => [] := by
  funext i
  exact List.eq_nil_of_length_eq_zero
    ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ _))

/-- On a translation-neutral coordinate each local atom restores one Haar
area times the read of its ordered word at a single point. -/
theorem nativePositionContactAtomRead_eq {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m.val dirs)
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (geometry : NativePositionTrimGeometry)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) :
    let read := (basis _).coord u
    nativePositionContactAtomRead trim c L T a geometry β ζ read V =
      ∑ l : NativePositionLocalLabel m, (T : ℂ)^2 *
        (nativeOrdinaryLabelledRetainedRead c L T a read (nativePositionLocalWordLabels.colors m l)
          (fun i => (nativePositionLocalWordLabels.directions m l i).map ![(1,0),(0,1)]) 0 *
          nativePositionContactAmplitude trim geometry β ζ V l) := by
  intro read
  unfold nativePositionContactAtomRead
  refine Finset.sum_congr rfl fun l _ => ?_
  exact nativePositionContactAtom_coord c L T a u hNeutral _ _ _

/-- A kept row has no contacts. -/
theorem nativePositionContactAtomRead_keep {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (h : 3 ≤ f/2 + (ordinaryJetOrder dirs + m.val)) :
    let read := (basis _).coord u
    let trim : NativePositionTrim f m.val dirs := .keep h
    nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β ζ read V =
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
  intro read trim
  rw [nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
  have hAmp (l : NativePositionLocalLabel m) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V l = 0 := by
    have hList : trim.contactAmplitudes (nativePositionTrimGeometryT T r hr) V = [] := rfl
    unfold nativePositionContactAmplitude
    rw [hList]
    simp
  simp only [hAmp, mul_zero, Finset.sum_const_zero, trim, NativePositionTrim.contactReadT]

/-- The ordinary quartic row restores its first contact on the ordered
quartic labels. -/
theorem nativePositionContactAtomRead_quartic {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (hf : f = 4) (hm : m.val = 0) (h : ordinaryJetOrder dirs = 0) :
    let read := (basis _).coord u
    let trim : NativePositionTrim f m.val dirs := .quartic hf hm h
    nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β ζ read V =
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
  obtain rfl : m = 0 := Fin.ext hm
  subst hf
  obtain rfl := dirs_eq_nil_of_order_zero' h
  intro read trim
  rw [nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
  let FC := nativePositionTrimFirstContact (nativePositionTrimGeometryT T r hr)
    (.inl 0) V
  have hAmp (γ : Fin 4 → Bool × Bool) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V (.inr γ) =
        ζ⁻¹ ^ 2 * (nativePositionQuarticContactSign β γ * FC) := by
    have hList : trim.contactAmplitudes (nativePositionTrimGeometryT T r hr) V =
        [(fun _ => [], FC)] := rfl
    unfold nativePositionContactAmplitude
    rw [hList, dite_eq_left (show (4 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inr γ) from rfl)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [dite_eq_left trivial]
    rfl
  have hAmpL (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V (.inl q) =
        0 := by
    unfold nativePositionContactAmplitude
    exact dite_eq_right (by change ¬ (4 : ℕ) = 2; decide)
  have hR (γ : Fin 4 → Bool × Bool) :
      nativeOrdinaryLabelledRetainedRead c L T a ((basis (irDim c L)).coord u)
        (nativePositionLocalWordLabels.colors 0 (.inr γ))
        (fun i => (nativePositionLocalWordLabels.directions 0 (.inr γ) i).map ![(1,0),(0,1)]) 0 =
      nativeOrdinaryLabelledRetainedRead c L T a read γ (fun _ => []) (fun _ => 0) := rfl
  have hC : nativeCenteredRetainedRead c L T a read 4 β 0 =
      nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => 0) := by
    unfold nativeCenteredRetainedRead nativeOrdinaryLabelledRetainedRead
    simp only [nativeOrdinaryOccurrenceJet_nil]
    rfl
  erw [Fintype.sum_sum_type]
  simp only [hAmpL, mul_zero, Finset.sum_const_zero, zero_add, hAmp]
  change _ = ζ⁻¹ ^ (4/2) * ((T : ℂ)^2 * (nativeCenteredRetainedRead c L T a read 4 β 0 * FC))
  rw [hC, nativeOrdinaryLabelledRetainedRead_quartic_eq_signedSum, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hR γ]
  ring

/-- The marked quadratic row restores its first contact on the ordered
marked labels. -/
theorem nativePositionContactAtomRead_marked {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (hf : f = 2) (hm : m.val = 1) (h : ordinaryJetOrder dirs = 0) :
    let read := (basis _).coord u
    let trim : NativePositionTrim f m.val dirs := .marked hf hm h
    nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β ζ read V =
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
  obtain rfl : m = 1 := Fin.ext hm
  subst hf
  obtain rfl := dirs_eq_nil_of_order_zero' h
  intro read trim
  rw [nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
  let FC := nativePositionTrimFirstContact (nativePositionTrimGeometryT T r hr)
    (.inr (Fin.cast hm.symm 0)) V
  have hAmp (γ : Fin 2 → Bool × Bool) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V γ =
        ζ⁻¹ ^ 1 * (nativePositionQuadraticContactSign β γ (fun _ => []) (fun _ => []) * FC) := by
    have hList : trim.contactAmplitudes (nativePositionTrimGeometryT T r hr) V =
        [(fun _ => [], FC)] := rfl
    unfold nativePositionContactAmplitude
    rw [hList, dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 1 γ from rfl)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [dite_eq_left trivial]
    rfl
  have hR (γ : Fin 2 → Bool × Bool) :
      nativeOrdinaryLabelledRetainedRead c L T a ((basis (irDim c L)).coord u)
        (nativePositionLocalWordLabels.colors 1 γ)
        (fun i => (nativePositionLocalWordLabels.directions 1 γ i).map ![(1,0),(0,1)]) 0 =
      nativeOrdinaryLabelledRetainedRead c L T a read γ (fun _ => []) (fun _ => 0) := rfl
  have hC : nativeCenteredRetainedRead c L T a read 2 β 0 =
      nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => 0) := by
    unfold nativeCenteredRetainedRead nativeOrdinaryLabelledRetainedRead
    simp only [nativeOrdinaryOccurrenceJet_nil]
    rfl
  refine (Fintype.sum_equiv (ι := NativePositionLocalLabel 1) (κ := Fin 2 → Bool × Bool)
    (Equiv.refl _) _
    (fun γ => (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c L T a read γ (fun _ => [])
      (fun _ => 0) * (ζ⁻¹ ^ 1 *
        (nativePositionQuadraticContactSign β γ (fun _ => []) (fun _ => []) * FC))))
    (fun γ => by rw [hAmp γ, hR γ]; rfl)).trans ?_
  change _ = ζ⁻¹ ^ (2/2) * ((T : ℂ)^2 * (nativeCenteredRetainedRead c L T a read 2 β 0 * FC))
  rw [hC, nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

end

section

variable (c L T : ℝ) (a : ℂ)

private theorem rawPhase_add_smul (L : ℝ) (k : ℤ × ℤ) (s t : ℝ) (v w : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L k (s • v + t • w) =
      (s : ℂ) * referenceDensityTorusRawFourierPhase L k v +
        (t : ℂ) * referenceDensityTorusRawFourierPhase L k w := by
  simp only [referenceDensityTorusRawFourierPhase, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-- A leading derivative of an occurrence jet is linear in its direction. -/
theorem nativeOrdinaryOccurrenceJet_cons_add_smul (β : Bool × Bool) (ds : List (ℝ × ℝ))
    (x : ℝ × ℝ) (s t : ℝ) (v w : ℝ × ℝ) :
    nativeOrdinaryOccurrenceJet c L T a β ((s • v + t • w) :: ds) x =
      (s : ℂ) • nativeOrdinaryOccurrenceJet c L T a β (v :: ds) x +
        (t : ℂ) • nativeOrdinaryOccurrenceJet c L T a β (w :: ds) x := by
  have hsign : (if β.2 then s • v + t • w else -(s • v + t • w)) =
      s • (if β.2 then v else -v) + t • (if β.2 then w else -w) := by
    split_ifs
    · rfl
    · rw [smul_neg, smul_neg, neg_add]
  unfold nativeOrdinaryOccurrenceJet
  simp only [List.map_cons, List.prod_cons, hsign, rawPhase_add_smul]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> module

/-- A leading derivative along the negated direction negates the jet. -/
theorem nativeOrdinaryOccurrenceJet_cons_neg (β : Bool × Bool) (ds : List (ℝ × ℝ))
    (x v : ℝ × ℝ) :
    nativeOrdinaryOccurrenceJet c L T a β ((-v) :: ds) x =
      (-1 : ℂ) • nativeOrdinaryOccurrenceJet c L T a β (v :: ds) x := by
  have h := nativeOrdinaryOccurrenceJet_cons_add_smul c L T a β ds x (-1) 0 v v
  simp only [neg_smul, one_smul, zero_smul, add_zero, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero] at h
  rw [h, neg_one_smul]

variable (read : Alg (irDim c L) →ₗ[ℂ] ℂ)

private theorem pairWord_eq (A B : Gen (irDim c L)) :
    ExteriorAlgebra.ιMulti ℂ 2 ![A, B] = ExteriorAlgebra.ι ℂ A * ExteriorAlgebra.ι ℂ B := by
  rw [ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ]

/-- The read of a two-field word with one derivative on the second field
is linear in the direction of that derivative. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_slope_linear (β : Fin 2 → Bool × Bool)
    (y : Fin 2 → ℝ × ℝ) (v : ℝ × ℝ) :
    nativeOrdinaryLabelledRetainedRead c L T a read β ![[], [v]] y =
      (v.1 : ℂ) * nativeOrdinaryLabelledRetainedRead c L T a read β ![[], [(1,0)]] y +
        (v.2 : ℂ) * nativeOrdinaryLabelledRetainedRead c L T a read β ![[], [(0,1)]] y := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  unfold nativeOrdinaryLabelledRetainedRead
  have h3 (D : List (ℝ × ℝ)) : (fun l : Fin 2 => nativeOrdinaryOccurrenceJet c L T a (β l)
      ((![[], D] : Fin 2 → List (ℝ × ℝ)) l) (y l)) =
      ![nativeOrdinaryOccurrenceJet c L T a (β 0) [] (y 0),
        nativeOrdinaryOccurrenceJet c L T a (β 1) D (y 1)] := by
    funext l
    fin_cases l <;> rfl
  rw [h3, h3, h3, pairWord_eq, pairWord_eq, pairWord_eq]
  conv_lhs => rw [hv, nativeOrdinaryOccurrenceJet_cons_add_smul]
  simp only [map_add, map_smul, mul_add, mul_smul_comm, smul_eq_mul]

/-- On a translation-invariant read, a derivative on the first field of a
bare pair at one point equals minus the derivative on the second field. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_moveDeriv (β : Fin 2 → Bool × Bool)
    (y v : ℝ × ℝ)
    (hShift : ∀ (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun l => w l + z) =
        nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) w) :
    nativeOrdinaryLabelledRetainedRead c L T a read β ![[v], []] (fun _ => y) =
      -nativeOrdinaryLabelledRetainedRead c L T a read β ![[], [v]] (fun _ => y) := by
  let Y : Fin 2 → Gen (irDim c L) := fun l => nativeOrdinaryOccurrenceJet c L T a (β l) [] y
  have h0 := nativeOrdinaryOccurrenceJet_word_hasDerivAt c L T a read Y 0 (β 0) [] y v 0
  have h1 := nativeOrdinaryOccurrenceJet_word_hasDerivAt c L T a read Y 1 (β 1) [] y (-v) 0
  dsimp only at h0 h1
  have hU (i : Fin 2) (D : List (ℝ × ℝ)) (x : ℝ × ℝ) :
      Function.update Y i (nativeOrdinaryOccurrenceJet c L T a (β i) D x) =
        fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
          (if l = i then D else []) (if l = i then x else y) := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [Function.update, hl, Y]
  have hEq : (fun s : ℝ => read (ExteriorAlgebra.ιMulti ℂ 2 (Function.update Y 0
      (nativeOrdinaryOccurrenceJet c L T a (β 0) [] (y + s • v))))) =
      (fun s : ℝ => read (ExteriorAlgebra.ιMulti ℂ 2 (Function.update Y 1
        (nativeOrdinaryOccurrenceJet c L T a (β 1) [] (y + s • -v))))) := by
    funext s
    rw [hU, hU]
    have hs := hShift (fun l => if l = 0 then y + s • v else y) (-(s • v))
    unfold nativeOrdinaryLabelledRetainedRead at hs
    have e1 : (fun l : Fin 2 => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((fun _ => ([] : List (ℝ × ℝ))) l) ((fun l => if l = 0 then y + s • v else y) l + -(s • v))) =
        fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (if l = 1 then [] else [])
          (if l = 1 then y + s • -v else y) := by
      funext l
      fin_cases l <;> simp [smul_neg]
    have e2 : (fun l : Fin 2 => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((fun _ => ([] : List (ℝ × ℝ))) l) ((fun l => if l = 0 then y + s • v else y) l)) =
        fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (if l = 0 then [] else [])
          (if l = 0 then y + s • v else y) := by
      funext l
      fin_cases l <;> simp
    rw [e1, e2] at hs
    exact hs.symm
  rw [hEq] at h0
  have hD := h0.unique h1
  rw [hU, hU] at hD
  simp only [zero_smul, add_zero, smul_neg, neg_zero] at hD
  unfold nativeOrdinaryLabelledRetainedRead
  have e3 : (fun l : Fin 2 => nativeOrdinaryOccurrenceJet c L T a (β l)
      ((![[v], []] : Fin 2 → List (ℝ × ℝ)) l) y) =
      fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (if l = 0 then [v] else [])
        (if l = 0 then y else y) := by
    funext l
    fin_cases l <;> rfl
  have e4 : (fun l : Fin 2 => nativeOrdinaryOccurrenceJet c L T a (β l)
      ((![[], [v]] : Fin 2 → List (ℝ × ℝ)) l) y) =
      Function.update Y 1 (nativeOrdinaryOccurrenceJet c L T a (β 1) [v] y) := by
    funext l
    fin_cases l <;> rfl
  rw [e3, hD, ← hU, nativeOrdinaryOccurrenceJet_cons_neg, AlternatingMap.map_update_smul, e4,
    map_smul, smul_eq_mul, neg_one_mul]

end

end TiltedIsing.Impl.Reference.Packet7R1
