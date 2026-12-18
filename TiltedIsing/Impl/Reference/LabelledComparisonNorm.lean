-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic

/-! # Real-valued comparison norm on the finite-mass additive carrier -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The comparison extends to all filter indices (T), including the
nonpositive periods outside the positive-period limit. -/
@[expose] noncomputable def nativeJetFamilyMassAt {I : Type*} {m : ℕ} (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  if h : 0 < r*T then
    letI : Fact (0 < r*T) := ⟨h⟩
    nativeJetFamilyMass f T κ ρ s r dirs U
  else 0

/-- Signed families of finite mass at the chosen period and radii.
Subtraction takes place termwise at common occurrence labels. -/
@[expose] noncomputable def nativeJetFiniteFamilies {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2)) :
    AddSubgroup (∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) where
  carrier := {U | nativeJetFamilyMassAt f T κ ρ s r dirs U < ⊤}
  zero_mem' := by
    change nativeJetFamilyMassAt f T κ ρ s r dirs 0 < ⊤
    unfold nativeJetFamilyMassAt
    split <;> simp [nativeJetFamilyMass, nativeJetMass]
  add_mem' := by
    intro U V hU hV
    change nativeJetFamilyMassAt f T κ ρ s r dirs U < ⊤ at hU
    change nativeJetFamilyMassAt f T κ ρ s r dirs V < ⊤ at hV
    change nativeJetFamilyMassAt f T κ ρ s r dirs (U+V) < ⊤
    by_cases h : 0 < r*T
    · simp only [nativeJetFamilyMassAt, dite_eq_left h] at hU hV ⊢
      have : Fact (0 < r*T) := ⟨h⟩
      have hsum := nativeJetFamilyMass_sub_le f T κ ρ s r dirs U 0 (-V)
      simp only [Pi.zero_apply, Pi.neg_apply, sub_neg_eq_add, sub_zero, zero_add]
        at hsum
      exact hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hU,hV⟩)
    · simp [nativeJetFamilyMassAt, h]
  neg_mem' := by
    intro U hU
    change nativeJetFamilyMassAt f T κ ρ s r dirs U < ⊤ at hU
    change nativeJetFamilyMassAt f T κ ρ s r dirs (-U) < ⊤
    simpa only [nativeJetFamilyMassAt, nativeJetFamilyMass, nativeJetMass,
      Pi.neg_apply, VectorMeasure.variation_neg] using hU

/-- Real conversion is taken on the finite-mass carrier.
For positive periods this gives the norm parameter of the native-to-sampled
comparison, for ordinary coefficients and for coefficients linear in a source. -/
@[expose] noncomputable def nativeJetFamilyRealNorm {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : nativeJetFiniteFamilies m f T κ ρ s r dirs) : ℝ :=
  (nativeJetFamilyMassAt f T κ ρ s r dirs U.val).toReal

/-- The real norm recovers the original mass whenever the period is positive. -/
theorem ofReal_nativeJetFamilyRealNorm {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : nativeJetFiniteFamilies m f T κ ρ s r dirs) :
    ENNReal.ofReal (nativeJetFamilyRealNorm m f T κ ρ s r dirs U) =
      nativeJetFamilyMass f T κ ρ s r dirs U.val := by
  have h : nativeJetFamilyMassAt f T κ ρ s r dirs U.val < ⊤ := U.property
  unfold nativeJetFamilyRealNorm
  rw [ENNReal.ofReal_toReal h.ne]
  exact dite_eq_left Fact.out

/-- Differences in the real-valued comparison retain the coefficient
triangle inequality. -/
theorem nativeJetFamilyRealNorm_sub_le {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U V W : nativeJetFiniteFamilies m f T κ ρ s r dirs) :
    let N := nativeJetFamilyRealNorm m f T κ ρ s r dirs
    N (U-W) ≤ N (U-V) + N (V-W) := by
  intro N
  by_cases h : 0 < r*T
  · have : Fact (0 < r*T) := ⟨h⟩
    have hUV : 0 ≤ N (U-V) := ENNReal.toReal_nonneg
    have hVW : 0 ≤ N (V-W) := ENNReal.toReal_nonneg
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hUV hVW)).mp
    rw [ENNReal.ofReal_add hUV hVW]
    simp only [N, ofReal_nativeJetFamilyRealNorm]
    exact nativeJetFamilyMass_sub_le f T κ ρ s r dirs U.val V.val W.val
  · simp [N, nativeJetFamilyRealNorm, nativeJetFamilyMassAt, h]

end TiltedIsing.Impl.Reference.Packet7R1
