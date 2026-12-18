-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOnsite
import Mathlib.Tactic

/-!
# Canonical local jet words

§5.4.1 [`sec:infrared-scales`]. The slope coefficient on a white
jet leg is `+i v`: its multiplier under the source's white phase
`exp(-i q·x)` is `-i q`, giving symbol `v q`. The readout remains the
momentum derivative of that symbol. This fixes the sign in the localization, without changing the readout.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Undifferentiated field label. -/
@[expose] def JetMultiIndex.zero : JetMultiIndex := ⟨0, by simp⟩

/-- One coordinate derivative. -/
@[expose] def JetMultiIndex.unit (a : Fin 2) : JetMultiIndex :=
  ⟨fun b => if b = a then 1 else 0, by fin_cases a <;> decide⟩

/-- Source label of the black field with Fermi index ω. -/
@[expose] def jetBlackLabel (ω : Fin 2) : Fin 4 := ⟨2 * ω.val, by omega⟩

/-- Source label of the white field with Fermi index ω. -/
@[expose] def jetWhiteLabel (ω : Fin 2) : Fin 4 := ⟨2 * ω.val + 1, by omega⟩

/-- Canonical quadratic word with all derivatives on the white leg. -/
@[expose] def jetQuadraticWord (ω : Fin 2) (m : JetMultiIndex) : Fin 2 → JetLeg :=
  ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω, m)]

/-- Canonical quartic word, in source pair order. -/
@[expose] def jetQuarticWord : Fin 4 → JetLeg := fun i => (i, JetMultiIndex.zero)

/-- The two colors in a quadratic word are distinct, regardless of jets. -/
theorem jetQuadraticWord_injective (ω : Fin 2) (m : JetMultiIndex) :
    Function.Injective (jetQuadraticWord ω m) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have he := congrArg (fun a : JetLeg => a.1.val) h
    simp [jetQuadraticWord, jetBlackLabel, jetWhiteLabel] at he

/-- The four local quartic field labels are distinct. -/
theorem jetQuarticWord_injective : Function.Injective jetQuarticWord := by
  intro i j h
  exact congrArg Prod.fst h

/-- Local quadratic words are balanced. -/
theorem jetQuadraticWord_balanced (ω : Fin 2) (m : JetMultiIndex) :
    InfraredBalancedLabels (fun i => (jetQuadraticWord ω m i).1) := by
  fin_cases ω <;> norm_num [InfraredBalancedLabels, jetQuadraticWord,
    jetBlackLabel, jetWhiteLabel, Fin.univ_succ, Finset.filter_insert,
    Finset.filter_singleton]

/-- The quartic word is balanced. -/
theorem jetQuarticWord_balanced : InfraredBalancedLabels (fun i => (jetQuarticWord i).1) := by
  norm_num [InfraredBalancedLabels, jetQuarticWord, Fin.univ_succ, Finset.filter_insert,
    Finset.filter_singleton]

/-- The same-flavor quadratic has trivial Fermi character. -/
theorem jetQuadraticWord_momentum (p : Fin 2 → ℝ × ℝ) (ω : Fin 2) (m : JetMultiIndex) :
    jetWordMomentum p (jetQuadraticWord ω m) = 0 := by
  fin_cases ω <;> simp [jetWordMomentum, jetQuadraticWord, jetBlackLabel, jetWhiteLabel,
    infraredSignedMomentum, infraredLabelFlavor]

/-- The pair-ordered quartic has trivial Fermi character. -/
theorem jetQuarticWord_momentum (p : Fin 2 → ℝ × ℝ) :
    jetWordMomentum p jetQuarticWord = 0 := by
  simp only [jetWordMomentum, Fin.sum_univ_four, jetQuarticWord]
  simp [infraredSignedMomentum, infraredLabelFlavor]
  <;> abel

/-- The actual quadratic local endpoint, with all permutations included. -/
@[expose] noncomputable def jetLocalQuadratic (p : Fin 2 → ℝ × ℝ)
    (ω : Fin 2) (m : JetMultiIndex) (c : ℂ) : JetKernel p :=
  JetKernel.onsite p 2 (by decide) (by decide) (jetQuadraticWord ω m)
    (jetQuadraticWord_balanced ω m) (jetQuadraticWord_momentum p ω m) c

/-- The actual quartic endpoint, with all permutations included. -/
@[expose] noncomputable def jetLocalQuartic (p : Fin 2 → ℝ × ℝ) (c : ℂ) : JetKernel p :=
  JetKernel.onsite p 4 (by decide) (by decide) jetQuarticWord
    jetQuarticWord_balanced (jetQuarticWord_momentum p) c

/-- The ordered on-site quadratic coefficient is exactly c. -/
theorem jetLocalQuadratic_canonical (p : Fin 2 → ℝ × ℝ)
    (ω : Fin 2) (m : JetMultiIndex) (c : ℂ) (z : ℤ × ℤ) :
    (jetLocalQuadratic p ω m c).value 2 (jetQuadraticWord ω m) (fun _ => z) = c := by
  rw [jetLocalQuadratic, JetKernel.onsite_value]
  simp [jetWordDelta_self _ (jetQuadraticWord_injective ω m), mul_one]

/-- The ordered on-site quartic coefficient is exactly λ. -/
theorem jetLocalQuartic_canonical (p : Fin 2 → ℝ × ℝ) (c : ℂ) (z : ℤ × ℤ) :
    (jetLocalQuartic p c).value 4 jetQuarticWord (fun _ => z) = c := by
  rw [jetLocalQuartic, JetKernel.onsite_value]
  simp [jetWordDelta_self _ jetQuarticWord_injective, mul_one]

end TiltedIsing.Impl.RG
