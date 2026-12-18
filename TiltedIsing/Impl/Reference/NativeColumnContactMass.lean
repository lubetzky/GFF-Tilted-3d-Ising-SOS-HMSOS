-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactCharge
import all TiltedIsing.Impl.Reference.NativeColumnContactCharge
import Mathlib.Tactic

/-! # Corner read estimates for the contact mass of a centred column -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- After deleting the tested row, restrict a signed sum to the
non-contact labels if the read kills every other contact. -/
theorem nativePositionShellLabel_hasSum_noncontact
    {I C : Fin 2 → Type*} {labels : NativePositionWordLabels I} {m : Fin 2}
    {read : NativePositionShellLabel labels (C := C) m → ℂ} {z : ℂ} (b : C m)
    (h : HasSum (fun l : {l // l ≠ NativePositionShellLabel.contact b} => read l.val) z)
    (hzero : ∀ d : C m, d ≠ b → read (.contact d) = 0) :
    HasSum (fun l : {l : NativePositionShellLabel labels (C := C) m //
      ∀ d : C m, l ≠ .contact d} => read l.val) z := by
  let s : Set {l : NativePositionShellLabel labels (C := C) m // l ≠ .contact b} :=
    {l | ∀ d : C m, l.val ≠ .contact d}
  apply ((Equiv.subtypeSubtypeEquivSubtypeInter (· ≠ NativePositionShellLabel.contact b)
    (fun l => ∀ d : C m, l ≠ .contact d)).trans
    (Equiv.subtypeEquivRight fun l => ⟨And.right, fun hl => ⟨hl b, hl⟩⟩)).hasSum_iff.mp
  apply (hasSum_subtype_iff_of_support_subset (s := s) ?_).mpr h
  intro l hl d he
  apply hl
  change read l.val = 0
  rw [he]
  exact hzero d (fun hd => l.property (he.trans (congrArg NativePositionShellLabel.contact hd)))

/-- The squared chart and mode factors cancel between a corner
coefficient estimate and the engineering mass of a Dirac atom. -/
theorem nativeMarkedContact_atomMass_le_of_cornerRead
    {L T ρ η : ℝ} {a α : ℂ} {M : ℝ≥0∞}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (ha : a ≠ 0)
    (h : ‖α * (a⁻¹^2 * ((L : ℂ)/T)^2)‖ₑ ≤
      ENNReal.ofReal (2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2 * η) * M) :
    ENNReal.ofReal (ρ^2) * ‖α‖ₑ ≤ ENNReal.ofReal (2 * η) * M := by
  let f := (L/T)^2 * ‖a‖⁻¹^2
  have hf : 0 < f := by dsimp [f]; positivity
  have hfactor : ‖a⁻¹^2 * ((L : ℂ)/T)^2‖ₑ = ENNReal.ofReal f := by
    rw [← ofReal_norm]
    simp [f, norm_pow, norm_inv, abs_of_pos hL, abs_of_pos hT,
      mul_comm]
  rw [enorm_mul, hfactor, mul_comm ‖α‖ₑ] at h
  have hcoef : 2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2 * η = f * (2 * η / ρ^2) := by
    dsimp [f]
    ring
  rw [hcoef, ENNReal.ofReal_mul hf.le, mul_assoc] at h
  have hb := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hf)
    ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm (ENNReal.ofReal f)] using h)
  calc
    ENNReal.ofReal (ρ^2) * ‖α‖ₑ ≤
        ENNReal.ofReal (ρ^2) * (ENNReal.ofReal (2 * η / ρ^2) * M) :=
      mul_le_mul' le_rfl hb
    _ = ENNReal.ofReal (2 * η) * M := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp

/-- A neutral two-field probe sees only the ordered matching contact
and its reversal. This applies to common-mode mixed signs and to
opposite-mode equal signs. -/
theorem nativeNeutralPair_contactAtom_selector
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (v w : ℤˣ) (p q : Bool) (β : Fin 2 → Bool × Bool) (α : ℂ) :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
    let b := (decide (v = 1), !p)
    let d := (decide (w = 1), !q)
    i ≠ k →
    (∀ z, (∏ j ∈ ({i,k} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z j) = 1) →
    (if i < k then (1 : ℂ) else -1) *
      (basis _).coord {i,k} (nativeSuccessorPairedJetWord c L T a β (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α)) =
      (if p = q then 1 else -1) *
        ((if β 0 = b ∧ β 1 = d then (1 : ℂ) else 0) -
          (if β 1 = b ∧ β 0 = d then 1 else 0)) * (α * (a⁻¹^2 / (T : ℂ)^2)) := by
  intro i k b d hik hNeutral
  rw [nativeNeutralPair_contactAtom_coord c L T a i k hik hNeutral]
  dsimp only [i, k]
  simp only [nativeOccurrenceZero_matchesColor]
  let F := ((T : ℂ)^2)⁻¹ * a⁻¹
  change (T : ℂ)^2 *
    (((if β 0 = b then (if p then (1 : ℂ) else -1) * F else 0) *
      (if β 1 = d then (if q then (1 : ℂ) else -1) * F else 0) -
      (if β 0 = d then (if q then (1 : ℂ) else -1) * F else 0) *
      (if β 1 = b then (if p then (1 : ℂ) else -1) * F else 0)) * α) = _
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
  have he (r s : Fin 2) :
      (if β r = b then (if p then (1 : ℂ) else -1) * F else 0) *
        (if β s = d then (if q then (1 : ℂ) else -1) * F else 0) =
      if β r = b ∧ β s = d then (if p = q then 1 else -1) * F^2 else 0 := by
    by_cases hr : β r = b <;> by_cases hs : β s = d <;>
      cases p <;> cases q <;> simp [hr, hs, pow_two]
  rw [he, mul_comm (if β 0 = d then (if q then (1 : ℂ) else -1) * F else 0), he]
  dsimp only [F]
  split_ifs <;> field_simp [hT] <;> ring

/-- A different strictly ordered pair cannot match a probe in either
orientation. -/
theorem nativePositionLocalPair_ne_matches_of_lt
    {β γ : Fin 2 → Bool × Bool}
    (hβ : nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1))
    (hγ : nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1))
    (hne : γ ≠ β) :
    ¬ (γ 0 = β 0 ∧ γ 1 = β 1) ∧ ¬ (γ 1 = β 0 ∧ γ 0 = β 1) := by
  constructor
  · rintro ⟨h₀, h₁⟩
    apply hne
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁] at hγ
    exact (not_lt_of_ge hβ.le) hγ

end TiltedIsing.Impl.Reference.Packet7R1
