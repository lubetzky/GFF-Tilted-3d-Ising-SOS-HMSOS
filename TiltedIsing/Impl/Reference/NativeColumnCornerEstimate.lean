-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import Mathlib.Tactic

/-! # The irrelevant-row error in a marked contact read -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The coefficient of a strictly ordered marked contact, read at two
neutral corner modes. The sign compensates the two field conventions. -/
@[expose] noncomputable def nativeNeutralCornerContactRead (c L : ℝ)
    (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (v w : ℤˣ) (p q : Bool) : Alg (irDim c L) →ₗ[ℂ] ℂ :=
  let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
  let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
  (((if p = q then 1 else -1) * (if i < k then 1 else -1)) * (L : ℂ)^2) •
    (basis _).coord {i,k}

/-- The normalized corner read extracts the matching atom with the
orientation of its two colours. -/
theorem nativeNeutralCornerContactRead_atom
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (v w : ℤˣ) (p q : Bool) (γ : Fin 2 → Bool × Bool) (α : ℂ) :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
    let β : Fin 2 → Bool × Bool := ![(decide (v = 1), !p), (decide (w = 1), !q)]
    i ≠ k →
    (∀ z, (∏ l ∈ ({i,k} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z l) = 1) →
    nativeNeutralCornerContactRead c L n m hn hm v w p q
      (nativeSuccessorPairedJetWord c L T a γ (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α)) =
      ((if γ 0 = β 0 ∧ γ 1 = β 1 then (1 : ℂ) else 0) -
        (if γ 1 = β 0 ∧ γ 0 = β 1 then 1 else 0)) *
        (α * (a⁻¹^2 * ((L : ℂ)/T)^2)) := by
  intro i k β hik hneutral
  let e : ℂ := (if p = q then 1 else -1) * (if i < k then 1 else -1)
  simp only [nativeNeutralCornerContactRead, LinearMap.smul_apply, smul_eq_mul]
  let z := (basis (irDim c L)).coord {i,k}
    (nativeSuccessorPairedJetWord c L T a γ (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α))
  let select : ℂ := (if γ 0 = β 0 ∧ γ 1 = β 1 then 1 else 0) -
    (if γ 1 = β 0 ∧ γ 0 = β 1 then 1 else 0)
  let sign : ℂ := if p = q then 1 else -1
  have hh : (if i < k then (1 : ℂ) else -1) * z =
      sign * select * (α * (a⁻¹^2 / (T : ℂ)^2)) :=
    nativeNeutralPair_contactAtom_selector c L T a n m hn hm v w p q γ α hik hneutral
  rw [mul_assoc]
  change e * ((L : ℂ)^2 * z) = select * (α * (a⁻¹^2 * ((L : ℂ)/T)^2))
  calc
    _ = (L : ℂ)^2 * sign * ((if i < k then (1 : ℂ) else -1) * z) := by
      change (sign * (if i < k then (1 : ℂ) else -1)) * ((L : ℂ)^2 * z) = _
      ring
    _ = _ := by
      rw [hh, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      dsimp only [sign]
      split_ifs <;> ring

/-- After subtracting the matching Dirac contact, the neutral corner
read of a signed shell sum costs one relative momentum power. The
amplitudes of reversed or repeated pairs are zero. The statement also
applies after changing the active contact by the centering subtraction. -/
theorem nativeNeutralCornerContactRead_error_le_of_rows
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hm₁ : m.1 = -1 ∨ m.1 = 0) (hm₂ : m.2 = -1 ∨ m.2 = 0)
    (v w : ℤˣ) (p q : Bool)
    (Tm κ ρ s r η : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hη : η ≤ 1) (hπ : Real.pi / T ≤ η*s) :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
    let β : NativePositionLocalLabel 1 := ![(decide (v = 1), !p), (decide (w = 1), !q)]
    i ≠ k →
    (∀ z, (∏ l ∈ ({i,k} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z l) = 1) →
    nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1) →
    ∀ (U : NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels))
      [∀ l, IsFiniteMeasure (U 1 l).variation] (α : NativePositionLocalLabel 1 → ℂ),
    (∀ γ, U 1 (.contact γ) = VectorMeasure.dirac 0 (α γ)) →
    (∀ γ, ¬ nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1) → α γ = 0) →
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (U 1 l)
    let read := nativeNeutralCornerContactRead c L n m hn hm v w p q
    ∀ Y, HasSum (fun l => read (word l)) (read Y) →
    ‖read Y - α β * (a⁻¹^2 * ((L : ℂ)/T)^2)‖ₑ ≤
      ENNReal.ofReal (2*(L/T)^2*‖a‖⁻¹^2/ρ^2*η) *
        nativeJetFamilyMass
          (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
            ∀ d : NativePositionLocalLabel 1, l ≠ .contact d} => new.degree 1 l.val)
          Tm κ ρ s r (fun l => new.directions 1 l.val) (fun l => U 1 l.val) := by
  classical
  intro i k β hik hneutral hβ U hfinite α hU hzero new word read Y hY
  let e : ℂ := (if p = q then 1 else -1) * (if i < k then 1 else -1)
  have he : ‖e‖ₑ = 1 := by dsimp [e]; split_ifs <;> simp
  have he' : e * e = 1 := by dsimp [e]; split_ifs <;> norm_num
  have hread (Z : Alg (irDim c L)) : read Z = e * ((L : ℂ)^2 * (basis _).coord {i,k} Z) := by
    simp only [read, nativeNeutralCornerContactRead, LinearMap.smul_apply, smul_eq_mul]
    exact mul_assoc _ _ _
  have hatom (γ : NativePositionLocalLabel 1) :
      read (word (.contact γ)) =
        ((if γ 0 = β 0 ∧ γ 1 = β 1 then (1 : ℂ) else 0) -
          (if γ 1 = β 0 ∧ γ 0 = β 1 then 1 else 0)) *
          (α γ * (a⁻¹^2 * ((L : ℂ)/T)^2)) := by
    have hw : word (.contact γ) = nativeSuccessorPairedJetWord c L T a γ (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (α γ)) := by
      dsimp only [word]
      rw [hU γ]
      rfl
    rw [hw]
    exact nativeNeutralCornerContactRead_atom c L T a n m hn hm v w p q γ (α γ) hik hneutral
  have hβne : β 0 ≠ β 1 := fun h => (ne_of_lt hβ) (congrArg nativePositionLocalColorIndex h)
  have htested : read (word (.contact β)) = α β * (a⁻¹^2 * ((L : ℂ)/T)^2) := by
    rw [hatom, if_pos ⟨rfl, rfl⟩, if_neg (fun h => hβne h.2), sub_zero, one_mul]
  have hother (γ : NativePositionLocalLabel 1) (hγ : γ ≠ β) : read (word (.contact γ)) = 0 := by
    rw [hatom]
    by_cases hlt : nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1)
    · obtain ⟨h₁, h₂⟩ := nativePositionLocalPair_ne_matches_of_lt hβ hlt hγ
      rw [if_neg h₁, if_neg h₂, sub_self, zero_mul]
    · rw [hzero γ hlt, zero_mul, mul_zero]
  let Noncontact := {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
    ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}
  let error := read Y - α β * (a⁻¹^2 * ((L : ℂ)/T)^2)
  have hsum : HasSum (fun l : Noncontact => read (word l.val)) error := by
    dsimp only [error]
    rw [← htested]
    exact nativePositionShellLabel_hasSum_noncontact
      (C := NativePositionLocalLabel) (labels := labels) (m := 1)
      (read := fun l => read (word l)) β (hasSum_subtype_ne hY (.contact β)) hother
  have hscaled : HasSum (fun l : Noncontact => (L : ℂ)^2 * (basis _).coord {i,k} (word l.val))
      (e * error) := by
    refine (hsum.mul_left e).congr_fun fun l => ?_
    rw [hread, ← mul_assoc e e, he', one_mul]
  have hbound := nativeNeutralCornerPair_hasSum_enorm_le_irrelevantMass c L T a n m hn hm
    hn₁ hn₂ hm₁ hm₂ v w p q (I := Noncontact)
    (fun l => new.degree 1 l.val) (fun l => new.colors 1 l.val)
    (fun l => new.directions 1 l.val) (fun l => U 1 l.val) Tm κ ρ s r η hκ hρ hs hη hπ
    (fun l => nativePositionShellLabel_irrelevant_of_not_contact labels nativePositionLocalWordLabels
      1 l.val l.property) hik hneutral hscaled
  simpa only [enorm_mul, he, one_mul] using hbound

/-- The corner probe only uses the two modes in its coefficient. -/
theorem nativeNeutralCornerContactRead_lowModeProjection
    (c L : ℝ) (j : ℕ) (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (v w : ℤˣ) (p q : Bool)
    (hmeshN : planeNorm (adaptedMode L n) ≤ c / 2^j)
    (hmeshM : planeNorm (adaptedMode L m) ≤ c / 2^j) (Y : Alg (irDim c L)) :
    nativeNeutralCornerContactRead c L n m hn hm v w p q
      (nativeReceivingLowModeProjection c L j Y) =
    nativeNeutralCornerContactRead c L n m hn hm v w p q Y := by
  let e := irEquiv c L (⟨n, hn⟩, v)
  let f := irEquiv c L (⟨m, hm⟩, w)
  have he : e ∈ lowShellModes c L j := by simpa [e, lowShellModes] using hmeshN
  have hf : f ∈ lowShellModes c L j := by simpa [f, lowShellModes] using hmeshM
  simp only [nativeNeutralCornerContactRead, LinearMap.smul_apply, smul_eq_mul,
    nativeReceivingLowModeProjection_eq, Module.Basis.coord_apply, repr_torus]
  rw [Finset.prod_eq_one, one_mul]
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · rw [blockMode_phi, ite_eq_left he]
  · rw [Finset.mem_singleton.mp hl, blockMode_phi, ite_eq_left hf]

/-- Charge annihilates the corner coefficient of every pair of distinct
chiralities, including the same-sign pairs. -/
theorem nativeNeutralCornerContactRead_eq_zero_of_charge
    {c L : ℝ} (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    {v w : ℤˣ} (hvw : v ≠ w) (p q : Bool) {Y : Alg (irDim c L)}
    (hY : nativeChargeMap c L Y = Y) :
    nativeNeutralCornerContactRead c L n m hn hm v w p q Y = 0 := by
  let e : IRPair c L := (⟨n, hn⟩, v)
  let f : IRPair c L := (⟨m, hm⟩, w)
  have h : (basis _).repr Y {phiIdx (irEquiv c L e) p, phiIdx (irEquiv c L f) q} = 0 := by
    cases p <;> cases q
    · exact repr_sameSignMixedPair_eq_zero_of_nativeChargeMap_eq hY e f hvw false
    · exact repr_mixedPair_eq_zero_of_nativeChargeMap_eq hY e f hvw
    · rw [Finset.pair_comm]
      exact repr_mixedPair_eq_zero_of_nativeChargeMap_eq hY f e hvw.symm
    · exact repr_sameSignMixedPair_eq_zero_of_nativeChargeMap_eq hY e f hvw true
  simp only [nativeNeutralCornerContactRead, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, ← show e = (⟨n, hn⟩, v) from rfl,
    ← show f = (⟨m, hm⟩, w) from rfl, h, mul_zero]

/-- In a diagonal mixed-sign pair the native corner read is precisely
the two-point kernel. -/
theorem nativeNeutralCornerContactRead_diagonal
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ) (Y : Alg (irDim c L)) :
    nativeNeutralCornerContactRead c L n n hn hn w w false true Y = twoPointKernel c L Y n w := by
  rw [← nativeMarkedContactModeRead_diagonal c L n hn w Y]
  have hw : ¬ (w = -1 ∧ w = 1) := by
    rintro ⟨h, h'⟩
    exact (show (-1 : ℤˣ) ≠ 1 by decide) (h.symm.trans h')
  simp [nativeNeutralCornerContactRead, nativeMarkedContactModeRead, hw, mul_comm]

end TiltedIsing.Impl.Reference.Packet7R1
