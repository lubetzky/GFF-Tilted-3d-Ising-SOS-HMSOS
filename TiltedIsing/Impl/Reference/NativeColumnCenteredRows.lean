-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactMass
import Mathlib.Tactic

/-! # Centring the actual torus shell on its contact index -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Subtract the outgoing local read at the active contact, in the units of
its coincidence atom. The ordinary kinetic subtraction remains in sector zero. -/
@[expose] noncomputable def nativePositionColumnContactSubtraction
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    (x : Alg (irDim (packet7InitialRadius D) L)) :
    ∀ m, NativePositionLocalLabel m → ℂ := by
  classical
  exact Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ)
    (nativePositionKineticContacts D g (j+1) 0)
    (fun _ b => if b = nativePositionLocalPairColors (decide (w = 1)) then
      nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
        nativeSourceUnitAtomAmplitude D g (j+1)
      else 0)

/-- The centred outgoing representative uses the same label space as the
transfer representative. Only the active Dirac amplitude is changed. -/
@[expose] noncomputable def nativePositionColumnRowsT
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels) :=
  nativePositionShellRowsT_of_kineticContacts labels D g j L U
    (nativePositionColumnContactSubtraction D g w j L x)

/-- The marked local row of the centred shell is the coincidence atom
of the signed Taylor amplitude minus the active subtraction. -/
theorem nativePositionColumnRowsT_contact
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L))
    (b : NativePositionLocalLabel 1) :
    let T := packet7InitialRadius D / 2 * L
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
    nativePositionColumnRowsT labels D g w j L U x 1 (.contact b) =
      VectorMeasure.dirac 0 (α - nativePositionColumnContactSubtraction D g w j L x 1 b) := rfl

/-- The centred representative agrees with the transfer away from
the active contact. -/
theorem nativePositionColumnRowsT_eq_of_ne_active
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L))
    (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
    (hl : l ≠ .contact (nativePositionLocalPairColors (decide (w = 1)))) :
    nativePositionColumnRowsT labels D g w j L U x 1 l =
      nativePositionShellRowsT_withContacts labels D g j L U 1 l := by
  classical
  cases l with
  | carry i b => rfl
  | wick r p K hK b => rfl
  | contact b =>
    have hb : b ≠ nativePositionLocalPairColors (decide (w = 1)) :=
      fun h => hl (congrArg NativePositionShellLabel.contact h)
    rw [nativePositionColumnRowsT_contact]
    have hz : nativePositionColumnContactSubtraction D g w j L x 1 b = 0 := by
      exact if_neg hb
    rw [hz]
    rfl

/-- The indexed centred rows read exactly the native remainder on the
outgoing mask. -/
theorem nativePositionColumnRowsT_hasSum_of_transferReads
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let W (rows : NativePositionWords new)
        (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
    let Q := nativeReceivingLowModeProjection c L (j+1)
    ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), (∀ Z, read (Q Z) = read Z) →
    HasSum (fun l => read (W (nativePositionShellRowsT_withContacts labels D g j L U) l))
      (read (Q (nativeReceivingTransfer D g L j x))) →
    HasSum (fun l => read (W (nativePositionColumnRowsT labels D g w j L U x) l))
      (read (Q (nativeReceivingRemainder D g w L j x))) := by
  classical
  intro c T a new W Q read hread hsum
  let β : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  let l₀ : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 := .contact β
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 β
  let r := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
    nativeSourceUnitAtomAmplitude D g (j+1)
  let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L T a β (fun _ => [])
    (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
  have h₀ : W (nativePositionShellRowsT_withContacts labels D g j L U) l₀ = atom α := by
    change atom (α - 0) = _
    rw [sub_zero]
  have h₁ : W (nativePositionColumnRowsT labels D g w j L U x) l₀ = atom (α - r) := by
    have hr : nativePositionColumnContactSubtraction D g w j L x 1 β = r := if_pos rfl
    dsimp only [W, l₀]
    rw [nativePositionColumnRowsT_contact labels D g w j L U x β, hr]
    rfl
  have h := nativeSeedTrim_hasSum_of_transferReads D g w hL j
    (W (nativePositionShellRowsT_withContacts labels D g j L U)) x l₀ α h₀ read hread hsum
  let singleton : Unit ≃ {l // ¬ l ≠ l₀} :=
    ⟨fun _ => ⟨l₀, not_not.mpr rfl⟩, fun _ => (), fun u => Subsingleton.elim _ u,
      fun l => Subtype.ext (not_not.mp l.property).symm⟩
  let E : {l // l ≠ l₀} ⊕ Unit ≃ NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 :=
    (Equiv.sumCongr (Equiv.refl _) singleton).trans (Equiv.sumCompl (fun l => l ≠ l₀))
  apply E.hasSum_iff.mp
  convert h using 1
  funext b
  cases b with
  | inl l =>
    dsimp only [Function.comp_apply, Sum.elim_inl]
    change read (W (nativePositionColumnRowsT labels D g w j L U x) l.val) =
      read (W (nativePositionShellRowsT_withContacts labels D g j L U) l.val)
    dsimp only [W]
    rw [nativePositionColumnRowsT_eq_of_ne_active labels D g w j L U x l.val l.property]
  | inr u =>
    have hl : E (.inr u) = l₀ := Equiv.sumCompl_apply_inr (singleton u)
    change read (W (nativePositionColumnRowsT labels D g w j L U x) (E (.inr u))) = _
    rw [hl, h₁] <;> rfl

/-- Averaging a vanishing total contact read over the corners preserves
the per-corner bound on the irrelevant-row error. -/
theorem nativeMarkedContact_atomMass_le_of_zero_sum_cornerReads
    {ι : Type*} (corners : Finset ι) (hne : corners.Nonempty)
    {L T ρ η : ℝ} {a α : ℂ} {M : ℝ≥0∞}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (ha : a ≠ 0)
    (read : ι → ℂ) (hzero : ∑ i ∈ corners, read i = 0)
    (h : ∀ i ∈ corners, ‖read i - α * (a⁻¹^2 * ((L : ℂ)/T)^2)‖ₑ ≤
      ENNReal.ofReal (2*(L/T)^2*‖a‖⁻¹^2/ρ^2*η) * M) :
    ENNReal.ofReal (ρ^2) * ‖α‖ₑ ≤ ENNReal.ofReal (2 * η) * M := by
  apply nativeMarkedContact_atomMass_le_of_cornerRead hL hT hρ ha
  let x := α * (a⁻¹^2 * ((L : ℂ)/T)^2)
  let B := ENNReal.ofReal (2*(L/T)^2*‖a‖⁻¹^2/ρ^2*η) * M
  have hsum : ∑ i ∈ corners, (read i - x) = -(corners.card : ℂ) * x := by
    rw [Finset.sum_sub_distrib, hzero, Finset.sum_const, nsmul_eq_mul, zero_sub, neg_mul]
  have hbound : ‖(-(corners.card : ℂ)) * x‖ₑ ≤ (corners.card : ℝ≥0∞) * B := by
    rw [← hsum]
    exact (enorm_sum_le _ _).trans
      ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hcard : ‖(-(corners.card : ℂ))‖ₑ = (corners.card : ℝ≥0∞) := by
    rw [← ofReal_norm, norm_neg, Complex.norm_natCast, ENNReal.ofReal_natCast]
  rw [enorm_mul, hcard] at hbound
  have hne' : (corners.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  exact (ENNReal.mul_le_mul_iff_right hne' (by simp)).mp
    (by simpa only [mul_comm (corners.card : ℝ≥0∞)] using hbound)

end TiltedIsing.Impl.Reference.Packet7R1
