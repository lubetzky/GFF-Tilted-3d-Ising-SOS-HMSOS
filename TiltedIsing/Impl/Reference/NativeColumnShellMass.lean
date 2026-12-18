-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactBudget
public import TiltedIsing.Impl.Reference.NativeColumnShellBudget
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Centred torus shell mass from the actual masked transfer reads -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The active lowest-mode coefficient vanishes after the exact
outgoing unit subtraction. -/
theorem nativeReceivingRemainder_twoPointKernel_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hd : nativeDivisor D g (j+1) ≠ 0) (x : Alg (irDim (packet7InitialRadius D) L)) :
    twoPointKernel (packet7InitialRadius D) L (nativeReceivingRemainder D g w L j x) (0,0) w = 0 := by
  let read := nativeOutgoingProbe D g w L (j+1)
  have hread : read (nativeReceivingRemainder D g w L j x) = 0 := by
    simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, map_sub, map_smul, smul_eq_mul,
      ← show read = nativeOutgoingProbe D g w L (j+1) from rfl]
    rw [show read (nativeSourceUnit D g w L (j+1)) = 1 from nativeOutgoingProbe_unit w hL hn _ hd,
      mul_one, sub_self]
  dsimp only [read, nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul,
    nativeSourceProbe_eq_twoPointKernel] at hread
  simpa only [nativeSourceProbe_eq_twoPointKernel] using
    (mul_eq_zero.mp hread).resolve_left (inv_ne_zero hd)

/-- The full marked mass of the actual centred outgoing torus rows costs
at most `(1 + 12η)` times their carry and Wick row mass. -/
theorem nativePositionColumnRowsT_mass_le_of_transferReads
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ η : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hη : η ≤ 1)
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L))
    [∀ l, IsFiniteMeasure (nativePositionColumnRowsT labels D g w j L U x 1 l).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹/2
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    let Y := nativeReceivingRemainder D g w L j x
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let corners : Finset (ℤ × ℤ) := {(0,0), (-1,0), (0,-1), (-1,-1)}
    (∀ n ∈ corners, n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
    Real.pi / T ≤ η*R →
    nativeDivisor D g (j+1) ≠ 0 →
    nativeChargeMap c L Y = Y →
    packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
        (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
        (read (Q (nativeReceivingTransfer D g L j x)))) →
    let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeJetMass T κ ρ R R (new.directions 1 l) (rows 1 l)
    (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * η)) *
      (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
        ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, mass l.val) := by
  classical
  intro c T R a new rows Y Q corners hmodes hπ hd hcharge hturn hrep mass
  have hc := packet7InitialRadius_pos D
  have hR : 0 < R := by dsimp [R]; positivity
  have ha : a ≠ 0 := by
    have hdisc := (packet7C3Parameters D).sqrtDisc_pos
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by dsimp [c]; positivity)).ne')
  let α (b : NativePositionLocalLabel 1) :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b -
      nativePositionColumnContactSubtraction D g w j L x 1 b
  have hU (b : NativePositionLocalLabel 1) : rows 1 (.contact b) = VectorMeasure.dirac 0 (α b) :=
    nativePositionColumnRowsT_contact labels D g w j L U x b
  have hα (b : NativePositionLocalLabel 1)
      (hb : ¬ nativePositionLocalColorIndex (b 0) < nativePositionLocalColorIndex (b 1)) :
      α b = 0 := by
    have hβ : b ≠ nativePositionLocalPairColors (decide (w = 1)) := by
      intro he
      apply hb
      rw [he]
      cases decide (w = 1) <;> decide
    have hsub : nativePositionColumnContactSubtraction D g w j L x 1 b = 0 := ite_eq_right hβ
    dsimp only [α]
    rw [hsub, sub_zero]
    exact nativePositionShellTaylorContacts_marked_eq_zero_of_not_strict labels
      (nativePositionShellGeometryT D g j L) _ _ _ U b hb
  have hmass (b : NativePositionLocalLabel 1) :
      mass (.contact b) = ENNReal.ofReal (ρ^2) * ‖α b‖ₑ := by
    dsimp only [mass]
    rw [hU b]
    exact nativeJetMass_markedPairAtom T κ ρ R R hR (α b)
  have hn₀ : ((0,0) : ℤ × ℤ) ∈ corners := by simp [corners]
  have hcenter := nativeReceivingRemainder_twoPointKernel_zero D g w j L hL
    (hmodes _ hn₀).1 hd x
  refine nativePositionShellLabel_tsum_le_of_contactMass labels mass η _
    le_rfl (fun b hb => by rw [hmass b, hα b hb, enorm_zero, mul_zero]) ?_
  intro b hb
  rw [hmass b]
  exact nativeMarkedContact_atomMass_le_of_centeredRows labels c L T hc hL a ha
    (j+1) w Y T κ ρ R R η hκ hρ hR hη hπ rows α hU hα hcharge hturn hcenter hmodes
    (fun read hread => nativePositionColumnRowsT_hasSum_of_transferReads labels D g w j L hL
      U x read hread (hrep read hread)) b hb

/-- A non-irrelevant outgoing marked row of the centred shell is
a coincidence atom. This property re-enters the next carry estimate. -/
theorem nativePositionColumnRowsT_dirac_of_relevant
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L))
    (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
    (hl : ¬ NativePositionIrrelevantLabel
      (nativePositionShellWordLabels labels nativePositionLocalWordLabels) 1 l) :
    ∃ γ, nativePositionColumnRowsT labels D g w j L U x 1 l = VectorMeasure.dirac 0 γ := by
  classical
  by_cases h : ∃ b : NativePositionLocalLabel 1, l = .contact b
  · obtain ⟨b, rfl⟩ := h
    exact ⟨_, nativePositionColumnRowsT_contact labels D g w j L U x b⟩
  · exact (hl (nativePositionShellLabel_irrelevant_of_not_contact labels nativePositionLocalWordLabels
      1 l (fun b hb => h ⟨b, hb⟩))).elim

/-- Once the carry and Wick mass is finite, every marked outgoing
measure has finite variation. Local rows are finite coincidence atoms. -/
theorem nativePositionColumnRowsT_variation_finite_of_noncontactMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ b : NativePositionLocalLabel 1, l ≠ .contact b},
      nativeJetMass T κ ρ R R (new.directions 1 l.val) (rows 1 l.val)) < ⊤ →
    ∀ l, IsFiniteMeasure (rows 1 l).variation := by
  classical
  intro T R new rows hmass l
  by_cases h : ∃ b : NativePositionLocalLabel 1, l = .contact b
  · obtain ⟨b, rfl⟩ := h
    dsimp only [rows]
    rw [nativePositionColumnRowsT_contact, VectorMeasure.variation_dirac]
    constructor
    simp [Measure.smul_apply, ENNReal.smul_def]
  · have hl := (ENNReal.le_tsum (f := fun l : {l : NativePositionShellLabel labels
        (C := NativePositionLocalLabel) 1 // ∀ b : NativePositionLocalLabel 1, l ≠ .contact b} =>
      nativeJetMass T κ ρ R R (new.directions 1 l.val) (rows 1 l.val))
      ⟨l, fun b hb => h ⟨b, hb⟩⟩).trans_lt hmass
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ
      (by dsimp [R]; positivity) (new.positive 1 l) (new.directions 1 l) (rows 1 l) hl

end TiltedIsing.Impl.Reference.Packet7R1
