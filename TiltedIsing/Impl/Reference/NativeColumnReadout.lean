-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnEvolution
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # The active contact and the uncentred column readout -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The uncentred probe is controlled by the bare active contact and the
mass of the centred active contact. Both estimates are in coincidence
atom units and require no depth-dependent readout constant. -/
theorem nativeOutgoingProbe_mul_unit_enorm_le_of_columnMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ : ℝ) (hρ : 0 < ρ) (U : NativePositionWords labels)
    (x : Alg (irDim (packet7InitialRadius D) L)) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    let p := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)
    ‖p‖ₑ * ‖nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ ≤
      ‖α‖ₑ + ENNReal.ofReal ((ρ^2)⁻¹) *
        nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) := by
  classical
  intro T R b α new rows p
  let γ := α - p * nativeSourceUnitAtomAmplitude D g (j+1)
  have hrow : rows 1 (.contact b) = VectorMeasure.dirac 0 γ := by
    have hsub : nativePositionColumnContactSubtraction D g w j L x 1 b =
        p * nativeSourceUnitAtomAmplitude D g (j+1) := ite_eq_left rfl
    exact (nativePositionColumnRowsT_contact labels D g w j L U x b).trans (by rw [hsub])
  have hmass : ENNReal.ofReal (ρ^2) * ‖γ‖ₑ ≤
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) := by
    unfold nativeJetFamilyMass
    refine le_trans ?_ (ENNReal.le_tsum (.contact b))
    rw [hrow]
    exact (nativeJetMass_markedPairAtom T κ ρ (R/2) (R/2) (by dsimp [R]; positivity) γ).ge
  have hγ : ‖γ‖ₑ ≤ ENNReal.ofReal ((ρ^2)⁻¹) *
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) := by
    calc
      ‖γ‖ₑ = ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (ρ^2) * ‖γ‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hmass
  rw [← enorm_mul, show p * nativeSourceUnitAtomAmplitude D g (j+1) = α + -γ by
    dsimp [γ]
    abel]
  exact (enorm_add_le _ _).trans (add_le_add le_rfl (by simpa only [enorm_neg] using hγ))

/-- The conversion from a coincidence amplitude to an outgoing probe
is bounded uniformly in depth on the small-disc ratio guard. -/
theorem nativeSourceUnitAtomAmplitude_inv_norm_le_of_smallStepRatio
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/201) :
    ‖nativeSourceUnitAtomAmplitude D g j‖⁻¹ ≤
      (201/200) * ((packet7InitialRadius D/2) * (packet7C3Parameters D).sqrtDisc) := by
  let c := packet7InitialRadius D
  let S := (packet7C3Parameters D).sqrtDisc
  have hc : 0 < packet7InitialRadius D := packet7InitialRadius_pos D
  have hS : 0 < S := (packet7C3Parameters D).sqrtDisc_pos
  have hX : 0 < (packet7InitialRadius D/2)^3*(packet7C3Parameters D).sqrtDisc := by
    exact mul_pos (pow_pos (half_pos hc) _) hS
  have hAmp : ‖nativeSourceUnitAtomAmplitude D g j‖ = ‖nativeDivisor D g j‖ / (c/2*S) := by
    simp only [nativeSourceUnitAtomAmplitude, norm_mul, norm_pow, norm_div, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hX), abs_of_pos hc]
    change ‖nativeDivisor D g j‖ * ((c/2)^3*S)⁻¹ * (c/2)^2 = _
    field_simp <;> ring
  rw [hAmp, inv_div, div_eq_mul_inv, mul_comm, ← norm_inv]
  exact mul_le_mul_of_nonneg_right (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz) (by positivity)

/-- A uniform bare contact budget and a uniform centred row budget
give the corresponding uncentred native probe bound. -/
theorem nativeOutgoingProbe_enorm_le_of_bareContact_and_columnMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ : ℝ) (hρ : 0 < ρ) (U : NativePositionWords labels)
    (x : Alg (irDim (packet7InitialRadius D) L)) (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/201) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    ∀ B M : ℝ≥0∞, ‖α‖ₑ ≤ B →
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) ≤ M →
      ‖nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)‖ₑ ≤
        ENNReal.ofReal ((201/200) * ((c/2) * (packet7C3Parameters D).sqrtDisc)) *
          (B + ENNReal.ofReal ((ρ^2)⁻¹) * M) := by
  intro c T R b α new rows B M hB hM
  let u := nativeSourceUnitAtomAmplitude D g (j+1)
  have hu : u ≠ 0 := nativeSourceUnitAtomAmplitude_ne_zero D g (j+1)
    (nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz.trans (by norm_num)))
  have hInv : ‖u‖ₑ * ENNReal.ofReal ‖u‖⁻¹ = 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), ENNReal.ofReal_one]
  have h := nativeOutgoingProbe_mul_unit_enorm_le_of_columnMass labels D g w j L κ ρ hρ U x
  have hBound := h.trans (add_le_add hB (mul_le_mul' le_rfl hM))
  have hScaled := mul_le_mul' hBound (le_refl (ENNReal.ofReal ‖u‖⁻¹))
  change (_ * ‖u‖ₑ) * ENNReal.ofReal ‖u‖⁻¹ ≤ _ at hScaled
  rw [mul_assoc, hInv, mul_one] at hScaled
  refine hScaled.trans ?_
  rw [mul_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (nativeSourceUnitAtomAmplitude_inv_norm_le_of_smallStepRatio D g (j+1) hz)) le_rfl

/-- The actual signed probe differs from the active bare Taylor
coefficient in unit-amplitude units by a term with the corner gain.
This uses the mass bound with the actual noncontact mass on its right. -/
theorem nativeOutgoingProbe_contactError_enorm_le_of_centeredMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ η : ℝ) (hρ : 0 < ρ) (U : NativePositionWords labels)
    (x : Alg (irDim (packet7InitialRadius D) L)) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 b
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
    let N := ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, mass l.val
    N < ⊤ → (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * η)) * N →
    ‖α - nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
        nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ ≤
      ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (12*η) * N) := by
  classical
  intro T R b α new rows mass N hN hTotal
  let β : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 := .contact b
  let E (l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}) :
      {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 // l ≠ β} :=
    ⟨l.val, l.property b⟩
  have hE : Function.Injective E := by
    intro a₁ a₂ h
    have hval := congrArg (fun l : {l : NativePositionShellLabel labels
      (C := NativePositionLocalLabel) 1 // l ≠ β} => l.val) h
    exact Subtype.ext hval
  have hAdd : mass β + N ≤ ∑' l, mass l := by
    rw [tsum_eq_add_tsum_subtype_ne_of_ennreal mass β]
    exact add_le_add le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hE (fun l => mass l.val))
  have hAtom := hAdd.trans hTotal
  rw [add_mul, one_mul, add_comm N] at hAtom
  have hAtom' := (ENNReal.add_le_add_iff_right hN.ne).mp hAtom
  let γ := α - nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
    nativeSourceUnitAtomAmplitude D g (j+1)
  have hMass : mass β = ENNReal.ofReal (ρ^2) * ‖γ‖ₑ := by
    have hsub : nativePositionColumnContactSubtraction D g w j L x 1 b =
        nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x) *
          nativeSourceUnitAtomAmplitude D g (j+1) := ite_eq_left rfl
    have hw := nativePositionColumnRowsT_contact labels D g w j L U x b
    change _ = VectorMeasure.dirac 0 (α - nativePositionColumnContactSubtraction D g w j L x 1 b) at hw
    rw [hsub] at hw
    dsimp only [mass, β, rows]
    rw [hw]
    exact nativeJetMass_markedPairAtom T κ ρ (R/2) (R/2) (by dsimp only [R]; positivity) γ
  rw [hMass] at hAtom'
  calc
    ‖γ‖ₑ = ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (ρ^2) * ‖γ‖ₑ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hAtom'

/-- A signed bare contact limit determines the outgoing probe limit
when the corner error can be made arbitrarily small at fixed depth. -/
theorem nativeProbe_tendsto_of_bareContact_and_cornerError
    {α p : ℝ → ℂ} {a u : ℂ} {C : ℝ} (hu : u ≠ 0) (hC : 0 ≤ C)
    (hα : Tendsto α atTop (𝓝 a))
    (hError : ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖α L - p L * u‖ ≤ C*η) :
    Tendsto p atTop (𝓝 (a/u)) := by
  have hsmall : Tendsto (fun L => α L - p L * u) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(C+1)
    have hpos : 0 < C+1 := by linarith
    have hη : 0 < η := div_pos hε hpos
    have hb : C*η < ε := by
      dsimp only [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hpos).mpr
      nlinarith only [hε]
    filter_upwards [hError η hη] with L hL
    rw [dist_zero_right]
    exact hL.trans_lt hb
  have hlim := (hα.sub hsmall).div_const u
  rw [sub_zero] at hlim
  refine hlim.congr fun L => ?_
  change (α L - (α L - p L*u))/u = p L
  rw [show α L - (α L - p L*u) = p L*u by ring, mul_div_cancel_right₀ _ hu]

end TiltedIsing.Impl.Reference.Packet7R1
