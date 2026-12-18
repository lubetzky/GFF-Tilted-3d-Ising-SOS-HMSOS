-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionLengthWeightedTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionCarrierProfile
import Mathlib.Tactic

/-! # Sum the physical length transport over its injective carrier -/

public section

open Classical
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The nonnegative absolute profile for a chosen emitter slot and its owner-distance weight. -/
@[expose] def uvSectionNativeOmissionCarrierProfile
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    {m : ℕ} (ix : Fin m ≃ JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T))
    (cut : TorusFirstStepCutoff) (r tRoot a sc : ℝ) (root : HexCoord)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (slot : ∀ j : Σ k : ℕ, UVSmallTupleCarrier D T k, Fin j.2.2.val.degree)
    (Croot : ℝ≥0∞) : Prop :=
  (∑' j : Σ k : ℕ, UVSmallTupleCarrier D T k,
    (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r tRoot S O slot j *
      ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * j.2.2.val.regularLength D hT j.2.1)))) *
      ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * (uvSectionOwnerDist T root (j.2.2.val.emitter (slot j)).2.1 + 1))))) ≤ Croot

/-- The physical length-weighted absolute history profile follows from the all-carrier
profile. Every history with a defined section length maps injectively to its matching small tuple;
the chart-scale row transport keeps its connected-degree factor explicit. -/
theorem uvSectionNativeOmission_definedLengthProfile_le_of_carrierProfile
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s₀ : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s₀ b}
    {β : ℝ} (d : UVSectionS8PhysicalDatum (F.D.slice β) P β)
    {R κ' s' Cint Cgram κ s c₁ cΓ κ₀ κ₁ : ℝ}
    (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) R)
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' s' Cint Cgram)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y)
        (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κ s c₁ cΓ)
    (hs1 : s ≤ 1)
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
        ‖lastMode_compensatingJetCoefficient
          (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {ρ sc Abar t tRoot a : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hAbar : 0 < Abar)
    (ht : t = ρ * Real.sqrt sc * Abar)
    (htRoot : 0 < tRoot) (hr : d.receivingRadius ≠ 0)
    (hA : uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar)
    (ha : 0 ≤ a) (Croot : ℝ≥0∞)
    (hCarrierProfile : ∀ slot : (∀ j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k,
        Fin j.2.2.val.degree),
      uvSectionNativeOmissionCarrierProfile β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius tRoot a sc 0 d.frame (P.O d.i d.y) slot Croot) :
    ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        if ∃ L, uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2 = some L then
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
            (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2 *
            ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
              (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).getD 0)))
        else 0) ≤
      ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2)) * Croot := by
  intro n i
  let slot : ∀ j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k,
      Fin j.2.2.val.degree := fun j => uvSlotOfDegree n i j.2
  let factor : ℝ≥0∞ := ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2))
  let profile (j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k) : ℝ≥0∞ :=
    (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
      d.receivingRadius tRoot d.frame (P.O d.i d.y) slot j *
      ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * j.2.2.val.regularLength (F.D.slice β) d.hT j.2.1)))) *
      ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * (uvSectionOwnerDist d.T 0
          (j.2.2.val.emitter (slot j)).2.1 + 1))))
  have hprofile : (∑' j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k,
      profile j) ≤ Croot := by
    simpa only [uvSectionNativeOmissionCarrierProfile, profile, slot] using hCarrierProfile slot
  have hfactorNonneg : 0 ≤ Abar⁻¹ * (Abar / tRoot)^(n+2) := by positivity
  let mass (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
      (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2
  let weight (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
      (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).getD 0)))
  let hasLength (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    ∃ L, uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2 = some L
  let carrierProfile (j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k) :=
    factor * profile j
  have hDefinedK (k : ℕ) :
      (∑' h : UVNativeFieldHistory d.T k,
        if hasLength ⟨k,h⟩ then mass ⟨k,h⟩ * weight ⟨k,h⟩ else 0) ≤
        factor * ∑' q : UVSmallTupleCarrier (F.D.slice β) d.T k, profile ⟨k,q⟩ := by
    let lengthWitness (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :=
      Classical.choose h.property
    let lengthWitness_eq (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :=
      Classical.choose_spec h.property
    let point (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :=
      uvSectionNativeHistory_lengthWeightedCarrierPoint
        (F := F.D.slice β) d hR hC H hs1 hk0 hk1 hq hρ hsc hAbar
        (t := t) (tRoot := tRoot) ht htRoot hr hA i h.val
        (lengthWitness_eq h) a ha
    let carrier (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :
        UVSmallTupleCarrier (F.D.slice β) d.T k :=
      Classical.choose (point h)
    have hCarrierField (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :
        uvSmallTupleToField (carrier h) = h.val := (Classical.choose_spec (point h)).1
    have hCarrierDegree (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :
        (carrier h).2.val.degree = n+2 := (Classical.choose_spec (point h)).2.1
    have hinj : Function.Injective carrier := by
      intro h₁ h₂ he
      apply Subtype.ext
      calc
        h₁.val = uvSmallTupleToField (carrier h₁) := (hCarrierField h₁).symm
        _ = uvSmallTupleToField (carrier h₂) := congrArg uvSmallTupleToField he
        _ = h₂.val := hCarrierField h₂
    have hrow (h : {h : UVNativeFieldHistory d.T k // hasLength ⟨k,h⟩}) :
        mass ⟨k,h.val⟩ * weight ⟨k,h.val⟩ ≤ carrierProfile ⟨k,carrier h⟩ := by
      have hpoint := Classical.choose_spec (point h)
      have hdist : uvSectionEmitterDistance d.T 0
          ((carrier h).2.val.emitter (uvSlotOfDegree n i (carrier h))).2 =
          uvSectionOwnerDist d.T 0
            ((carrier h).2.val.emitter (uvSlotOfDegree n i (carrier h))).2.1 := rfl
      have hpt : mass ⟨k,h.val⟩ * weight ⟨k,h.val⟩ ≤
          ((uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
              d.receivingRadius tRoot d.frame (P.O d.i d.y) slot ⟨k,carrier h⟩ *
            ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2))) *
            ENNReal.ofReal (Real.exp (a * Real.sqrt
              (sc * (carrier h).2.val.regularLength (F.D.slice β) d.hT (carrier h).1)))) *
            ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
              (uvSectionEmitterDistance d.T 0
                ((carrier h).2.val.emitter (uvSlotOfDegree n i (carrier h))).2 + 1)))) := by
        dsimp only [mass, weight]
        rw [lengthWitness_eq h]
        simpa only [Option.getD_some, hCarrierDegree h, slot] using hpoint.2.2
      calc
        _ ≤ _ := hpt
        _ = carrierProfile ⟨k,carrier h⟩ := by
          dsimp only [carrierProfile, profile, factor, slot]
          rw [hdist]
          ac_rfl
    have hCarrierProfileK :
        (∑' q : UVSmallTupleCarrier (F.D.slice β) d.T k, carrierProfile ⟨k,q⟩) ≤
          factor * ∑' q : UVSmallTupleCarrier (F.D.slice β) d.T k, profile ⟨k,q⟩ := by
      calc
        _ = factor * ∑' q : UVSmallTupleCarrier (F.D.slice β) d.T k, profile ⟨k,q⟩ :=
          ENNReal.tsum_mul_left
        _ ≤ _ := le_rfl
    exact uvAbsoluteHistoryProfile_le_of_injectiveCarrierMap
      (hasLength ⟨k, ·⟩) (mass ⟨k, ·⟩) (weight ⟨k, ·⟩)
      (carrierProfile ⟨k, ·⟩) carrier hinj hrow hCarrierProfileK
  have hDefinedGlobal :
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        if hasLength j then mass j * weight j else 0) ≤ factor * Croot := by
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' k : ℕ,
          factor * ∑' q : UVSmallTupleCarrier (F.D.slice β) d.T k, profile ⟨k,q⟩ :=
        ENNReal.tsum_le_tsum hDefinedK
      _ = factor * ∑' k : ℕ,
          ∑' q : UVSmallTupleCarrier (F.D.slice β) d.T k, profile ⟨k,q⟩ :=
        ENNReal.tsum_mul_left
      _ = factor * ∑' j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k, profile j := by
        rw [ENNReal.tsum_sigma']
      _ ≤ factor * Croot := mul_le_mul' le_rfl hprofile
  exact hDefinedGlobal

/-- Combine a defined-length estimate with the no-length size reserve. The length weight at
`none` is one, while the size tag is at least one. -/
theorem uvNativeHistoryProfile_le_of_definedAndSize
    {ι : Type} (length : ι → Option ℝ) (mass weight sizeWeight : ι → ℝ≥0∞)
    (hNoneWeight : ∀ j, length j = none → weight j = 1)
    (hSizeWeight : ∀ j, 1 ≤ sizeWeight j)
    {Bdefined Bsize : ℝ≥0∞}
    (hDefined : (∑' j, if ∃ L, length j = some L then mass j * weight j else 0) ≤ Bdefined)
    (hSize : (∑' j, sizeWeight j * mass j) ≤ Bsize) :
    (∑' j, mass j * weight j) ≤ Bdefined + Bsize := by
  let isDefined (j : ι) := ∃ L, length j = some L
  have hNone : (∑' j, if ¬ isDefined j then mass j * weight j else 0) ≤ Bsize := by
    calc
      _ ≤ ∑' j, sizeWeight j * mass j := by
        apply ENNReal.tsum_le_tsum
        intro j
        by_cases hj : isDefined j
        · simp [hj]
        · have hlen : length j = none := by
            cases h : length j with
            | none => rfl
            | some L => exact (hj ⟨L,h⟩).elim
          rw [hNoneWeight j hlen]
          simpa [hj] using
            (le_mul_of_one_le_left' (hSizeWeight j) :
              mass j ≤ sizeWeight j * mass j)
      _ ≤ Bsize := hSize
  have hsum : (∑' j, mass j * weight j) =
      (∑' j, if isDefined j then mass j * weight j else 0) +
        (∑' j, if ¬ isDefined j then mass j * weight j else 0) := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    by_cases hj : isDefined j <;> simp [hj]
  calc
    _ = _ := hsum
    _ ≤ Bdefined + Bsize := add_le_add hDefined hNone

/-- The all-history long profile uses the physical small-carrier transport whenever the literal
section length exists. Histories with `none` length are charged by the previously compiled
all-input size profile. -/
theorem uvSectionNativeOmission_allLengthProfile_le_of_carrierAndSizeProfiles
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s₀ : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s₀ b}
    {β : ℝ} (d : UVSectionS8PhysicalDatum (F.D.slice β) P β)
    {R κ' s' Cint Cgram κ s c₁ cΓ κ₀ κ₁ : ℝ}
    (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) R)
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' s' Cint Cgram)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y)
        (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κ s c₁ cΓ)
    (hs1 : s ≤ 1)
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
        ‖lastMode_compensatingJetCoefficient
          (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {ρ sc Abar t tRoot a η : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hAbar : 0 < Abar)
    (ht : t = ρ * Real.sqrt sc * Abar)
    (htRoot : 0 < tRoot) (hr : d.receivingRadius ≠ 0)
    (hA : uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (Croot : ℝ≥0∞)
    (hCarrierProfile : ∀ slot : (∀ j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β) d.T k,
        Fin j.2.2.val.degree),
      uvSectionNativeOmissionCarrierProfile β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius tRoot a sc 0 d.frame (P.O d.i d.y) slot Croot)
    (Bsize : ℕ → ℝ) (hBsize : ∀ n, 0 ≤ Bsize n)
    (hSizeProfile : ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
            (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2) ≤
        ENNReal.ofReal (Bsize n)) :
    ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
          (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2 *
          ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
            (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).getD 0)))) ≤
      ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2)) * Croot +
        ENNReal.ofReal (Bsize n) := by
  intro n i
  let length (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2
  let mass (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
      (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2
  let weight (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * (length j).getD 0)))
  let sizeWeight (j : Σ k : ℕ, UVNativeFieldHistory d.T k) :=
    ∏ l : Fin (j.1+1), ENNReal.ofReal
      (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))
  have hsize : (∑' j, sizeWeight j * mass j) ≤ ENNReal.ofReal (Bsize n) := by
    simpa only [sizeWeight, mass] using hSizeProfile n i
  have hNoneWeight : ∀ j, length j = none → weight j = 1 := by
    intro j hj
    simp [weight, length, hj]
  have hSizeWeight : ∀ j, 1 ≤ sizeWeight j := by
    intro j
    apply Finset.one_le_prod₀
    intro l hl
    have hInput : 0 ≤ vacuumTorusInputSize (j.2.val.1 l) := by
      cases j.2.val.1 l <;> simp [vacuumTorusInputSize] <;> positivity
    have hExp := ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (mul_nonneg hη hInput))
    simpa only [← ENNReal.ofReal_one] using hExp
  have hDefined := uvSectionNativeOmission_definedLengthProfile_le_of_carrierProfile
    d hR hC H hs1 hk0 hk1 hq hρ hsc hAbar ht htRoot hr hA ha Croot hCarrierProfile
  have hAll := uvNativeHistoryProfile_le_of_definedAndSize length mass weight sizeWeight
    hNoneWeight hSizeWeight (hDefined n i) hsize
  simpa only [mass, weight, length] using hAll

end TiltedIsing.Impl.RG.Packet3
