-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenAllOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthBinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionSplit
import Mathlib.Tactic

/-! # Absolute all-order carrier profiles before native alternation -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The absolute carrier weight at a chosen emitting slot in the connected-order carrier. -/
@[expose] noncomputable def uvSlottedLongCarrierBaseMass
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r t : ℝ)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (slot : ∀ j : Σ k : ℕ, UVSmallTupleCarrier F T k, Fin j.2.2.val.degree)
    (j : Σ k : ℕ, UVSmallTupleCarrier F T k) : ℝ≥0∞ :=
  (ENNReal.ofReal (t ^ j.2.2.val.degree) *
    ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
      (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
  ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
    (j.2.2.val.emitter (slot j)).2)

/-- The all-order root profile and the weighted receiving-column bound give an absolute carrier
majorant. This exposes the nonnegative sum used inside the slotted long-window proof, before its
Markov restriction and before any signed permutation sum. -/
theorem uvSlottedLong_absoluteCarrierProfile_of_rootProfile
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (a sc t c₀ : ℝ) (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (Croot Bw : ℝ≥0∞) (hBw : (∑' x, leg x) ≤ Bw)
    (slot : ∀ j : Σ k : ℕ, UVSmallTupleCarrier F T k, Fin j.2.2.val.degree)
    (hRootProfile : ∀ slot',
      (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
        (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot' j *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * j.2.2.val.regularLength F hT j.2.1)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (e (j.2.2.val.emitter (slot' j)).2 + c₀))))) ≤
        Croot * (∑' x, leg x)) :
    (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot j *
        ENNReal.ofReal (Real.exp (a * Real.sqrt
          (sc * j.2.2.val.regularLength F hT j.2.1)))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt
          (sc * (e (j.2.2.val.emitter (slot j)).2 + c₀))))) ≤ Croot * Bw := by
  exact (hRootProfile slot).trans (mul_le_mul' le_rfl hBw)

/-- Restrict an absolute exponential profile to a selected long subfamily before alternation. -/
theorem uvSlottedLong_restrict_absoluteCarrierProfile_le
    {ι : Type} (w : ι → ℝ≥0∞) (L x : ι → ℝ) (P : ι → Prop)
    {a s R : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hL : ∀ j, 0 ≤ L j) (hx : ∀ j, 0 ≤ x j)
    (C : ℝ≥0∞)
    (hProfile : (∑' j, (w j * ENNReal.ofReal (Real.exp (a * Real.sqrt (s * L j)))) *
      ENNReal.ofReal (Real.exp (a * Real.sqrt (s * x j)))) ≤ C) :
    (∑' j, if P j ∧ R ≤ L j + x j then w j else 0) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) * C := by
  classical
  by_cases hι : Nonempty ι
  · letI : Nonempty ι := hι
    have hrestrict : (∑' j, if P j ∧ R ≤ L j + x j then w j else 0) ≤
        ∑' j, if R ≤ L j + x j then w j else 0 := by
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hp : P j <;> simp [hp]
    have hmarkov := uv_extLength_markov_step w L x R ha hs hL hx
    exact hrestrict.trans (hmarkov.trans (mul_le_mul' le_rfl hProfile))
  · haveI : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- The all-order carrier profile, with `hBw` retained as a named input, bounds any selected
long subfamily before alternation. The predicate `P` is the point at which the actual omitted
carrier mask is inserted. -/
theorem uvSlottedLong_restrictedAbsoluteCarrierProfile_of_rootProfile
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (a sc t c₀ : ℝ) (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (Croot Bw : ℝ≥0∞) (hBw : (∑' x, leg x) ≤ Bw)
    (hE : ∀ x, 0 ≤ e x) (hc₀ : 0 ≤ c₀)
    (slot : ∀ j : Σ k : ℕ, UVSmallTupleCarrier F T k, Fin j.2.2.val.degree)
    (hRootProfile : ∀ slot',
      (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
        (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot' j *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * j.2.2.val.regularLength F hT j.2.1)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (e (j.2.2.val.emitter (slot' j)).2 + c₀))))) ≤
        Croot * (∑' x, leg x))
    (P : (Σ k : ℕ, UVSmallTupleCarrier F T k) → Prop)
    (R : ℝ) (ha : 0 ≤ a) (hsc : 0 ≤ sc)
    (hregular : ∀ j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      0 ≤ j.2.2.val.regularLength F hT j.2.1) :
    (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      if P j ∧ R ≤ j.2.2.val.regularLength F hT j.2.1 +
          (e (j.2.2.val.emitter (slot j)).2 + c₀) then
        uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot j
      else 0) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt (sc * R)))) * (Croot * Bw) := by
  have hprofile := uvSlottedLong_absoluteCarrierProfile_of_rootProfile
    β ξ hT G ix cut r S O a sc t c₀ e leg Croot Bw hBw slot hRootProfile
  let w (j : Σ k : ℕ, UVSmallTupleCarrier F T k) :=
    uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot j
  let L (j : Σ k : ℕ, UVSmallTupleCarrier F T k) :=
    j.2.2.val.regularLength F hT j.2.1
  let x (j : Σ k : ℕ, UVSmallTupleCarrier F T k) :=
    e (j.2.2.val.emitter (slot j)).2 + c₀
  have hL : ∀ j, 0 ≤ L j := hregular
  have hx : ∀ j, 0 ≤ x j := by
    intro j
    exact add_nonneg (hE _) hc₀
  have hWeighted : (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      (w j * ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * L j)))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * x j)))) ≤ Croot * Bw :=
    hprofile
  have htail := uvSlottedLong_restrict_absoluteCarrierProfile_le
    (a := a) (s := sc) (R := R) w L x P ha hsc hL hx (Croot * Bw) hWeighted
  exact htail

/-- The actual omitted, quarter-systole-long part of the positive-degree tuple carrier. -/
@[expose] noncomputable def uvSectionNativeOmissionCarrierLongMask
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) {T : RGTorusShape}
    (hT : T ∈ F.tori) (root : HexCoord) {n : ℕ} (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n + 2)) (j : Σ k : ℕ, UVSmallTupleCarrier F T k) : Prop :=
  uvSectionNativeOmissionSelectedRow U V (uvSmallTupleToField j.2) ∧
    (uvSectionNativeOmissionLength F hT root i (uvSmallTupleToField j.2)).any
      (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true

/-- A carrier row selected by the literal section length has the matching consumer length. -/
theorem uvSectionNativeOmissionCarrierLongMask_lengthCut
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ F.tori) (root : HexCoord) {n : ℕ} (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n + 2)) (j : Σ k : ℕ, UVSmallTupleCarrier F T k)
    (hmask : uvSectionNativeOmissionCarrierLongMask F hT root U V i j) :
    vacuumTreeSystole T / 4 ≤ j.2.2.val.regularLength F hT j.2.1 +
      uvSectionEmitterDistance T root
        (j.2.2.val.emitter (uvSlotOfDegree n i j.2)).2 + 1 := by
  by_cases hdeg : j.2.2.val.degree = n + 2
  · have hlength :
        uvSectionNativeOmissionLength F hT root i (uvSmallTupleToField j.2) =
          some (j.2.2.val.regularLength F hT j.2.1 +
            uvSectionEmitterDistance T root
              (j.2.2.val.emitter (uvSlotOfDegree n i j.2)).2 + 1) := by
      unfold uvSectionNativeOmissionLength
      rw [if_pos (by rw [uvSmallTupleToField_degree]; exact hdeg.symm)]
      rw [uvSectionFieldLength_eq_consumerCarrierLength_of_pin
        hT root i (Equiv.swap i 0) j.2 hdeg (by simp)]
      rw [uvSectionConsumerCarrierLength_toField hT root i j.2]
    have hlong := hmask.2
    rw [hlength, Option.any_some] at hlong
    exact decide_eq_true_eq.mp hlong
  · have hlength :
        uvSectionNativeOmissionLength F hT root i (uvSmallTupleToField j.2) = none := by
      unfold uvSectionNativeOmissionLength
      rw [if_neg (by
        rw [uvSmallTupleToField_degree]
        exact fun h => hdeg h.symm)]
    have hfalse : False := by
      simpa [uvSectionNativeOmissionCarrierLongMask, hlength] using hmask
    exact hfalse.elim

/-- Restrict the absolute carrier profile to the actual omitted long rows before the signed
permutation expansion. The consumer-length identity transports its literal mask, and `hProfile` is
the result of `uvSlottedLong_absoluteCarrierProfile_of_rootProfile`, with `hBw` applied. -/
theorem uvSlottedLong_restrict_nativeOmissionCarrierProfile_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ F.tori) (root : HexCoord) {n : ℕ} (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n + 2)) (a sc : ℝ) (ha : 0 ≤ a) (hsc : 0 ≤ sc)
    (hregular : ∀ j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      0 ≤ j.2.2.val.regularLength F hT j.2.1)
    (hdistance : ∀ x, 0 ≤ uvSectionEmitterDistance T root x)
    (w : (Σ k : ℕ, UVSmallTupleCarrier F T k) → ℝ≥0∞)
    (C : ℝ≥0∞)
    (hProfile : ∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      (w j * ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * j.2.2.val.regularLength F hT j.2.1)))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
          (uvSectionEmitterDistance T root
            (j.2.2.val.emitter (uvSlotOfDegree n i j.2)).2 + 1)))) ≤ C) :
    (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      if uvSectionNativeOmissionCarrierLongMask F hT root U V i j then w j else 0) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt (sc * (vacuumTreeSystole T / 4))))) * C := by
  let L (j : Σ k : ℕ, UVSmallTupleCarrier F T k) :=
    j.2.2.val.regularLength F hT j.2.1
  let x (j : Σ k : ℕ, UVSmallTupleCarrier F T k) :=
    uvSectionEmitterDistance T root
      (j.2.2.val.emitter (uvSlotOfDegree n i j.2)).2 + 1
  have hL : ∀ j, 0 ≤ L j := hregular
  have hx : ∀ j, 0 ≤ x j := by
    intro j
    exact add_nonneg (hdistance _) (by norm_num)
  have htail := uvSlottedLong_restrict_absoluteCarrierProfile_le
    (ι := Σ k : ℕ, UVSmallTupleCarrier F T k) w L x
    (fun j => uvSectionNativeOmissionCarrierLongMask F hT root U V i j)
    (a := a) (s := sc) (R := vacuumTreeSystole T / 4)
    ha hsc hL hx C hProfile
  have hsum : (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      if uvSectionNativeOmissionCarrierLongMask F hT root U V i j ∧
          vacuumTreeSystole T / 4 ≤ L j + x j then w j else 0) =
      (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
        if uvSectionNativeOmissionCarrierLongMask F hT root U V i j then w j else 0) := by
    apply tsum_congr
    intro j
    by_cases hp : uvSectionNativeOmissionCarrierLongMask F hT root U V i j
    · have hcut : vacuumTreeSystole T / 4 ≤ L j + x j := by
        simpa [L, x, add_assoc] using
          (uvSectionNativeOmissionCarrierLongMask_lengthCut hT root U V i j hp)
      simp [hp, hcut]
    · simp [hp]
  calc
    _ = _ := hsum.symm
    _ ≤ _ := htail

/-- Transfer a history-wise absolute profile to an injectively indexed carrier profile. -/
theorem uvAbsoluteHistoryProfile_le_of_injectiveCarrierMap
    {H D : Type} (P : H → Prop) (mass weight : H → ℝ≥0∞)
    (carrierMass : D → ℝ≥0∞) (carrier : {h : H // P h} → D)
    (hinj : Function.Injective carrier)
    (hRow : ∀ h : {h : H // P h}, mass h.val * weight h.val ≤ carrierMass (carrier h))
    {B : ℝ≥0∞} (hCarrier : (∑' c, carrierMass c) ≤ B) :
    (∑' h : H, if P h then mass h * weight h else 0) ≤ B := by
  classical
  have hsubtype :
      (∑' h : H, if P h then mass h * weight h else 0) =
        ∑' h : {h : H // P h}, mass h.val * weight h.val := by
    symm
    exact (tsum_subtype {h | P h} (fun h => mass h * weight h)).trans
      (tsum_congr fun h => by
        by_cases hp : P h <;> simp [Set.indicator, hp])
  have hmajor :
      (∑' h : {h : H // P h}, mass h.val * weight h.val) ≤
        ∑' c, carrierMass c := by
    calc
      _ ≤ ∑' h : {h : H // P h}, carrierMass (carrier h) :=
        ENNReal.tsum_le_tsum hRow
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj carrierMass
  calc
    _ = ∑' h : {h : H // P h}, mass h.val * weight h.val := hsubtype
    _ ≤ ∑' c, carrierMass c := hmajor
    _ ≤ B := hCarrier

/-- An actual selected native-history reserve follows from the carrier profile when its row mass
maps injectively and is majorized termwise. This is the explicit row-transport boundary for the
omitted long family; `P` must be fixed to that family before the signed pin is formed. -/
theorem uvSlottedLong_actualHistoryAbsoluteProfile_of_carrierProfile
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r t : ℝ)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (a sc c₀ : ℝ) (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ)
    (slot : ∀ j : Σ k : ℕ, UVSmallTupleCarrier F T k, Fin j.2.2.val.degree)
    (Croot Bw : ℝ≥0∞)
    (H : Type) (P : H → Prop) (mass weight : H → ℝ≥0∞)
    (carrier : {h : H // P h} → Σ k : ℕ, UVSmallTupleCarrier F T k)
    (hinj : Function.Injective carrier)
    (hCarrierProfile :
      (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
        (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot j *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * j.2.2.val.regularLength F hT j.2.1)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (e (j.2.2.val.emitter (slot j)).2 + c₀))))) ≤ Croot * Bw)
    (hRowTransport : ∀ h : {h : H // P h},
      mass h.val * weight h.val ≤
        (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot (carrier h) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (carrier h).2.2.val.regularLength F hT (carrier h).2.1)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (e ((carrier h).2.2.val.emitter (slot (carrier h))).2 + c₀))))) :
    (∑' h : H, if P h then mass h * weight h else 0) ≤ Croot * Bw := by
  exact uvAbsoluteHistoryProfile_le_of_injectiveCarrierMap P mass weight
    (fun j => (uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O slot j *
      ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * j.2.2.val.regularLength F hT j.2.1)))) *
      ENNReal.ofReal (Real.exp (a * Real.sqrt
        (sc * (e (j.2.2.val.emitter (slot j)).2 + c₀))))) carrier hinj hRowTransport
    hCarrierProfile

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
