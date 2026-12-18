-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
import Mathlib.Tactic

/-! # Transfer the pinned native omission cap to the joint-member S-8 component -/

public section

open Classical TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

/-- The source window used by component four, indexed by its positive connected order. -/
@[expose] noncomputable def uvSectionS8JointMemberNativeOmissionWords
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (order : ℕ) :
    (degree : ℕ) → (Fin degree → JetLeg) → (Fin degree → Q[d.T]) → ℂ :=
  if order = 0 then fun _ _ _ => 0 else
    uvSectionNativeOmissionRawWindow (k := order - 1) F β d.ξ d.hT d.G d.frame
      (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
      (uvNativeFieldEndpointWindow d.T t.1)
      (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))

/-- The quarter-systole-long portion of the raw omitted word family. -/
@[expose] noncomputable def uvSectionS8JointMemberNativeOmissionLongWords
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (order : ℕ) :
    (degree : ℕ) → (Fin degree → JetLeg) → (Fin degree → Q[d.T]) → ℂ := by
  classical
  by_cases ho : order = 0
  · exact fun _ _ _ => 0
  · exact fun degree α x => if hdegree : 2 ≤ degree then
      ∑ h : UVNativeFieldHistory d.T (order - 1),
        if uvSectionNativeOmissionSelectedRow
            (uvNativeFieldEndpointWindow d.T t.1)
            (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) h ∧
            (if degree = physicalT3OuterEmittedDegree h.val then
              uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin degree)) h else none).any
                (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)) = true then
          uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
            (P.cut d.i) d.receivingRadius h α x else 0
    else uvSectionS8JointMemberNativeOmissionWords d t order degree α x

/-- The exceptional `none`-length portion of the raw omitted word family. -/
@[expose] noncomputable def uvSectionS8JointMemberNativeOmissionExceptionalWords
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (order : ℕ) :
    (degree : ℕ) → (Fin degree → JetLeg) → (Fin degree → Q[d.T]) → ℂ := by
  classical
  by_cases ho : order = 0
  · exact fun _ _ _ => 0
  · exact fun degree α x => if hdegree : 2 ≤ degree then
      ∑ h : UVNativeFieldHistory d.T (order - 1),
        if uvSectionNativeOmissionSelectedRow
            (uvNativeFieldEndpointWindow d.T t.1)
            (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) h ∧
            (if degree = physicalT3OuterEmittedDegree h.val then
              uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin degree)) h else none) = none then
          uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
            (P.cut d.i) d.receivingRadius h α x else 0
    else 0

/-- Endpoint classification splits the raw words before the native pin is applied. -/
theorem uvSectionS8JointMemberNativeOmissionWords_split
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (order degree : ℕ)
    (α : Fin degree → JetLeg) (x : Fin degree → Q[d.T])
    (hpatch : uvSectionBall d.T 0 ⊆ uvSectionS8WindowPatch t) :
    uvSectionS8JointMemberNativeOmissionWords d t order degree α x =
      uvSectionS8JointMemberNativeOmissionLongWords d t order degree α x +
        uvSectionS8JointMemberNativeOmissionExceptionalWords d t order degree α x := by
  classical
  by_cases ho : order = 0
  · simp [uvSectionS8JointMemberNativeOmissionWords,
      uvSectionS8JointMemberNativeOmissionLongWords,
      uvSectionS8JointMemberNativeOmissionExceptionalWords, ho]
  · by_cases hd : 2 ≤ degree
    · let H := UVNativeFieldHistory d.T (order - 1)
      let omitted (h : H) := uvSectionNativeOmissionSelectedRow
        (uvNativeFieldEndpointWindow d.T t.1)
        (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) h
      let len (h : H) := if degree = physicalT3OuterEmittedDegree h.val then
        uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin degree)) h else none
      let row (h : H) := uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius h α x
      have hCover : ∀ h ∈ Finset.univ, omitted h →
          len h = none ∨ (len h).any
            (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)) = true := by
        intro h _ hoh
        by_cases he : degree = physicalT3OuterEmittedDegree h.val
        · obtain ⟨v, hout⟩ := hoh.2
          have hclass := uvSectionOmittedHistory_long_or_exceptional F d.hT 0
            (uvSectionS8WindowPatch t) hpatch (Equiv.refl (Fin degree)) h he
            (by omega) v hout
          rcases hclass with hn | hl
          · exact Or.inl (by simpa [len, he] using hn)
          · exact Or.inr (by simpa [len, he] using hl)
        · exact Or.inl (by
            dsimp only [len]
            rw [if_neg he])
      have hsum := uvSectionOmitted_sum_eq_long_add_exceptional
        (F := Finset.univ) (len := len) (R := vacuumTreeSystole d.T / 4)
        (omitted := omitted) (row := row) hCover
      simpa [uvSectionS8JointMemberNativeOmissionWords,
        uvSectionS8JointMemberNativeOmissionLongWords,
        uvSectionS8JointMemberNativeOmissionExceptionalWords,
        uvSectionNativeOmissionRawWindow, Finset.sum_filter, ho, hd, omitted, len, row] using hsum
    · simp [uvSectionS8JointMemberNativeOmissionWords,
        uvSectionS8JointMemberNativeOmissionLongWords,
        uvSectionS8JointMemberNativeOmissionExceptionalWords, ho, hd]

/-- Eventual window containment supplies the raw split required by the joint-member omission
input. The endpoint classification is applied before `uvFieldPinAlternating`. -/
theorem uvSectionS8JointMemberNativeOmissionWordSplit_of_eventualBallPatch
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (F : ℝ → RGAdmissible (ℝ × ℝ)) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (hPatch : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      ∀ᶠ t : Window in 𝓕,
        uvSectionBall (datum β entry).T 0 ⊆ uvSectionS8WindowPatch t) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      ∀ᶠ t : Window in 𝓕, ∀ order degree (α : Fin degree → JetLeg)
        (x : Fin degree → Q[(datum β entry).T]),
        uvSectionS8JointMemberNativeOmissionWords (datum β entry) t order degree α x =
          uvSectionS8JointMemberNativeOmissionLongWords (datum β entry) t order degree α x +
            uvSectionS8JointMemberNativeOmissionExceptionalWords
              (datum β entry) t order degree α x := by
  filter_upwards [hPatch] with β hβ
  intro entry
  filter_upwards [hβ entry] with t ht
  intro order degree α x
  exact uvSectionS8JointMemberNativeOmissionWords_split
    (datum β entry) t order degree α x ht

/-- The joint-member omission selector is the pinned native-history window used by the S-8
omission estimate. The selector keeps the corrected joint-member rows and their true matrix
inverses. The positive-even row bridge remains an explicit input to this transfer adapter. -/
theorem uvSectionS8JointMemberNativeOmissionComponentMass_of_pinnedWindow_and_rowBridge
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (keepDec : DecidablePred (fun p : TorusFirstTreesPlanarInput => UVSectionKeep F d.T 0 p))
    (κ ρ scale period C rate δ : ℝ) (hρ : 0 < ρ) (hscale : 0 < scale)
    (hPinned : PhysicalT3UVSectionS8Mass Γ[d.T] κ ρ scale period C rate δ
      (fun t k j => uvFieldPinAlternating d.G
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
        (uvSectionS8JointMemberNativeOmissionWords d t k) j))
    (hRowBridge : ∀ t k j, 0 < k → Even (j.1 + 2) →
      (uvSectionS8JointMemberRowsOfDatum d keepDec).nativeOmission t k j =
        uvFieldPinAlternating d.G
          (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
          (uvSectionS8JointMemberNativeOmissionWords d t k) j) :
    PhysicalT3UVSectionS8Mass Γ[d.T] κ ρ scale period C rate δ
      (fun t k j => uvSectionS8Component
        (uvSectionS8JointMemberRowsOfDatum d keepDec) 4 t k j) := by
  classical
  intro I
  filter_upwards [hPinned I] with t hmass
  calc
    _ ≤ ∑ p ∈ I, finiteVolumeJetChartWeight Γ[d.T] κ ρ scale p.2 *
        ‖uvFieldPinAlternating d.G
          (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
          (uvSectionS8JointMemberNativeOmissionWords d t p.1) p.2‖ := by
      apply Finset.sum_le_sum
      intro p hp
      have hweight : 0 ≤ finiteVolumeJetChartWeight Γ[d.T] κ ρ scale p.2 :=
        (finiteVolumeJetChartWeight_pos Γ[d.T] κ ρ scale hρ hscale p.2).le
      let pin := uvFieldPinAlternating d.G
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
        (uvSectionS8JointMemberNativeOmissionWords d t p.1) p.2
      by_cases hk : p.1 = 0
      · have hzero : uvSectionS8Component
            (uvSectionS8JointMemberRowsOfDatum d keepDec) 4 t p.1 p.2 = 0 := by
          simp [uvSectionS8Component, hk]
        rw [hzero]
        simp only [norm_zero, mul_zero]
        exact mul_nonneg hweight (norm_nonneg pin)
      · have hkpos : 0 < p.1 := Nat.pos_of_ne_zero hk
        by_cases he : Even (p.2.1 + 2)
        · simp only [uvSectionS8Component, if_neg hk, if_pos he]
          have h4 : (4 : Fin 6) =
              Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) := by
            apply Fin.ext
            rfl
          rw [h4]
          simp only [uvSectionS8RawComponent, Fin.cases_succ, Fin.cases_zero]
          rw [hRowBridge t p.1 p.2 hkpos he]
        · simp only [uvSectionS8Component, if_neg hk, if_neg he]
          simp only [norm_zero, mul_zero]
          exact mul_nonneg hweight (norm_nonneg pin)
    _ ≤ C * δ * Real.exp (-rate * Real.sqrt (period * scale)) := hmass

/-- Promote the same pinned-window cap to the eventual component-four input on joint-member
rows. The cap and the positive-even row bridge stay explicit for each permitted datum. -/
theorem uvSectionS8JointMemberNativeOmissionInput_of_pinnedWindow_and_rowBridge
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (F : ℝ → RGAdmissible (ℝ × ℝ)) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (κ ρ Cd cd rate budget : ℝ) (hρ : 0 < ρ)
    (hPinned : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β d).T] κ ρ (s.val / 2)
        (datum β d).T.scale budget rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β d).G
          (physicalNativeShellChart (movingNativeChart (P.O (datum β d).i (datum β d).y)))
          (uvSectionS8JointMemberNativeOmissionWords (datum β d) t k) j))
    (hRowBridge : ∀ β d t k j, 0 < k → Even (j.1 + 2) →
      (uvSectionS8JointMemberRowsOfDatum (datum β d) (Classical.decPred _)).nativeOmission
          t k j =
        uvFieldPinAlternating (datum β d).G
          (physicalNativeShellChart (movingNativeChart (P.O (datum β d).i (datum β d).y)))
          (uvSectionS8JointMemberNativeOmissionWords (datum β d) t k) j) :
    NativeOmissionInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8JointMemberRowsOfDatum (datum β d) (Classical.decPred _))
      κ ρ Cd cd rate budget := by
  classical
  filter_upwards [hPinned] with β hβ
  intro d I
  exact uvSectionS8JointMemberNativeOmissionComponentMass_of_pinnedWindow_and_rowBridge
    (datum β d) (Classical.decPred _) κ ρ (s.val / 2) (datum β d).T.scale budget rate
    (coefficientRgMovingScale Cd cd β) hρ (div_pos s.property (by norm_num)) (hβ d)
    (hRowBridge β d) I

/-- Combine the long and exceptional pinned-window caps, then transfer their sum to the 
component-four input on the corrected joint-member rows. -/
theorem uvSectionS8JointMemberNativeOmissionInput_of_componentCaps_and_rowBridge
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (F : ℝ → RGAdmissible (ℝ × ℝ)) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (κ ρ Cd cd rate CLong CExceptional : ℝ) (hρ : 0 < ρ)
    (long exceptional : ∀ β (entry : Data β) (t : Window) (k degree : ℕ),
      (Fin degree → JetLeg) →
      (Fin degree → Q[(datum β entry).T]) → ℂ)
    (hLong : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale CLong rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (long β entry t k) j))
    (hExceptional : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale CExceptional rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (exceptional β entry t k) j))
    (hSplit : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      ∀ᶠ t : Window in
        SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)),
        ∀ k degree (α : Fin degree → JetLeg)
          (x : Fin degree → Q[(datum β entry).T]),
          uvSectionS8JointMemberNativeOmissionWords (datum β entry) t k degree α x =
            long β entry t k degree α x + exceptional β entry t k degree α x)
    (hRowBridge : ∀ β entry t k j, 0 < k → Even (j.1 + 2) →
      (uvSectionS8JointMemberRowsOfDatum (datum β entry) (Classical.decPred _)).nativeOmission
          t k j =
        uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionWords (datum β entry) t k) j) :
    NativeOmissionInput P (fun β entry => (datum β entry).T)
      (fun β entry => uvSectionS8JointMemberRowsOfDatum (datum β entry) (Classical.decPred _))
      κ ρ Cd cd rate (CLong + CExceptional) := by
  have hPinned : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale (CLong + CExceptional) rate
        (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionWords (datum β entry) t k) j) := by
    filter_upwards [hLong, hExceptional, hSplit] with β hL hE hS
    intro entry
    exact uvSectionNativeOmission_pinnedS8Mass_of_components
      (datum β entry).G
      (physicalNativeShellChart
        (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
      κ ρ (s.val / 2) (datum β entry).T.scale
      (coefficientRgMovingScale Cd cd β) rate hρ
      (div_pos s.property (by norm_num))
      (long β entry) (exceptional β entry)
      (uvSectionS8JointMemberNativeOmissionWords (datum β entry))
      (hL entry) (hE entry) (hS entry)
  exact uvSectionS8JointMemberNativeOmissionInput_of_pinnedWindow_and_rowBridge
    P F Data datum κ ρ Cd cd rate (CLong + CExceptional) hρ hPinned hRowBridge

/-- The component caps and eventual ball patch give the component-four input on the 
corrected joint-member rows; only the explicit row bridge remains. -/
theorem uvSectionS8JointMemberNativeOmissionInput_of_componentCaps_and_eventualBallPatch
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (F : ℝ → RGAdmissible (ℝ × ℝ)) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (κ ρ Cd cd rate CLong CExceptional : ℝ) (hρ : 0 < ρ)
    (hLong : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale CLong rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionLongWords (datum β entry) t k) j))
    (hExceptional : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β entry).T] κ ρ (s.val / 2)
        (datum β entry).T.scale CExceptional rate (coefficientRgMovingScale Cd cd β)
        (fun t k j => uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionExceptionalWords (datum β entry) t k) j))
    (hPatch : ∀ᶠ β : ℝ in Filter.atTop, ∀ entry : Data β,
      ∀ᶠ t : Window in 𝓕,
        uvSectionBall (datum β entry).T 0 ⊆ uvSectionS8WindowPatch t)
    (hRowBridge : ∀ β entry t k j, 0 < k → Even (j.1 + 2) →
      (uvSectionS8JointMemberRowsOfDatum (datum β entry) (Classical.decPred _)).nativeOmission
          t k j =
        uvFieldPinAlternating (datum β entry).G
          (physicalNativeShellChart
            (movingNativeChart (P.O (datum β entry).i (datum β entry).y)))
          (uvSectionS8JointMemberNativeOmissionWords (datum β entry) t k) j) :
    NativeOmissionInput P (fun β entry => (datum β entry).T)
      (fun β entry => uvSectionS8JointMemberRowsOfDatum (datum β entry) (Classical.decPred _))
      κ ρ Cd cd rate (CLong + CExceptional) := by
  exact uvSectionS8JointMemberNativeOmissionInput_of_componentCaps_and_rowBridge
    P F Data datum κ ρ Cd cd rate CLong CExceptional hρ
    (fun β entry t k => uvSectionS8JointMemberNativeOmissionLongWords
      (datum β entry) t k)
    (fun β entry t k => uvSectionS8JointMemberNativeOmissionExceptionalWords
      (datum β entry) t k)
    hLong hExceptional
    (uvSectionS8JointMemberNativeOmissionWordSplit_of_eventualBallPatch
      P F Data datum hPatch)
    hRowBridge

end TiltedIsing.Impl.RG.Packet3
