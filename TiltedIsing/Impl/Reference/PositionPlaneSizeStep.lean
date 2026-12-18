-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneIrrelevantCarry
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
public import TiltedIsing.Impl.Reference.PositionShellConnectedMass
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import Mathlib.Tactic

/-! # One plane shell step on the irrelevant remainder

The plane shell rows split into carried rows, proper unary rows,
connected rows and the prescribed local contacts. On the incoming side
we split the plane mass into the *irrelevant* labels (field degree,
derivative order and source degree with `3 ≤ f/2 + k + m`) and the
remaining *relevant* labels. The carry contracts the irrelevant part by
`3/5`; the relevant labels pay the common trim constant. All outgoing
carried and Wick labels are irrelevant, and all local contact labels are
relevant, so the outgoing irrelevant mass is the remainder of the shell
and the outgoing relevant mass is the prescribed contact mass. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The common plane trim constant. -/
@[expose] noncomputable def nativePositionPlaneTrimConstant (κ : ℝ) : ℝ :=
  1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2

theorem nativePositionPlaneTrimConstant_nonneg (κ : ℝ) :
    0 ≤ nativePositionPlaneTrimConstant κ := by
  have h1 : 0 ≤ nativePositionPlaneTrimCost κ 1 := by
    dsimp [nativePositionPlaneTrimCost]; positivity
  have h2 : 0 ≤ nativePositionPlaneTrimCost κ 2 := by
    dsimp [nativePositionPlaneTrimCost]; positivity
  dsimp [nativePositionPlaneTrimConstant]
  linarith

/-- Irrelevance of a stored label: `3 ≤ f/2 + k + m`. -/
@[expose] def NativePositionIrrelevantLabel {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (m : Fin 2) (l : I m) : Prop :=
  3 ≤ labels.degree m l / 2 + (ordinaryJetOrder (labels.directions m l) + m.val)

instance {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (m : Fin 2) (l : I m) :
    Decidable (NativePositionIrrelevantLabel labels m l) := by
  unfold NativePositionIrrelevantLabel; infer_instance

/-- The plane mass of one stored label at receiving radius `R`. -/
@[expose] noncomputable def nativePositionPlaneLabelMass {f m : ℕ}
    (κ ρ R : ℝ) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs + m) / R^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation

/-- The plane mass of the irrelevant labels of a sector. -/
@[expose] noncomputable def nativePositionPlaneIrrelevantMass {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (κ ρ R : ℝ) (m : Fin 2) (U : NativePositionWords labels) :
    ℝ≥0∞ :=
  ∑' l, if NativePositionIrrelevantLabel labels m l then
    nativePositionPlaneLabelMass κ ρ R (labels.directions m l) (U m l) else 0

/-- The plane mass of the relevant labels of a sector. -/
@[expose] noncomputable def nativePositionPlaneRelevantMass {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (κ ρ R : ℝ) (m : Fin 2) (U : NativePositionWords labels) :
    ℝ≥0∞ :=
  ∑' l, if NativePositionIrrelevantLabel labels m l then 0 else
    nativePositionPlaneLabelMass κ ρ R (labels.directions m l) (U m l)

/-- The full plane mass of a sector is its irrelevant plus relevant mass. -/
theorem nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (κ ρ R : ℝ) (m : Fin 2) (U : NativePositionWords labels) :
    nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (U m) =
      nativePositionPlaneIrrelevantMass labels κ ρ R m U +
        nativePositionPlaneRelevantMass labels κ ρ R m U := by
  unfold nativeJetPlaneFamilyMass nativePositionPlaneIrrelevantMass nativePositionPlaneRelevantMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro l
  split_ifs <;> simp [nativePositionPlaneLabelMass]

/-- One Taylor trim of a plane row. An irrelevant row is kept and the
carry contracts by `3/5`; a relevant row pays the common trim constant. -/
theorem nativePositionPlaneTrim_mass_le
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (hf : 0 < f) (hEven : Even f) (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (d ζ : ℂ) (hDiv : ‖ζ⁻¹ * d‖ ≤ 17/16)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) (hU : IsFiniteMeasure U.variation) :
    (∑' b, nativePositionPlaneLabelMass κ ρ (R/2) (trim.directions b)
        ((ζ⁻¹ ^ (f/2)) • trim.measure nativePositionTrimGeometryP (d^(f/2) • U) b)) ≤
      (if 3 ≤ f/2 + (ordinaryJetOrder dirs + m) then (3/5 : ℝ≥0∞)
        else 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ)) *
      nativePositionPlaneLabelMass κ ρ R dirs U := by
  have hUnit (t : NativePositionTrim f m dirs) :
      nativeJetPlaneFamilyMass (fun _ : NativePositionTrimFamilyLabel (fun _ : Unit => t) => f)
        κ ρ (R/2) (R/2) (fun l => t.directions l.2)
        (nativePositionTrimFamily (fun _ : Unit => t) nativePositionTrimGeometryP ζ
          (fun _ => d^(f/2) • U)) =
      ∑' b, nativePositionPlaneLabelMass κ ρ (R/2) (t.directions b)
        ((ζ⁻¹ ^ (f/2)) • t.measure nativePositionTrimGeometryP (d^(f/2) • U) b) := by
    unfold nativeJetPlaneFamilyMass
    rw [ENNReal.tsum_sigma', tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique]
    rfl
  have hRhs : nativeJetPlaneFamilyMass (fun _ : Unit => f) κ ρ R R (fun _ => dirs) (fun _ => U) =
      nativePositionPlaneLabelMass κ ρ R dirs U := by
    unfold nativeJetPlaneFamilyMass
    rw [tsum_fintype, Fintype.sum_unique]
    rfl
  by_cases hIrr : 3 ≤ f/2 + (ordinaryJetOrder dirs + m)
  · simp only [hIrr, ↓reduceIte]
    have hKeep : trim = .keep hIrr := by
      cases trim <;> first | rfl | omega
    subst hKeep
    have h := nativePositionPlaneIrrelevantCarry_mass_le (I := Unit) (f := fun _ => f) (m := m)
      (dirs := fun _ => dirs) (fun _ => hf) (fun _ => hEven) (fun _ => hIrr) κ ρ R hκ.le hρ hR
      d ζ hDiv (fun _ => U)
    dsimp only at h
    rw [hUnit, hRhs] at h
    exact h
  · simp only [hIrr, ↓reduceIte]
    have h := nativePositionPlaneCarry_trimmedMass_le (I := Unit) (f := fun _ => f) (m := m)
      (dirs := fun _ => dirs) (fun _ => trim) (fun _ => hf) (fun _ => hEven) κ ρ R hκ hρ hR d ζ
      (hDiv.trans (by norm_num)) (fun _ => U) (fun _ => hU)
    rw [hUnit, hRhs] at h
    exact h

section Shell

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
variable (contacts : NativePositionWordLabels C)

/-- The carried plane rows: irrelevant inputs contract by `3/5`, relevant
inputs pay the common trim constant. -/
theorem nativePositionShellRowsP_carry_mass_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U a
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
    ‖ζ⁻¹ * d‖ ≤ 17/16 → (∀ l, IsFiniteMeasure (U m l).variation) →
    (∑' i : I m, ∑' b, nativePositionPlaneLabelMass κ ρ (R/2)
        (new.directions m (.carry i b)) (rows m (.carry i b))) ≤
      (3/5 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R m U +
        32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
          nativePositionPlaneRelevantMass labels κ ρ R m U := by
  intro R new rows d ζ hDiv hU
  have hR : 0 < R := by positivity
  calc
    _ ≤ ∑' i : I m, (if NativePositionIrrelevantLabel labels m i then (3/5 : ℝ≥0∞)
          else 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ)) *
        nativePositionPlaneLabelMass κ ρ R (labels.directions m i) (U m i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact nativePositionPlaneTrim_mass_le (nativePositionCarryTrim labels i) (labels.positive m i)
        (labels.even m i) κ ρ R hκ hρ hR d ζ hDiv (U m i) (hU i)
    _ = _ := by
      unfold nativePositionPlaneIrrelevantMass nativePositionPlaneRelevantMass
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      apply tsum_congr
      intro i
      split_ifs <;> simp

/-- The plane shell mass splits into carried rows, proper unary rows,
connected rows and contacts. -/
theorem nativePositionShellRowsP_mass_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U a
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m l) (rows m l)
    let wick (r : ℕ) := ∑' p : NativePositionShellTuple I m r,
      ∑' l : NativePositionWickBranch labels m p, mass (.wick r p l.1.val l.1.property l.2)
    nativeJetPlaneFamilyMass (new.degree m) κ ρ (R/2) (R/2) (new.directions m) (rows m) =
      (∑' i : I m, ∑' b, mass (.carry i b)) + wick 0 + (∑' n : ℕ, wick (n+1)) +
        nativeJetPlaneFamilyMass (contacts.degree m) κ ρ (R/2) (R/2) (contacts.directions m)
          (nativePositionContactAtoms contacts a m) := by
  intro R new rows mass wick
  have hWick : (∑' r, wick r) = wick 0 + ∑' n : ℕ, wick (n+1) :=
    tsum_eq_zero_add' ENNReal.summable
  change (∑' l, mass l) = _
  rw [nativePositionShellLabel_tsum]
  change (∑' i : I m, ∑' b, mass (.carry i b)) + ((∑' r, wick r) + _) = _
  rw [hWick, ← add_assoc, ← add_assoc]
  rfl

/-- The irrelevant outgoing mass is at most the carried and Wick part,
when the contact labels are relevant. -/
theorem nativePositionShellRowsP_irrelevantMass_le
    (hRel : ∀ m l, ¬ NativePositionIrrelevantLabel contacts m l)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U a
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m l) (rows m l)
    let wick (r : ℕ) := ∑' p : NativePositionShellTuple I m r,
      ∑' l : NativePositionWickBranch labels m p, mass (.wick r p l.1.val l.1.property l.2)
    nativePositionPlaneIrrelevantMass new κ ρ (R/2) m rows ≤
      (∑' i : I m, ∑' b, mass (.carry i b)) + wick 0 + (∑' n : ℕ, wick (n+1)) := by
  intro R new rows mass wick
  have hWick : (∑' r, wick r) = wick 0 + ∑' n : ℕ, wick (n+1) :=
    tsum_eq_zero_add' ENNReal.summable
  have hIte (l : NativePositionShellLabel labels (C := C) m) :
      (if NativePositionIrrelevantLabel new m l then mass l else 0) ≤ mass l := by
    split_ifs <;> simp
  unfold nativePositionPlaneIrrelevantMass
  rw [nativePositionShellLabel_tsum]
  have hContact : (∑' c : C m, if NativePositionIrrelevantLabel new m (.contact c) then
      nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m (.contact c)) (rows m (.contact c))
      else 0) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro c
    simp only [show ¬ NativePositionIrrelevantLabel new m (.contact c) from hRel m c, ↓reduceIte]
  change _ + (_ + (∑' c : C m, if NativePositionIrrelevantLabel new m (.contact c) then
      nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m (.contact c)) (rows m (.contact c))
      else 0)) ≤ _
  rw [hContact, add_zero, add_assoc, ← hWick]
  apply add_le_add
  · exact ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun b => hIte _
  · exact ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun p =>
      ENNReal.tsum_le_tsum fun l => hIte _

/-- The relevant outgoing mass is at most the contact mass: carried and
Wick labels are outputs of Taylor trims, hence irrelevant. -/
theorem nativePositionShellRowsP_relevantMass_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U a
    nativePositionPlaneRelevantMass new κ ρ (R/2) m rows ≤
      nativeJetPlaneFamilyMass (contacts.degree m) κ ρ (R/2) (R/2) (contacts.directions m)
        (nativePositionContactAtoms contacts a m) := by
  intro R new rows
  unfold nativePositionPlaneRelevantMass
  rw [nativePositionShellLabel_tsum]
  have hCarry (i : I m) (b : (nativePositionCarryTrim labels i).Branch) :
      NativePositionIrrelevantLabel new m (.carry i b) :=
    (nativePositionCarryTrim labels i).irrelevant b
  have hWickIrr {r : ℕ} (p : NativePositionShellTuple I m r) (l : NativePositionWickBranch labels m p) :
      NativePositionIrrelevantLabel new m (.wick r p l.1.val l.1.property l.2) :=
    (l.1.val.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)).irrelevant l.2
  simp only [hCarry, hWickIrr, ↓reduceIte, tsum_zero, zero_add]
  unfold nativeJetPlaneFamilyMass
  apply ENNReal.tsum_le_tsum
  intro c
  split_ifs
  · exact zero_le
  · exact le_rfl

end Shell

/-- The local contact labels are relevant. -/
theorem nativePositionLocalWordLabels_not_irrelevant (m : Fin 2) (l : NativePositionLocalLabel m) :
    ¬ NativePositionIrrelevantLabel nativePositionLocalWordLabels m l := by
  unfold NativePositionIrrelevantLabel
  induction m using Fin.cases with
  | zero =>
    rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
    · change ¬ 3 ≤ 2/2 + (ordinaryJetOrder (nativePositionQuadraticContactDirs none) + 0)
      simp [nativePositionQuadraticContactDirs, ordinaryJetOrder]
    · change ¬ 3 ≤ 2/2 + (ordinaryJetOrder (nativePositionQuadraticContactDirs (some (field, axis))) + 0)
      fin_cases field <;>
        simp [nativePositionQuadraticContactDirs, ordinaryJetOrder, Fin.sum_univ_two]
    · change ¬ 3 ≤ 4/2 + (ordinaryJetOrder (fun _ : Fin 4 => ([] : List (Fin 2))) + 0)
      simp [ordinaryJetOrder]
  | succ n =>
    have hn : n = 0 := Subsingleton.elim _ _
    subst n
    change ¬ 3 ≤ 2/2 + (ordinaryJetOrder (fun _ : Fin 2 => ([] : List (Fin 2))) + 1)
    simp [ordinaryJetOrder]

/-- The proper unary portion of the plane shell is bounded by the
incoming sector mass in the degree weight, times the unary factor. -/
theorem nativePositionShellRowsP_unary_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (m : Fin 2)
        (U : NativePositionWords labels) (a : ∀ n, C n → ℂ) (ρ : ℝ), 0 < ρ →
      let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      (∀ l k, (labels.directions m l k).length ≤ 2) →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j U a
      let mass (l : NativePositionShellLabel labels (C := C) m) :=
        nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m l) (rows m l)
      (∑' p : NativePositionShellTuple I m 0,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) ≤
        ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) *
          nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
            (fun l => d^(labels.degree m l/2) • U m l) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ := selectedPositionPlaneProperUnary_trimmedMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I C labels contacts m U a ρ hρ d ζ hReserve hGram hDirs hU
    new rows mass
  let rooted := nativePositionRootedTupleEquiv (I := I) m 0
  rw [← rooted.tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod', nativeJetPlaneFamilyMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tail : Fin 0 → I 0 := Fin.elim0
  rw [tsum_eq_single tail (fun q hq => (hq (funext fun k => k.elim0)).elim)]
  let p : NativePositionShellTuple I m 0 := rooted (l, tail)
  have hSlot (k : Fin 1) : k = 0 := Subsingleton.elim _ _
  have hRow := hUnary i g j hz κ hκ hcap (labels.even m l) (labels.positive m l)
    (nativePositionSourceDegree_le m) (labels.colors m l) (labels.directions m l)
    (hDirs l) (U m l) d ζ ρ hρ hReserve hGram (hU l)
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
      U n (p k), if n = 0 then 1 else (nativeDivisor D g j)⁻¹⟩
  let single : Input :=
    ⟨labels.degree m l, m.val, labels.colors m l, labels.directions m l, U m l, d⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [hSlot k]
    rfl
  let geom := nativePositionShellGeometryP D g j
  let trimGeom := nativePositionTrimGeometryP
  let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let X k := (w k).2.2.2.2.1
    let scale k := (w k).2.2.2.2.2
    if h : src 0 ≤ 1 then
      let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0,k⟩
      let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs h
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (fun l => l.1.val.trimmedCoefficient geom trimGeom 0 dirs keep h X scale 1 ζ l.2)
    else 0
  have hOne : priced (fun _ => single) ≤
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) *
        (ENNReal.ofReal (ρ^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
          R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(labels.degree m l/2)) • U m l).variation) := by
    simpa only [priced, single, dite_eq_left (nativePositionSourceDegree_le m),
      nativePositionPlaneTrimConstant] using hRow
  have hUntrimmed : priced packed = ∑' k : NativePositionWickBranch labels m p,
      mass (.wick 0 p k.1.val k.1.property k.2) := by
    have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
    have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
      nativePositionSourceDegree_le m
    simp only [priced, packed, dite_eq_left hRoot, nativeJetPlaneFamilyMass,
      mass, new, rows, nativePositionPlaneLabelMass, nativePositionShellRowsP,
      nativePositionShellCoefficients, nativePositionShellWordLabels, hFactor]
    rfl
  exact hUntrimmed.symm.le.trans ((congrArg priced hPacked).le.trans hOne)

/-- **One plane shell step on the irrelevant remainder.** The outgoing
irrelevant mass is at most `3/5` of the incoming irrelevant mass, plus
the trim constant times the incoming relevant mass, plus the unary
factor times the incoming mass, plus the connected tree bound. The
outgoing relevant mass is the prescribed contact mass. The constants
`θ Γ κ₀` are chosen before the chart, the coupling and the depth. -/
theorem selectedPositionPlaneShell_irrelevantMass_step
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (a : ∀ n, NativePositionLocalLabel n → ℂ) (m : Fin 2) (ρ A : ℝ), 0 < ρ →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
      ‖ζ⁻¹ * d m‖ ≤ 17/16 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
      let e (n : Fin 2) (l : I n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
      ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U a
      nativePositionPlaneIrrelevantMass new κ ρ (R/2) m rows ≤
          (3/5 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R m U +
          32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
            nativePositionPlaneRelevantMass labels κ ρ R m U +
          ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) *
            nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
              (fun l => d m ^ (labels.degree m l/2) • U m l) +
          64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
            (∑' h, e m h) * (∑' l, e 0 l) ∧
      nativePositionPlaneRelevantMass new κ ρ (R/2) m rows ≤
        nativeJetPlaneFamilyMass (nativePositionLocalWordLabels.degree m) κ ρ (R/2) (R/2)
          (nativePositionLocalWordLabels.directions m)
          (nativePositionContactAtoms nativePositionLocalWordLabels a m) := by
  obtain ⟨Γu, κu, hΓu, hκu, hUn⟩ := nativePositionShellRowsP_unary_mass_le P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hCon⟩ := selectedPositionPlaneConnectedSeries_mass_of_activity P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left _ _), lt_min hκu hκc, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U a m ρ A hρ d ζ hDiv hReserve hGram hTree hDirs hWin
    e hSmall new rows
  have hFin (l : I m) : IsFiniteMeasure (U m l).variation := by
    have : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt
      (hWin m l)
  have hCarry := nativePositionShellRowsP_carry_mass_le labels nativePositionLocalWordLabels
    D g j κ ρ hκ hρ.le U a m hDiv hFin
  have hGramU : Γu ≤ (ρ/4)^2 := (le_max_left _ _).trans hGram
  have hUnary := hUn i g j hz κ hκ (hcap.trans (min_le_left _ _)) labels nativePositionLocalWordLabels
    m U a ρ hρ hReserve hGramU (hDirs m) (hWin m)
  have hTreeC : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γc ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _))
      (by norm_num : (0 : ℝ) ≤ 4))).trans hTree
  have hSeries := hCon i g j hz κ hκ (hcap.trans (min_le_right _ _)) labels U hDirs m ρ A hρ.le
    hTreeC hWin hSmall
  have hRows := nativePositionShellRowsP_connected_mass_le labels nativePositionLocalWordLabels
    D g j κ ρ U a m
  have hIrr := nativePositionShellRowsP_irrelevantMass_le labels nativePositionLocalWordLabels
    nativePositionLocalWordLabels_not_irrelevant D g j κ ρ U a m
  have hFactor : ENNReal.ofReal (512*Γu/ρ^2 * nativePositionPlaneTrimConstant κ) ≤
      ENNReal.ofReal (512*(max Γu Γc)/ρ^2 * nativePositionPlaneTrimConstant κ) := by
    apply ENNReal.ofReal_le_ofReal
    have := nativePositionPlaneTrimConstant_nonneg κ
    gcongr
    exact le_max_left _ _
  refine ⟨hIrr.trans (add_le_add (add_le_add hCarry (hUnary.trans (mul_le_mul' hFactor le_rfl)))
    (hRows.trans hSeries)), ?_⟩
  exact nativePositionShellRowsP_relevantMass_le labels nativePositionLocalWordLabels D g j κ ρ U a m

end TiltedIsing.Impl.Reference.Packet7R1
