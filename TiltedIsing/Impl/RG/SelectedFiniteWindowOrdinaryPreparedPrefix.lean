-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBudgetedSuccessor
import Mathlib.Tactic

/-! # Finite-prefix induction for the signed ordinary prepared table -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The ordinary table on the common contraction carrier. The ordinary
allocation only reads its zero-source sector. -/
@[expose] noncomputable def finiteWindowOrdinaryAsPlaneWords
    (v : ∀ y : SectorWord 0, VM y.1 0) : SelectedPlaneWords :=
  fun f m => match m with
    | 0 => fun β χ => v ⟨f,β,χ⟩
    | _+1 => fun _ _ => 0

/-- The ordinary induction keeps both budgets, the contact atoms,
and the signed reconstruction of the actual receiving mask. -/
@[expose] noncomputable def FiniteWindowOrdinaryPreparedRows
    (w : Window) (g : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (κ ρ : ℝ) (j : ℕ) (B A : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0) : Prop := by
  classical
  exact
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let d (y : SectorWord 0) := selectedPlaneDirections ∘ y.2.1
    let mass := nativeJetFamilyMassAt (fun y : SectorWord 0 => y.1) T κ ρ R R d
    let irr (y : SectorWord 0) := 3 ≤ y.1/2 + ordinaryJetOrder (d y)
    let Q := nativeReceivingLowModeProjection c w.L j
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J 0 j))
    let b := basis (irDim c w.L)
    mass v ≤ B+A ∧
    mass (fun y => if irr y then v y else 0) ≤ B ∧
    mass (fun y => if irr y then 0 else v y) ≤ A ∧
    (∀ y, ¬ irr y → v y = VectorMeasure.dirac 0 (v y Set.univ)) ∧
    ∀ u, HasSum (fun p : SelectedScalarInputWord => b.coord u (Q (finiteWindowTransferWord w
      (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) (b.coord u (Q X))

/-- The remaining numerical and signed-log inputs at the actual ordinary
step, indexed by the incoming table being propagated. -/
@[expose] noncomputable def FiniteWindowOrdinaryStepBudgets
    (w : Window) (g : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (κ ρ : ℝ) (j : ℕ) (B A : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  let V := packet9PilotAmplitudeHistory w g J 0
  let z := zAt w g j
  let z' := zAt w g (j+1)
  let P := packet7C3Parameters w.D
  let X := gmt20NativeShellInput P c w.L z (logNormalized (V j))
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  let U := finiteWindowOrdinaryAsPlaneWords v
  let labels := nativePositionLocalWordLabels
  scalarPart (V j) ≠ 0 ∧ scalarPart (V (j+1)) ≠ 0 ∧
  Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) (substitute X) n)‖) ∧
  (∑' r, finiteWindowGroupedCutMass (r := r) w g j κ ρ R R U Fin.elim0 Fin.elim0) < ⊤ ∧
  ‖(1+z')⁻¹‖ ≤ 2 ∧ finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤ B ∧
  nativeJetFamilyMassAt (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
    (fun l => VectorMeasure.dirac 0 (finiteWindowGroupedOrdinaryRestoredAmplitude w g j U l -
      finiteWindowKineticContacts z' 0 l)) ≤ A

/-- One ordinary step produces the same invariant at the outgoing half
radius, using the signed read and mass of the incoming table. -/
theorem finiteWindowOrdinaryPreparedRows_succ_of_stepBudgets
    (w : Window) (g : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (j : ℕ) {B A B' A' : ℝ≥0∞}
    (hB : B < ⊤) (hA : A < ⊤) (hB' : B' < ⊤) (hA' : A' < ⊤)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (v : ∀ y : SectorWord 0, VM y.1 0)
    (hIn : FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v)
    (hStep : FiniteWindowOrdinaryStepBudgets w g J κ ρ j B' A' v) :
    ∃ v', FiniteWindowOrdinaryPreparedRows w g J κ ρ (j+1) B' A' v' := by
  classical
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRT := mul_pos hR hT
  have hHalf := mul_pos (half_pos hR) hT
  dsimp only [T,R] at hRT hHalf
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨hRT⟩
  let : Fact (0 < (R/2)*T) := ⟨hHalf⟩
  have hMass : nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ R R
      (fun y => selectedPlaneDirections ∘ y.2.1) v < ⊤ := by
    have h := hIn.1.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩)
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT] using h
  have hFin (f : ℕ) (β : Fin f → SelectedPlaneLeg) (_ : Even f) (hf : 0 < f) :
      IsFiniteMeasure ((finiteWindowOrdinaryAsPlaneWords v) f 0 β Fin.elim0).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ hR hf
      (selectedPlaneDirections ∘ β) (v ⟨f,β,Fin.elim0⟩)
      ((ENNReal.le_tsum (f := fun y : SectorWord 0 => nativeJetMass T κ ρ R R
        (selectedPlaneDirections ∘ y.2.1) (v y)) ⟨f,β,Fin.elim0⟩).trans_lt hMass)
  obtain ⟨hVac,hVac',hLog,hCut,hDiv,hBranch,hContact⟩ := hStep
  obtain ⟨v',hTotal,hIrr,hLocal,hAtomic,hRead⟩ :=
    finiteWindowGroupedOrdinaryPrepared_of_splitMass_and_vacuum w g j κ ρ hκ hρ
      (finiteWindowOrdinaryAsPlaneWords v) J hModes B' A' hB' hA' hVac hVac'
      hLog hFin hIn.2.2.2.2 hCut hDiv hBranch
      (by simpa only [nativeJetFamilyMassAt, dite_eq_left hHalf] using hContact)
  have hScale : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  refine ⟨v', ?_⟩
  unfold FiniteWindowOrdinaryPreparedRows
  simp only [hScale, R, nativeJetFamilyMassAt, dite_eq_left hHalf]
  exact ⟨hTotal, hIrr, hLocal, hAtomic, hRead⟩

/-- The ordinary signed tables, separated masses and contact atomicity
hold through a finite prefix whenever the seed and the actual one-step
budgets are supplied on that prefix. -/
theorem finiteWindowOrdinaryPreparedPrefix_of_seed_and_stepBudgets
    (w : Window) (g : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (n : ℕ) (B A : ℕ → ℝ≥0∞)
    (hB : ∀ j ≤ n, B j < ⊤) (hA : ∀ j ≤ n, A j < ⊤)
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    (∃ v, FiniteWindowOrdinaryPreparedRows w g J κ ρ 0 (B 0) (A 0) v) →
    (∀ j < n, ∀ v, FiniteWindowOrdinaryPreparedRows w g J κ ρ j (B j) (A j) v →
      FiniteWindowOrdinaryStepBudgets w g J κ ρ j (B (j+1)) (A (j+1)) v) →
    ∀ j ≤ n, ∃ v, FiniteWindowOrdinaryPreparedRows w g J κ ρ j (B j) (A j) v := by
  intro hSeed hStep j
  induction j with
  | zero => intro _; exact hSeed
  | succ j ih =>
    intro hj
    have h := Nat.le_of_succ_le hj
    obtain ⟨v,hv⟩ := ih h
    exact finiteWindowOrdinaryPreparedRows_succ_of_stepBudgets w g J κ ρ hκ hρ j
      (hB j h) (hA j h) (hB (j+1) hj) (hA (j+1) hj) hModes v hv
      (hStep j (Nat.lt_of_succ_le hj) v hv)

/-- One physical tail supports the whole prefix. The step budget is
tested on the incoming table selected by the induction at that window. -/
theorem finiteWindowOrdinaryPreparedPrefix_eventually_of_seed_and_stepBudgets
    {ι : Type*} (l : Filter ι) (w : ι → Window)
    (g : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (n : ℕ) (B A : ℕ → ℝ≥0∞)
    (hB : ∀ j ≤ n, B j < ⊤) (hA : ∀ j ≤ n, A j < ⊤)
    (hModes : ∀ᶠ x in l, irModes (packet7InitialRadius (w x).D) (w x).L ⊆
      irModes (gmt20NativeUVRadius (w x).M) (w x).L)
    (hSeed : ∀ᶠ x in l, ∃ v, FiniteWindowOrdinaryPreparedRows (w x) g J κ ρ 0 (B 0) (A 0) v)
    (hStep : ∀ j < n, ∀ᶠ x in l, ∀ v, FiniteWindowOrdinaryPreparedRows (w x) g J κ ρ j (B j) (A j) v →
      FiniteWindowOrdinaryStepBudgets (w x) g J κ ρ j (B (j+1)) (A (j+1)) v) :
    ∀ᶠ x in l, ∀ j ≤ n, ∃ v, FiniteWindowOrdinaryPreparedRows (w x) g J κ ρ j (B j) (A j) v := by
  have hAll := (eventually_all (ι := Fin n)).2 fun j => hStep j.val j.isLt
  filter_upwards [hModes,hSeed,hAll] with x hm hs ht
  exact finiteWindowOrdinaryPreparedPrefix_of_seed_and_stepBudgets (w x) g J κ ρ hκ hρ n
    B A hB hA hm hs (fun j hj => ht ⟨j,hj⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
