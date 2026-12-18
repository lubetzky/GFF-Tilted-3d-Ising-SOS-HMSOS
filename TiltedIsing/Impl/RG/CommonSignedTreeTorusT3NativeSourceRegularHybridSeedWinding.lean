-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumSignedTable
import Mathlib.Tactic

/-! # Signed field-free winding readouts for an arbitrary source seed

The canonical signed winding readouts (`hmsosSampledShell_vacuumWindingTaylorHistory`,
`…Colour`, `…Coefficient`) evaluate their marked children through the first-step
source field `coefficientRgFirstStepSourceField w D.shell.p` of a planar kernel `w`.
The native member uses a different (corrected) seed, `Packet8NativeTrajectoryAt.sourceField`.

This file restates the three readouts with the seed as a parameter
`δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel`.
Each body is the canonical body with the marked child read from `δ₀`; nothing else
changes. The `…_firstStep` lemmas prove, by `rfl`, that the canonical readouts are
the instances `δ₀ E = coefficientRgFirstStepSourceField w D.shell.p`, so the port is
faithful. The colour decomposition of the coefficient is re-proved for any seed.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The running child of a fixed Taylor allocation, for an arbitrary source seed.
The empty allocation reads the source-free input; a nonempty one reads the
intrinsic Taylor coefficient of the source field difference evolved from `δ₀`. -/
@[expose] noncomputable def sourceRGSeedMixedRunningChild
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (j : ℕ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg)
    (x : Fin f → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) : ℂ :=
  if mask α then
    if m = 0 then (sourceRGSourceFreeInput D g H V j).value f α x
    else coefficientRgSourceTupleReadout (fun E A =>
      sourceRGSourceFieldDifference D g H V (δ₀ E) j A f α x) e
  else 0

/-- The signed field-free history at a fixed positive Taylor allocation, for an
arbitrary source seed. Same body as `hmsosSampledShell_vacuumWindingTaylorHistory`. -/
@[expose] noncomputable def hmsosSampledShell_seedWindingTaylorHistory
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let pins := Finset.univ.image owner
    let Image := {δ : Fin (r + 1) → Γ // δ (owner 0) = 0 ∧ ∀ i ∉ pins, δ i = 0}
    HmsosSampledShellWindingPart → X → Image → ℂ :=
  fun part z δ =>
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let s := infraredScale D.shell j
    let pins := Finset.univ.image owner
    let child (i : Fin (r + 1)) :=
      let label := (Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm
      let word (k : Fin (d.family.words i).length) := z ((d.family.words i).get k)
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun α x => sourceRGSeedMixedRunningChild D g H V δ₀ j (d.mask i) α x
          (fun k => e (label k).val))
        (fun k => (word k).1)
        (fun k => match part with
          | .principal => (word k).2
          | .long => (word k).2 - (δ.val i).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D (g j)).value l v
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
    let fast (i : Fin (q + q)) := z (Fin.castAdd n i)
    let C := jetKernelOneStepCovariance J (fun i => ((fast i).1, ((fast i).2 : Q[Γ])))
    let C₀ := jetKernelOneStepCovariance G fast
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let factor := (((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ) ^ 2) ^ q) *
      sourceRGWickHistorySign d.family h
    let lines := contractionCovarianceProduct C₀ h.2.val
    match part with
    | .principal => (factor * ∏ i, child i) * (lines * (I C - I C₀))
    | .long => if ∃ i ∈ pins, δ.val i ≠ 0 then (factor * ∏ i, child i) * (lines * I C) else 0

/-- One field-free colour of the signed Taylor readout, for an arbitrary seed.
Same body as `hmsosSampledShell_vacuumWindingTaylorColour`. -/
@[expose] noncomputable def hmsosSampledShell_seedWindingTaylorColour
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m r : ℕ}
    (e : Fin (m + 1) → CoefficientRgEdge) (t : SourceRGVacuumColorDatum (r + 1)) : ℂ :=
  ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
    ∑ owner : Fin (m + 1) → Fin (r + 1),
      let mult := (∏ i : Fin (r + 1),
        ((Fintype.card {k : Fin (m + 1) // owner k = i}).factorial : ℂ)) / ((m + 1).factorial : ℂ)
      let cell := hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cGram t h e owner
      mult * (match part with
        | .principal => ∑' z, cell .principal z ⟨0, rfl, fun _ _ => rfl⟩
        | .long => ∑' p, Function.uncurry (cell .long) p)

/-- The retained scalar winding coefficient, for an arbitrary seed. Same body as
`hmsosSampledShell_vacuumWindingTaylorCoefficient`. -/
@[expose] noncomputable def hmsosSampledShell_seedWindingTaylorCoefficient
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m : ℕ} (d : ℕ)
    (e : Fin (m + 1) → CoefficientRgEdge) (r : ℕ) : ℂ :=
  ∑' t : SourceRGVacuumColorDatum (r + 1),
    if ∀ i, t.degree i + 2 ≤ 2 * d then
      ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
        ∑ owner : Fin (m + 1) → Fin (r + 1),
          let mult := (∏ i : Fin (r + 1),
            ((Fintype.card {k : Fin (m + 1) // owner k = i}).factorial : ℂ)) / ((m + 1).factorial : ℂ)
          let cell := hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cGram t h e owner
          mult * (match part with
            | .principal => ∑' z, cell .principal z ⟨0, rfl, fun _ _ => rfl⟩
            | .long => ∑' p, Function.uncurry (cell .long) p)
    else 0

section FirstStep

variable [LinearOrder FieldOccurrence]

/-- The first-step seed of a planar kernel `w`, as a seed family. -/
noncomputable abbrev sourceRGFirstStepSeed (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) :
    (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel :=
  fun E => coefficientRgFirstStepSourceField w p (F := E)

theorem sourceRGSeedMixedRunningChild_firstStep
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg)
    (x : Fin f → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) :
    sourceRGSeedMixedRunningChild D g H V (sourceRGFirstStepSeed w D.shell.p) j mask α x e =
      sourceRGMixedRunningChild D g H V w j mask α x e := rfl

theorem hmsosSampledShell_seedWindingTaylorHistory_firstStep
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    hmsosSampledShell_seedWindingTaylorHistory Γ D g H V (sourceRGFirstStepSeed w D.shell.p)
        τ j ρ cGram d h e owner =
      hmsosSampledShell_vacuumWindingTaylorHistory Γ D g H V w τ j ρ cGram d h e owner := rfl

theorem hmsosSampledShell_seedWindingTaylorColour_firstStep
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m r : ℕ}
    (e : Fin (m + 1) → CoefficientRgEdge) (t : SourceRGVacuumColorDatum (r + 1)) :
    hmsosSampledShell_seedWindingTaylorColour Γ D g H V (sourceRGFirstStepSeed w D.shell.p)
        τ j ρ cGram part e t =
      hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V w τ j ρ cGram part e t := rfl

theorem hmsosSampledShell_seedWindingTaylorCoefficient_firstStep
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m : ℕ} (d : ℕ)
    (e : Fin (m + 1) → CoefficientRgEdge) (r : ℕ) :
    hmsosSampledShell_seedWindingTaylorCoefficient Γ D g H V (sourceRGFirstStepSeed w D.shell.p)
        τ j ρ cGram part d e r =
      hmsosSampledShell_vacuumWindingTaylorCoefficient Γ D g H V w τ j ρ cGram part d e r := rfl

end FirstStep

/-- The seed winding coefficient is the sum over the numbered retained degrees
and compatible ordered colours (seed version of
`hmsosSampledShell_vacuumWindingTaylorCoefficient_eq_sum_colour`). -/
theorem hmsosSampledShell_seedWindingTaylorCoefficient_eq_sum_colour
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (ρ cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {m : ℕ} (d : ℕ)
    (e : Fin (m + 1) → CoefficientRgEdge) (r : ℕ) :
    hmsosSampledShell_seedWindingTaylorCoefficient Γ D g H V δ₀ τ j ρ cGram part d e r =
      ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1),
        hmsosSampledShell_seedWindingTaylorColour Γ D g H V δ₀ τ j ρ cGram part e
          ((hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d) p).val := by
  let keep (t : SourceRGVacuumColorDatum (r + 1)) : Prop := ∀ i, t.degree i + 2 ≤ 2 * d
  let f := hmsosSampledShell_seedWindingTaylorColour Γ D g H V δ₀ τ j ρ cGram part e (r := r)
  let eqv := hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d
  have hIndicator (t : SourceRGVacuumColorDatum (r + 1)) :
      (if keep t then f t else 0) = {t | keep t}.indicator f t := by
    by_cases ht : keep t
    · rw [ite_eq_left ht, Set.indicator_of_mem (show t ∈ {t | keep t} from ht)]
    · rw [ite_eq_right ht, Set.indicator_of_notMem (show t ∉ {t | keep t} from ht)]
  have hRestrict :
      (∑' t : SourceRGVacuumColorDatum (r + 1), if keep t then f t else 0) =
        ∑ p : HmsosSampledShellVacuumRetainedIndex d (r + 1), f (eqv p).val := by
    calc
      _ = ∑' t : Subtype keep, f t.val :=
        (tsum_congr hIndicator).trans (tsum_subtype {t | keep t} f).symm
      _ = _ := (eqv.tsum_eq (fun t : Subtype keep => f t.val)).symm.trans (tsum_fintype _)
  unfold hmsosSampledShell_seedWindingTaylorCoefficient
  exact hRestrict

end TiltedIsing.Impl.RG

