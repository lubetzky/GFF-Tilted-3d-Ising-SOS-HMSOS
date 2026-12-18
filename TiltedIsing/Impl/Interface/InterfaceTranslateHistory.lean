-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateDefect

/-! # General cube translation of two-step and complete interface histories

The proof of Proposition 6.19 [`prop:physical-interface-law`] (translation of interfaces), Definition 3.13 [`def:two-step-history`] (two-step
histories), §3.3.3 [`sec:interface-components`] (complete histories).  For a vector `u : Cube` and monotone periodic
references `φ φ'` with `φ'.1 = τ_u φ.1`, every two-step history and every complete history over `φ`
has a translate over `φ'`: all configurations are translated, all defect families are the images of
the defect translations of `Interface/InterfaceTranslateDefect.lean`.  The conclusions of this file are
the explicit descriptions of the translated histories (`interfaceTranslateHistory_interface`, ...).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical

noncomputable section

theorem columnHeight_interfaceTranslate {σ : Cube → Bool} (hEnds : HasFiberEnds 2 σ) (u : Cube)
    (x : ℤ × ℤ) :
    TiltedIsing.columnHeight (physicalInterfaceCubeTranslate u σ) x =
      TiltedIsing.columnHeight σ (x.1 - u.1, x.2 - u.2.1) + u.2.2 := by
  rw [← charge_column_eq_columnHeight (physicalInterfaceCubeTranslate u σ) x]
  change charge (fun z => fiber 2 σ (x.1 - u.1, x.2 - u.2.1, 0) (z - u.2.2)) = _
  rw [charge_shift (fiber 2 σ (x.1 - u.1, x.2 - u.2.1, 0))
    (hEnds (x.1 - u.1, x.2 - u.2.1, 0)) u.2.2]
  rw [charge_column_eq_columnHeight σ (x.1 - u.1, x.2 - u.2.1)]

theorem isGraphConfiguration_interfaceTranslate {σ : Cube → Bool} (hEnds : HasFiberEnds 2 σ)
    (u : Cube) (h : IsGraphConfiguration σ) :
    IsGraphConfiguration (physicalInterfaceCubeTranslate u σ) := by
  intro x z
  rw [columnHeight_interfaceTranslate hEnds]
  change σ ((x.1, x.2, z) - u) = _
  have h1 := h (x.1 - u.1, x.2 - u.2.1) (z - u.2.2)
  change σ (x.1 - u.1, x.2 - u.2.1, z - u.2.2) = _ at h1
  change σ (x.1 - u.1, x.2 - u.2.1, z - u.2.2) = _
  exact h1.trans (Bool.decide_congr (by omega))

theorem isHMSOSSurface_interfaceTranslate {σ : Cube → Bool} (hEnds : HasFiberEnds 2 σ)
    (u : Cube) (h : IsHMSOSSurface σ) :
    IsHMSOSSurface (physicalInterfaceCubeTranslate u σ) := by
  refine ⟨isGraphConfiguration_interfaceTranslate hEnds u h.1, fun x₁ x₂ => ?_⟩
  rw [columnHeight_interfaceTranslate hEnds, columnHeight_interfaceTranslate hEnds]
  have h2 := h.2 (x₁ - u.1) (x₂ - u.2.1)
  have e : x₂ + 1 - u.2.1 = x₂ - u.2.1 + 1 := by omega
  change TiltedIsing.columnHeight σ (x₁ - u.1, x₂ + 1 - u.2.1) + u.2.2 ≤
    TiltedIsing.columnHeight σ (x₁ - u.1, x₂ - u.2.1) + u.2.2
  rw [e]
  omega

theorem antitoneIn_interfaceTranslate {σ : Cube → Bool} (j : Fin 3) (u : Cube)
    (h : AntitoneIn j σ) : AntitoneIn j (physicalInterfaceCubeTranslate u σ) := by
  intro c
  have e : stepCube c j - u = stepCube (c - u) j := by
    fin_cases j <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.sub_def] <;> omega
  change σ (stepCube c j - u) ≤ σ (c - u)
  rw [e]
  exact h (c - u)

theorem isMonotoneSurface_interfaceTranslate {σ : Cube → Bool} (u : Cube)
    (h : IsMonotoneSurface σ) : IsMonotoneSurface (physicalInterfaceCubeTranslate u σ) :=
  ⟨antitoneIn_interfaceTranslate 0 u h.1, antitoneIn_interfaceTranslate 1 u h.2.1,
    antitoneIn_interfaceTranslate 2 u h.2.2⟩

variable {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}

/-- The translate of a two-step history over the translated reference. -/
def interfaceTranslateTwoStep (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) : twoStepHistory n Θ₁ Θ₂ φ' hφ0' where
  outerDefects := interfaceTranslateDefectFamily u hφ h.outerDefects
  outerSupportsNonempty :=
    interfaceTranslateDefectFamily_supportsNonempty u hφ _ h.outerSupportsNonempty
  outerSeparated := interfaceTranslateDefectFamily_separated u hφ _ h.outerSeparated
  intermediate := physicalInterfaceCubeTranslate u h.intermediate
  intermediatePeriodic := by
    obtain ⟨M, hM⟩ := h.intermediatePeriodic
    exact interfaceCubeTranslate_mem_tiltedConfigs hM u
  intermediateHmsos := by
    obtain ⟨M, hM⟩ := h.intermediatePeriodic
    exact isHMSOSSurface_interfaceTranslate
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M _ hM 2) u h.intermediateHmsos
  intermediateIsPatch :=
    (congrArg (physicalInterfaceCubeTranslate u) h.intermediateIsPatch).trans
      (combineAxisDefectFamily_interfaceTranslate u hφ _ h.outerSeparated).symm
  outerTetris := by
    obtain ⟨M, hM⟩ := h.intermediatePeriodic
    rw [interfaceTranslate_tetris hM u 0, h.outerTetris, hφ]
  innerDefects := interfaceTranslateDefectFamily u rfl h.innerDefects
  innerSupportsNonempty :=
    interfaceTranslateDefectFamily_supportsNonempty u rfl _ h.innerSupportsNonempty
  innerSeparated := interfaceTranslateDefectFamily_separated u rfl _ h.innerSeparated
  finalSurface := physicalInterfaceCubeTranslate u h.finalSurface
  finalPeriodic := by
    obtain ⟨M, hM⟩ := h.finalPeriodic
    exact interfaceCubeTranslate_mem_tiltedConfigs hM u
  finalSos := antitoneIn_interfaceTranslate 2 u h.finalSos
  finalIsPatch :=
    (congrArg (physicalInterfaceCubeTranslate u) h.finalIsPatch).trans
      (combineAxisDefectFamily_interfaceTranslate u rfl _ h.innerSeparated).symm
  innerTetris := by
    obtain ⟨M, hM⟩ := h.finalPeriodic
    rw [interfaceTranslate_tetris hM u 1, h.innerTetris]

@[simp] theorem interfaceTranslateTwoStep_intermediate (u : Cube)
    (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1) (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) :
    (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h).intermediate =
      physicalInterfaceCubeTranslate u h.intermediate := rfl

@[simp] theorem interfaceTranslateTwoStep_finalSurface (u : Cube)
    (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1) (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) :
    (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h).finalSurface =
      physicalInterfaceCubeTranslate u h.finalSurface := rfl

/-- The translate of a complete interface history over the translated reference. -/
def interfaceTranslateHistory (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0) : CompleteInterfaceHistory n Θ₁ Θ₂ φ' hφ0' where
  lower := interfaceTranslateTwoStep u hφ X.lower
  verticalDefects := interfaceTranslateDefectFamily u rfl X.verticalDefects
  verticalNonempty :=
    interfaceTranslateDefectFamily_supportsNonempty u rfl _ X.verticalNonempty
  verticalSeparated := interfaceTranslateDefectFamily_separated u rfl _ X.verticalSeparated
  interface := physicalInterfaceCubeTranslate u X.interface
  interfaceAdmissible :=
    (physicalInterfaceCubeTranslateAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) u
      ⟨X.interface, X.interfaceAdmissible⟩).2
  interfaceIsPatch :=
    (congrArg (physicalInterfaceCubeTranslate u) X.interfaceIsPatch).trans
      (combineAxisDefectFamily_interfaceTranslate u rfl _ X.verticalSeparated).symm
  verticalTetris := by
    obtain ⟨M, hM, -⟩ := X.interfaceAdmissible
    rw [interfaceTranslate_tetris hM u 2, X.verticalTetris]
    rfl

@[simp] theorem interfaceTranslateHistory_interface (u : Cube)
    (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0) :
    (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).interface =
      physicalInterfaceCubeTranslate u X.interface := rfl

@[simp] theorem interfaceTranslateHistory_lower (u : Cube)
    (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0) :
    (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower =
      interfaceTranslateTwoStep u hφ X.lower := rfl

/-! ## Statement

Source: the proof of Proposition 6.19 [`prop:physical-interface-law`] (translation of interfaces), Definition 3.13 [`def:two-step-history`]; §3.3.3 [`sec:interface-components`].
Lean: `interfaceTranslateTwoStep u hφ h` and `interfaceTranslateHistory u hφ X` (definitions, no premise
beyond `hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1`; `u : Cube` arbitrary, the references `φ φ'`
and their monotonicity proofs are arguments).  Every field of the structures is proved: defects are the
images under `interfaceTranslateAxisDefect`, patches commute with translation
(`combineAxisDefectFamily_interfaceTranslate`), Tetris commutes
(`interfaceTranslate_tetris`, hypothesis: the configuration is tilted periodic, discharged from the
history), HMSOS, SOS and monotonicity are preserved.  Translation convention:
`tau_u sigma (c) = sigma (c - u)`, a feature at `c` moves to `c + u`.  No constants. -/

end

end TiltedIsing.Impl.Interface

end
