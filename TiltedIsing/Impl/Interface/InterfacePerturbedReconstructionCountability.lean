-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernel
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness
import TiltedIsing.Impl.Sos.AxisQuotientBridge

/-! # Countable complete histories without bounding transition heights -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private theorem periodicSurface_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PeriodicTorusSurface n Θ₁ Θ₂) := by
  have h : (⋃ M : ℕ, TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M).Countable :=
    Set.countable_iUnion fun M => (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).countable
  have he : (⋃ M : ℕ, TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) =
      {σ | ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M} := by
    ext σ
    simp
  rw [he] at h
  exact h.to_subtype

/-- A third-stage defect is encoded by a countable periodic configuration and
a subset of a finite transverse quotient. Its heights remain part of the
configuration. -/
theorem interfacePerturbedAxisDefect_countable (i : Fin 3) (ref : Cube → Bool) :
    Countable (AxisTorusDefect n Θ₁ Θ₂ i ref) := by
  letI := periodicSurface_countable n Θ₁ Θ₂
  letI := axisSquareTorus_finite n Θ₁ Θ₂ i
  let encode (d : AxisTorusDefect n Θ₁ Θ₂ i ref) :
      PeriodicTorusSurface n Θ₁ Θ₂ × Set (AxisSquareTorus n Θ₁ Θ₂ i) :=
    (⟨d.configuration, ⟨d.periodicBubbleFree.choose, d.periodicBubbleFree.choose_spec.1⟩⟩, d.support)
  apply Function.Injective.countable (f := encode)
  intro a b hab
  have hConfig : a.configuration = b.configuration :=
    congrArg (fun v => v.1.1) hab
  have hSupport : a.support = b.support := congrArg Prod.snd hab
  cases a
  cases b
  cases hConfig
  cases hSupport
  rfl

/-- Entire histories are encoded by their lower history and their finite set of
third-stage states. The final physical interface is fixed by patching those data. -/
theorem interfacePerturbedCompleteHistory_countable :
    Countable (CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) := by
  letI := periodicSurface_countable n Θ₁ Θ₂
  letI : Countable (twoStepHistory n Θ₁ Θ₂ φ hφ) := by
    let f (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : PeriodicTorusSurface n Θ₁ Θ₂ :=
      ⟨h.finalSurface, h.finalPeriodic⟩
    apply Function.Injective.countable (f := f)
    intro H K h
    have hfinal : H.finalSurface = K.finalSurface := congrArg Subtype.val h
    have hintermediate : H.intermediate = K.intermediate := by
      rw [← H.innerTetris, ← K.innerTetris, hfinal]
    exact sosSmallLocality_history_eq_of_surfaces_eq H K hintermediate hfinal
  letI (H : twoStepHistory n Θ₁ Θ₂ φ hφ) :=
    interfacePerturbedAxisDefect_countable (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 2 H.finalSurface
  let encode (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
      Σ H : twoStepHistory n Θ₁ Θ₂ φ hφ, Finset (AxisTorusDefect n Θ₁ Θ₂ 2 H.finalSurface) :=
    ⟨X.lower, X.verticalDefects⟩
  apply Function.Injective.countable (f := encode)
  intro X Y h
  obtain ⟨hLower, hVertical⟩ := Sigma.mk.inj_iff.mp h
  refine interfaceBudgetCompleteHistory_ext X Y hLower hVertical ?_
  rw [X.interfaceIsPatch, Y.interfaceIsPatch]
  cases X
  cases Y
  cases hLower
  cases hVertical
  rfl

/-- Each isolated base state is determined by its complete history. The
component already contains every base object of that history. -/
theorem interfacePerturbedAtom_countable :
    Countable (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) := by
  letI := interfacePerturbedCompleteHistory_countable (hφ := hφ)
  apply Function.Injective.countable (f := InterfaceProposedGroupHistory.history)
  rintro ⟨X, C, hC⟩ ⟨Y, D, hD⟩ h
  change X = Y at h
  subst Y
  obtain ⟨a, ha⟩ := C.nonempty_supp
  have h₁ := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha
  have h₂ := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hD a)
  have he : C = D := h₁.symm.trans h₂
  cases he
  rfl

/-- The full observed group list carrier of the restricted kernel is countable
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The construction retains every atom and all transition data. -/
theorem interfacePerturbedObservedGroups_countable :
    Countable (Finset (Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))) := by
  letI := interfacePerturbedAtom_countable (hφ := hφ)
  infer_instance

end TiltedIsing.Impl.Interface
