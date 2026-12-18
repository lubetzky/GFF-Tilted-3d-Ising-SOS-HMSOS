-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness
public import TiltedIsing.Impl.Sos.SmallLocalityStateEquiv
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Lifting actual two-step histories to one embedded sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The domain is the actual `twoStepHistory` carrier, with
both of its unordered defect families. Its lift changes only the selected
sheet, uses the original reference outside that sheet, and determines the
whole history uniquely, including its reference-dependent inner family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Descend an actual periodic surface to its physical quotient. The cutoff
is existential and does not become a new parameter of a history. -/
def sosSmallLocality_surfaceSpin (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool :=
  sosPhysicalQuotientSpin _ φ.1 (by
    intro x γ hγ
    obtain ⟨p, rfl⟩ := hγ
    exact tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec φ.2) p x)

@[simp] theorem sosSmallLocality_surfaceSpin_mk
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (c : Cube) :
    sosSmallLocality_surfaceSpin φ (QuotientAddGroup.mk c) = φ.1 c := rfl

/-- Histories whose actual intermediate and final surfaces change only in
the projected physical patch. This is a restriction of the history
carrier, not a replacement by a spin-only model. -/
def SosEmbeddedHistory (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (S : Set Cube) :=
  {h : twoStepHistory n Θ₁ Θ₂ φ hφ // ∀ c : Cube,
    (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S →
      h.intermediate c = φ.1 c ∧ h.finalSurface c = φ.1 c}

/-- The two quotient states of an actual localized history, before lifting.
They are both read relative to the same original reference. -/
def sosSmallLocality_historyQuotientStates
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (h : SosEmbeddedHistory φ hφ S) :
    LocalCopy.QuotientState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S ×
    LocalCopy.QuotientState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S :=
  (⟨sosSmallLocality_surfaceSpin ⟨h.1.intermediate, h.1.intermediatePeriodic⟩, by
      intro q hq
      induction q using Quotient.inductionOn with
      | h c => exact (h.2 c hq).1⟩,
    ⟨sosSmallLocality_surfaceSpin ⟨h.1.finalSurface, h.1.finalPeriodic⟩, by
      intro q hq
      induction q using Quotient.inductionOn with
      | h c => exact (h.2 c hq).2⟩)

/-- Lift the actual two surfaces together, retaining the original reference
on all other translated sheets. The inner target is this lifted intermediate. -/
def sosSmallLocality_historyLiftStates
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (h : SosEmbeddedHistory φ hφ S) :
    LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S ×
    LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S :=
  (LocalCopy.lift _ _ _ (sosSmallLocality_historyQuotientStates h).1,
    LocalCopy.lift _ _ _ (sosSmallLocality_historyQuotientStates h).2)

/-- Copying the lifted pair recovers the actual quotient states exactly. -/
theorem sosSmallLocality_historyLiftStates_copy
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (h : SosEmbeddedHistory φ hφ S) :
    (LocalCopy.copy _ _ S (sosSmallLocality_historyLiftStates h).1,
      LocalCopy.copy _ _ S (sosSmallLocality_historyLiftStates h).2) =
      sosSmallLocality_historyQuotientStates h := by
  exact Prod.ext
    ((LocalCopy.equiv _ _ S hS).apply_symm_apply _)
    ((LocalCopy.equiv _ _ S hS).apply_symm_apply _)

/-- Equal lifted states recover equal actual families and hence equal
histories. The proof identifies the intermediate before comparing inner data. -/
theorem sosSmallLocality_historyLiftStates_injective
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} {S : Set Cube}
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S) :
    Function.Injective (sosSmallLocality_historyLiftStates (φ := φ) (hφ := hφ) (S := S)) := by
  intro h k he
  have hq : sosSmallLocality_historyQuotientStates h = sosSmallLocality_historyQuotientStates k := by
    rw [← sosSmallLocality_historyLiftStates_copy hS h,
      ← sosSmallLocality_historyLiftStates_copy hS k, he]
  apply Subtype.ext
  apply sosSmallLocality_history_eq_of_surfaces_eq h.1 k.1
  · funext c
    exact congrFun (congrArg Subtype.val (congrArg Prod.fst hq)) (QuotientAddGroup.mk c)
  · funext c
    exact congrFun (congrArg Subtype.val (congrArg Prod.snd hq)) (QuotientAddGroup.mk c)

private theorem historyLift_graph_antitone (σ : Cube → Bool) (hg : IsGraphConfiguration σ) :
    AntitoneIn 2 σ := by
  intro c
  change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ c
  rw [hg (c.1, c.2.1) (c.2.2 + 1), hg (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
    simp [hz, hz']
  · simp [hz]

/-- Actual histories satisfy the source sorting equations and all retained
coordinate monotonicities on their full physical covers. -/
theorem sosSmallLocality_actualHistory_spinConstraints
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    SosLocalHistorySpinConstraints φ.1 h.intermediate h.finalSurface := by
  refine ⟨h.outerTetris, h.innerTetris, ?_,
    historyLift_graph_antitone _ h.intermediateHmsos.1, h.finalSos⟩
  intro c
  have hm := h.intermediateHmsos.2 c.1 c.2.1
  change h.intermediate (c.1, c.2.1 + 1, c.2.2) ≤ h.intermediate c
  rw [h.intermediateHmsos.1 (c.1, c.2.1 + 1) c.2.2,
    h.intermediateHmsos.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight h.intermediate (c.1, c.2.1 + 1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight h.intermediate (c.1, c.2.1) :=
      lt_of_lt_of_le hz hm
    simp [hz, hz']
  · simp [hz]

/-- The lifted pair of an actual history satisfies the actual successive
sorting equations and retained orders. In particular the second equation
has the lifted intermediate as target, with no periodicity assumption on it. -/
theorem sosSmallLocality_historyLiftStates_spinConstraints
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (h : SosEmbeddedHistory φ hφ S) :
    SosLocalHistorySpinConstraints φ.1
      (sosSmallLocality_historyLiftStates h).1.1
      (sosSmallLocality_historyLiftStates h).2.1 := by
  let p := sosSmallLocality_historyLiftStates h
  have he := sosSmallLocality_historyLiftStates_copy (hT.mono hST) h
  have hends : ∀ j : Fin 3, HasFiberEnds j φ.1 :=
    fun j => hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) j
  have hmono (j : Fin 3) : AntitoneIn j φ.1 := by
    fin_cases j
    · exact hφ.1
    · exact hφ.2.1
    · exact hφ.2.2
  have hf : ∀ j : Fin 3, ∀ y, sosSmallLocality_surfaceSpin φ
      (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ sosSmallLocality_surfaceSpin φ y :=
    fun j => (sosSmallLocality_pullback_antitone_iff n Θ₁ Θ₂ _ j).mp (hmono j)
  have hsorted : ∀ j : Fin 3, tetris j φ.1 = φ.1 :=
    fun j => tetris_eq_self_of_antitone j φ.1 (hends j) (hmono j)
  apply (sosSmallLocality_copy_historySpinConstraints_iff n Θ₁ Θ₂
    (sosSmallLocality_surfaceSpin φ) S T hS hST hT V hSV hV hnb hf hends hsorted p.1 p.2).mp
  have hHp := congrArg Prod.fst he
  have hFp := congrArg Prod.snd he
  change LocalCopy.copy _ _ S p.1 = _ at hHp
  change LocalCopy.copy _ _ S p.2 = _ at hFp
  rw [hHp, hFp]
  exact sosSmallLocality_actualHistory_spinConstraints h.1

end
end TiltedIsing.Impl.Sos
end
