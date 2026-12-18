-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapPhysicalSummability
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel

/-! # Empty planar history

The unchanged reference supplies the empty three-stage history on any pattern
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The unchanged planar reference with no defects at any stage. -/
def interfacePlanarEmptyHistory (φ : PlanarFootprintReference) : InterfaceFinitePlanarHistory φ := by
  have ha (i : Fin 3) : AntitoneIn i φ.spin :=
    TiltedIsing.Impl.Hmsos.hmsos_antitone_of_monotone3 φ.monotone i
  have hs (i : Fin 3) : tetris i φ.spin = φ.spin :=
    tetris_eq_self_of_antitone i φ.spin (φ.ends i) (ha i)
  have hv : HasVerticalEnds φ.spin := by
    intro x
    simpa [column, fiber, setCubeCoord] using φ.ends 2 (x.1, x.2, 0)
  have hn := planeNoBubble_of_antitone2_ends (ha 2) hv
  have hadm : AdmissibleOneStep φ.spin :=
    (admissibleOneStep_iff_planeNoBubble _).2 ⟨hn, quotientPlaneNoBubble_surfaceConnected _ hn⟩
  let state : SosFinitePlanarState φ.spin := ⟨φ.spin, by simp⟩
  let lower : SosFinitePlanarHistory φ := {
    intermediate := state
    finalState := state
    spinConstraints := ⟨hs 0, hs 1, ha 1, ha 2, ha 2⟩
    outerDefects := ∅
    outerSeparated := by simp [SosFinitePlanarSeparated]
    outerPatch := by simp [SosFinitePlanarRealizes, state]
    innerDefects := ∅
    innerSeparated := by simp [SosFinitePlanarSeparated]
    innerPatch := by simp [SosFinitePlanarRealizes, state]
  }
  exact {
    lower := lower
    vertical := ∅
    separated := by simp
    interface := ⟨φ.spin, by simp [lower, state]⟩
    admissible := hadm
    patch := by simp [lower, state]
    sorted := hs 2
  }

/-- The common-pattern carrier contains the empty history for every pattern. -/
theorem interfacePlanarPatternHistory_nonempty (φ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) : Nonempty (InterfacePlanarPatternHistory φ P) := by
  refine ⟨⟨interfacePlanarEmptyHistory φ, ?_, ?_⟩⟩
  · intro d
    cases d with
    | inl d => simpa [interfacePlanarEmptyHistory] using d.2
    | inr d =>
      have hd := d.2
      change d.1 ∈ (∅ : Finset _) at hd
      exact (Finset.notMem_empty _ hd).elim
  · intro d
    have hd := d.2
    change d.1 ∈ (∅ : Finset _) at hd
    exact (Finset.notMem_empty _ hd).elim

/-- The common-pattern normalizer is nonzero without an inhabitedness premise. -/
theorem interfacePlanarSwap_normalizer_ne_zero
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (keep : U.family.Label none → Prop) (φ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) :
    (∑' H : InterfacePlanarPatternHistory φ P,
      interfacePerturbedPlanarHistoryWeight U β keep H.1) ≠ 0 := by
  let H := (interfacePlanarPatternHistory_nonempty φ P).some
  have hp : 0 < interfacePerturbedPlanarHistoryWeight U β keep H.1 :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact (hp.trans_le (ENNReal.le_tsum
    (f := fun K : InterfacePlanarPatternHistory φ P => interfacePerturbedPlanarHistoryWeight U β keep K.1)
    H)).ne'

end
end TiltedIsing.Impl.Interface
