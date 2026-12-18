-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumFibre

/-! # The embedded and rooted part of the canonical ultraviolet tuple fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The canonical ordered fibre of a torus tuple restricts to planar
lifts whose complete cell footprint embeds and contains the chosen
absolute root. This is the precise carrier of the principal embedded
subseries at that torus tuple (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepVacuum_embeddedFibreEquiv (T : RGTorusShape) (x : HexCoord)
    (p : {p : FirstTreeInputTupleIndex
        (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) //
          QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈ witnessFirstStepVacuumCells p}) :
    let E := torusFirstStep_canonicalTupleFibreEquiv T p.val.1 p.val.2
    let embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    ∃ F : {g // embedded (E g).val} ≃
        {i : WitnessFirstStepEmbeddedVacuumTuple T x //
          witnessFirstStepEmbeddedVacuumTuple_project T x i = p},
      ∀ g, (F g).val.val = (E g.val).val := by
  intro E embedded
  let A := {g // embedded (E g).val}
  let B := {i : WitnessFirstStepEmbeddedVacuumTuple T x //
    witnessFirstStepEmbeddedVacuumTuple_project T x i = p}
  have lift (i : B) : ∃ hi, torusFirstStepCanonicalTupleProject T i.val.val hi = p.val :=
    ⟨witnessFirstStepEmbeddedVacuumTuple_injOn T x i.val,
      congrArg Subtype.val i.property⟩
  let forward (g : A) : B := by
    let i : WitnessFirstStepEmbeddedVacuumTuple T x := ⟨(E g.val).val, g.property⟩
    refine ⟨i, Subtype.ext ?_⟩
    obtain ⟨hi, hproj⟩ := (E g.val).property
    exact hproj
  let backward (i : B) : A := by
    let j := E.symm ⟨i.val.val, lift i⟩
    refine ⟨j, ?_⟩
    change embedded (E (E.symm ⟨i.val.val, lift i⟩)).val
    rw [E.apply_symm_apply]
    exact i.val.property
  refine ⟨⟨forward, backward, ?_, ?_⟩, fun _ => rfl⟩
  · intro g
    apply Subtype.ext
    apply E.injective
    change E (E.symm _) = _
    rw [E.apply_symm_apply]
  · intro i
    apply Subtype.ext
    apply Subtype.ext
    change (E (E.symm ⟨i.val.val, lift i⟩)).val = i.val.val
    rw [E.apply_symm_apply]

end TiltedIsing.Impl.Transfer
