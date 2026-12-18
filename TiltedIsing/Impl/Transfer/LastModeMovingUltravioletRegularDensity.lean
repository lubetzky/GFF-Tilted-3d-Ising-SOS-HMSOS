-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumEmbeddedFibre

/-! # Signed reindexing of the regular embedded ultraviolet density -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The signed planar vacuum series restricted to embedded, regular
tuples is exactly the series over the regular rooted torus fibres.
The planar and torus thresholds agree because projection preserves
each input size (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_regularDensity_eq_fibres_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (T : RGTorusShape) (x : HexCoord) (a : ℝ)
    (hs : Summable (fun i => ‖lastMode_movingPlanarVacuumRootTerm Q L M D member x i‖)) :
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let Rooted := {p : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) // q x ∈ witnessFirstStepVacuumCells p}
    let P := {i : WitnessFirstStepEmbeddedVacuumTuple T x //
      ∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < a * (T.scale : ℝ)}
    let R := {p : Rooted // ¬ torusFirstStepImageTorusLarge T a p.val}
    let E (p : R) := torusFirstStep_canonicalTupleFibreEquiv T p.val.val.1 p.val.val.2
    let embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    let fibre (p : R) := ∑' g : {g // embedded (E p g).val},
      lastMode_movingPlanarVacuumRootTerm Q L M D member x (E p g.val).val
    Summable (fun p => ‖fibre p‖) ∧
      (∑' i : P, lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val.val) = ∑' p, fibre p := by
  intro q Rooted P R E embedded fibre
  let project := witnessFirstStepEmbeddedVacuumTuple_project T x
  have hsmall (i : WitnessFirstStepEmbeddedVacuumTuple T x) :
      (∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < a * (T.scale : ℝ)) ↔
        ¬ torusFirstStepImageTorusLarge T a (project i).val := by
    rw [witnessFirstStepEmbeddedVacuumTuple_large_iff]
    push Not
    rfl
  let project' (i : P) : R := ⟨project i.val, (hsmall i.val).mp i.property⟩
  let sigma := Equiv.sigmaFiberEquiv project'
  let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
  let f (i : P) := term i.val.val
  have hval : Function.Injective (fun i : P => i.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hf : Summable (fun i => ‖f i‖) := hs.comp_injective hval
  have hσ := sigma.summable_iff.mpr hf
  have hnorm := (summable_sigma_of_nonneg
    (f := fun i => ‖f (sigma i)‖) (fun _ => norm_nonneg _)).mp hσ
  have hfibre (p : R) :
      ∃ r : {g // embedded (E p g).val} ≃ {i : P // project' i = p},
        ∀ g, f (r g).val = term (E p g.val).val := by
    obtain ⟨e, he⟩ := witnessFirstStepVacuum_embeddedFibreEquiv T x p.val
    let Pet := {i : WitnessFirstStepEmbeddedVacuumTuple T x // project i = p.val}
    let F := {i : P // project' i = p}
    let r : F ≃ Pet :=
      { toFun := fun i => ⟨i.val.val, congrArg Subtype.val i.property⟩
        invFun := fun i =>
          ⟨⟨i.val, (hsmall i.val).mpr (by rw [i.property]; exact p.property)⟩, Subtype.ext i.property⟩
        left_inv := by intro i; rfl
        right_inv := by intro i; rfl }
    exact ⟨e.trans r.symm, fun g => congrArg term (he g)⟩
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hnorm.2
    intro p
    obtain ⟨e, he⟩ := hfibre p
    have hrow := (hnorm.1 p).comp_injective e.injective
    have hn : Summable (fun g : {g // embedded (E p g).val} => ‖term (E p g.val).val‖) :=
      hrow.congr (fun g => congrArg norm (he g))
    apply (norm_tsum_le_tsum_norm hn).trans_eq
    exact (tsum_congr fun g => congrArg norm (he g).symm).trans
      (e.tsum_eq (fun i => ‖f i.val‖))
  refine (sigma.tsum_eq f).symm.trans ((sigma.summable_iff.mpr hf.of_norm).tsum_sigma.trans
    (tsum_congr fun p => ?_))
  obtain ⟨e, he⟩ := hfibre p
  exact (e.tsum_eq (fun i => f i.val)).symm.trans (tsum_congr he)

end TiltedIsing.Impl.Transfer
