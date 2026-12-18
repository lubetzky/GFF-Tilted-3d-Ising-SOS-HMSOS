-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport
public import TiltedIsing.Impl.RG.TorusFirstTreesPatternOccurrences
import TiltedIsing.Impl.RG.FirstTreesSourceOrdering
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic

/-! # The original paired torus word in selected-patch order -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- Reorder the original word using any complete quotient patch support
whose two colour-labelled endpoint ranges come from the original pattern. -/
theorem torusFirstStep_patternWord_perm_patch_of_endpoints
    (T : RGTorusShape) (P : RGTorusPattern T) {n t : ℕ}
    (ST : RGTorusPatchSupport T n t) (hn : n = P.1.card)
    (hB : ∀ i, ∃ j, (ST.black i).val = (rgTorusPatternBlackAt P j).val)
    (hW : ∀ i, ∃ j, (ST.white i).val = (rgTorusPatternWhiteAt P j).val) :
    let B (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.black i).val.1, (0 : Fin 2))
    let W (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.white i).val.1, (1 : Fin 2))
    (torusFirstTreesPatternWord P).Perm (List.ofFn W ++ List.ofFn B) := by
  classical
  intro B W
  have hb (i : Fin n) : B i ∈ torusFirstTreesPatternWord P := by
    obtain ⟨j, he⟩ := hB i
    let e := (rgTorusPatternIndexEquiv P).symm j
    rw [torusFirstTreesPatternWord, List.mem_flatMap]
    refine ⟨e.val, Finset.mem_toList.mpr e.property, ?_⟩
    exact List.mem_cons.mpr (Or.inl (congrArg (fun x : QuotientHexVertex (rgPeriodLattice T.basis) =>
      ((rgBerezinCoordinateIndex T).symm x.1, (0 : Fin 2))) he))
  have hw (i : Fin n) : W i ∈ torusFirstTreesPatternWord P := by
    obtain ⟨j, he⟩ := hW i
    let e := (rgTorusPatternIndexEquiv P).symm j
    rw [torusFirstTreesPatternWord, List.mem_flatMap]
    refine ⟨e.val, Finset.mem_toList.mpr e.property, ?_⟩
    exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (congrArg
      (fun x : QuotientHexVertex (rgPeriodLattice T.basis) =>
        ((rgBerezinCoordinateIndex T).symm x.1, (1 : Fin 2))) he)))
  have hBinj : Function.Injective B := by
    intro i j he
    apply ST.black_injective
    apply Subtype.ext
    exact Prod.ext ((rgBerezinCoordinateIndex T).symm.injective (congrArg Prod.fst he))
      ((ST.black i).property.trans (ST.black j).property.symm)
  have hWinj : Function.Injective W := by
    intro i j he
    apply ST.white_injective
    apply Subtype.ext
    exact Prod.ext ((rgBerezinCoordinateIndex T).symm.injective (congrArg Prod.fst he))
      ((ST.white i).property.trans (ST.white j).property.symm)
  have hnod : (List.ofFn W ++ List.ofFn B).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr hWinj, List.nodup_ofFn.mpr hBinj, ?_⟩
    intro x hx y hy he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd he)
  have hsub : List.Subperm (List.ofFn W ++ List.ofFn B) (torusFirstTreesPatternWord P) :=
    hnod.subperm (by
      intro x hx
      rcases List.mem_append.mp hx with hw' | hb'
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw'
        exact hw i
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb'
        exact hb i)
  have hlen : (List.ofFn W ++ List.ofFn B).length = (torusFirstTreesPatternWord P).length := by
    simp [torusFirstTreesPatternWord, torusFirstTreesPatternEdgeWord, hn, Nat.mul_comm, two_mul]
  obtain ⟨l, hp, hl⟩ := List.subperm_iff.mp hsub
  have h := hl.eq_of_length (hlen.trans hp.length_eq.symm)
  rw [h]
  exact hp.symm

/-- Patch ordering permutes all original labelled endpoints, with the
white block first. The statement applies before any fast/slow decomposition. -/
theorem torusFirstTrees_patternWord_perm_patch
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t) (hn : n = P.1.card)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)) :
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let B (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.black i).val.1, (0 : Fin 2))
    let W (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.white i).val.1, (1 : Fin 2))
    (torusFirstTreesPatternWord P).Perm (List.ofFn W ++ List.ofFn B) := by
  intro ST B W
  apply torusFirstStep_patternWord_perm_patch_of_endpoints T P ST hn
  · intro i
    have hB' := hB.trans (torusFirstTrees_cutOpenBlackOccurrence_range T a b P).symm
    obtain ⟨j, hj⟩ := hB' ▸ (show S.black i ∈ Set.range S.black from ⟨i, rfl⟩)
    use j
    change quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black i)) = _
    rw [← hj, torusFirstTrees_cutOpenBlackOccurrence_quotient]
  · intro i
    have hW' := hW.trans (torusFirstTrees_cutOpenWhiteOccurrence_range T a b P).symm
    obtain ⟨j, hj⟩ := hW' ▸ (show S.white i ∈ Set.range S.white from ⟨i, rfl⟩)
    use j
    change quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white i)) = _
    rw [← hj, torusFirstTrees_cutOpenWhiteOccurrence_quotient]

/-- The complete actual occurrence word may use selected-patch order
after recording its unit phase, for any linear substitution of the fields. -/
theorem torusFirstTrees_patternWord_eq_patchWedges
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t) (hn : n = P.1.card)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (field : (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) → M) :
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let B (i : Fin n) := field ((rgBerezinCoordinateIndex T).symm (ST.black i).val.1, 0)
    let W (i : Fin n) := field ((rgBerezinCoordinateIndex T).symm (ST.white i).val.1, 1)
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ((torusFirstTreesPatternWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
        z • (ExteriorAlgebra.ιMulti ℂ n W * ExteriorAlgebra.ιMulti ℂ n B) := by
  intro ST B W
  obtain ⟨z, hz, he⟩ := firstTreeExteriorWord_perm_phase
    (torusFirstTrees_patternWord_perm_patch T a b P S hn hB hW) field
  refine ⟨z, hz, he.trans ?_⟩
  simp only [List.map_append, List.prod_append, ExteriorAlgebra.ιMulti_apply, List.map_ofFn]
  rfl

end TiltedIsing.Impl.RG
