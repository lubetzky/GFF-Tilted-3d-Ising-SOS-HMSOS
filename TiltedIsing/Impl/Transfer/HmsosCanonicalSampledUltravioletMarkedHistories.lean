-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarks
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
public import TiltedIsing.Impl.RG.TorusFirstTreesPatternOccurrences
import all TiltedIsing.Impl.RG.TorusFirstTreesPatternOccurrences
import Mathlib.Tactic

/-! # Signed histories of the physical source-marked ultraviolet rows -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

/-- The original paired site word for an interaction label or a free-source edge.
Both kinds of labels keep their original edge order (Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def hmsosSampledUVInputWord {T : RGTorusShape}
    {S : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T S) :
    List (Fin (torusFirstStepSiteCount T) × Fin 2) :=
  match p with
  | .inl Q => torusFirstTreesPatternWord Q
  | .inr e => torusFirstTreesPatternEdgeWord e.val

private theorem sampledUVInputWord_even {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T S) : Even (hmsosSampledUVInputWord p).length := by
  cases p with
  | inl Q => simp [hmsosSampledUVInputWord, torusFirstTreesPatternWord,
      torusFirstTreesPatternEdgeWord]
  | inr e => simp [hmsosSampledUVInputWord, torusFirstTreesPatternEdgeWord]

private theorem sampledUVInputWord_product {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T S) :
    ((hmsosSampledUVInputWord p).map fun z =>
      ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector z)).prod = hmsosSampledUVAtom p := by
  cases p with
  | inl Q => exact torusFirstTrees_patternEdgeList_word_product Q.val.toList
  | inr e => simp [hmsosSampledUVInputWord, hmsosSampledUVAtom, rgBerezinExponentAtomValue,
      torusFirstTreesPatternEdgeWord, torusFirstTreesPatternWordVector,
      pair, psiB, psiW, blackVector, whiteVector]

set_option backward.isDefEq.respectTransparency false in
/-- The signed BBF expansion at a physical sampled ultraviolet tuple. The
original Grassmann basis is used on the outgoing fields. The same moving
fast covariance appears in the tree lines and the residual determinant.
The logarithmic factorial and all physical edge weights occur once
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVTupleCoefficient_eq_bbfSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    let words := hmsosSampledUVInputWord ∘ i.2
    let label := firstTreeInputSlotLabel words
    let idx := Prod.fst ∘ label
    let colour j := decide ((label j).2 = 0)
    hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U =
      (((i.1 + 1).factorial : ℂ)⁻¹ *
        ∏ v, torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)) *
      torusFirstStepBBFCoordinateSum (hmsosSampledUVSiteCovariance T y P)
        (firstTreeInputWordFamily words) colour idx idx
        (torusFirstTreesPatternWordVector ∘ label) U := by
  intro words label idx colour
  let n := torusFirstStepSiteCount T
  let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let V := torusFirstTreesPatternWordVector (n := n)
  let C := hmsosSampledUVSiteCovariance T y P
  have hv : firstTreeOriginalFastVectors colour idx idx + (fun j => (0, V (label j))) =
      (fun z => (V z, V z)) ∘ label := by
    funext j
    change (if colour j then blackVector (idx j) else whiteVector (idx j), 0) +
      (0, V (label j)) = (V (label j), V (label j))
    by_cases h : (label j).2 = 0 <;>
      simp [colour, idx, V, torusFirstTreesPatternWordVector, h]
  have ha (v : Fin (i.1 + 1)) :
      (firstTreeInputWordFamily words).insertion
        (firstTreeOriginalFastVectors colour idx idx + (fun j => (0, V (label j)))) v =
      ExteriorAlgebra.map (idₙ.prod idₙ) (hmsosSampledUVAtom (i.2 v)) := by
    rw [hv, firstTreeInputWordFamily_insertion, ← sampledUVInputWord_product (i.2 v),
      map_list_prod, List.map_map]
    have hf : (fun z => ExteriorAlgebra.ι ℂ (V z, V z)) =
        (ExteriorAlgebra.map (idₙ.prod idₙ)) ∘ (fun z =>
          ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector z)) := by
      funext z
      exact (ExteriorAlgebra.map_apply_ι (idₙ.prod idₙ) (V z)).symm
    rw [hf]
    rfl
  have heven := firstTreeInputWordFamily_even words (fun v => sampledUVInputWord_even (i.2 v))
  have hbbf := torusFirstStep_cumulantCoordinate_eq_bbfSum C (firstTreeInputWordFamily words)
    colour idx idx (V ∘ label) U (fun v => torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v))
    heven
  change (monomialBasis _).coord U (gaussianCovarianceJointCumulant C
    (fun v => torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v) •
      (firstTreeInputWordFamily words).insertion
        (firstTreeOriginalFastVectors colour idx idx + (fun j => (0, V (label j)))) v)) = _ at hbbf
  simp only [ha] at hbbf
  unfold hmsosSampledUVTupleCoefficient
  rw [map_smul, smul_eq_mul]
  simp only [map_smul]
  change (((i.1 + 1).factorial : ℂ)⁻¹ * _) = _
  rw [mul_assoc]
  exact congrArg (fun z : ℂ => ((i.1 + 1).factorial : ℂ)⁻¹ * z) hbbf

/-- A tuple with a nonzero source increment contains a physical source edge
on one of its input words. Either endpoint of this edge can root the
spatial sum, even when the outgoing exterior coordinate is the vacuum
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVTupleSource_exists_root_of_ne
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T S) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e ∉ S, A e = 0)
    (hmark : hmsosSampledUVTupleSource p A ≠ hmsosSampledUVTupleSource p 0) :
    ∃ v, ∃ e ∈ S, A e ≠ 0 ∧
      e ∈ torusFirstTreesInputSourceEdges (p v) ∧
      rgTorusEdgeOrbitSupport e ⊆ torusFirstTreesInputSupport (p v) := by
  have he : ∃ v, ∃ e ∈ torusFirstTreesInputSourceEdges (p v), A e ≠ 0 := by
    by_contra! hz
    apply hmark
    unfold hmsosSampledUVTupleSource
    apply Finset.prod_congr rfl
    intro v _
    have hv := hz v
    cases h : p v with
    | inl P =>
      rw [h] at hv
      unfold torusFirstTreesInputSourceFactor rgTorusPatternSourceMultiplier
      exact Finset.prod_congr rfl (fun e he => congrArg Complex.exp (hv e he))
    | inr e =>
      rw [h] at hv
      have hzero := hv e.val (Finset.mem_singleton_self _)
      simp [torusFirstTreesInputSourceFactor, hzero]
  obtain ⟨v, e, he, hne⟩ := he
  refine ⟨v, e, by_contradiction fun hs => hne (hA e hs), hne, he, ?_⟩
  cases h : p v with
  | inl P =>
    rw [h] at he
    change e ∈ P.val at he
    exact fun x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  | inr e' =>
    rw [h] at he
    have heq : e = e'.val := Finset.mem_singleton.mp he
    simp [torusFirstTreesInputSupport, heq]

end TiltedIsing.Impl.Transfer

end
