-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionTranslate
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import Mathlib.Tactic

/-! # First-shell responses in the original endpoint coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def translateFieldWithPhase (x : Position) : PlaneField →ₗ[ℂ] PlaneField :=
  Finsupp.linearCombination ℂ fun v : Leg => fermiPhase v.2 x • planeFieldAt (v.1 + x, v.2)

private theorem translateFieldWithPhase_at (x : Position) (v : Leg) :
    translateFieldWithPhase x (planeFieldAt v) =
      fermiPhase v.2 x • planeFieldAt (v.1 + x, v.2) := by
  simp [translateFieldWithPhase, planeFieldAt]

private theorem translateFieldWithPhase_bare (x y : Position) :
    translateFieldWithPhase x (bareFieldAt y) = bareFieldAt (y + x) := by
  simp only [bareFieldAt, map_sum, map_smul, translateFieldWithPhase_at, smul_smul,
    fermiPhase_add, mul_assoc]

private theorem topResponseSelection_translate_retained {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (offset : PlaneSlot degree → Position) (t : Fin s → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    let site (b : PlaneSlot degree) := Fin.cases 0 t b.1 + offset b
    let root := site (e 0)
    let rel := planeTopRelativePositions offset (e 0) t
    topResponseSelection (fun b => bareFieldAt (site b)) e F =
      topResponseSelection (fun b => bareFieldAt (rel b)) e
        (F.compLinearMap (fun _ => translateFieldWithPhase root)) := by
  intro site root rel
  unfold topResponseSelection
  dsimp only
  rw [topConnectedPfaffian_eq_rooted offset t (e 0)]
  split_ifs
  · rfl
  · congr 1
    change F (fun i => bareFieldAt (site (e i))) =
      F (fun i => translateFieldWithPhase root (bareFieldAt (rel (e i))))
    apply congrArg (fun u => F u)
    funext i
    change bareFieldAt (site (e i)) =
      translateFieldWithPhase root (bareFieldAt (rel (e i)))
    rw [translateFieldWithPhase_bare]
    change bareFieldAt (site (e i)) = bareFieldAt (site (e i) - root + root)
    rw [sub_add_cancel]

/-- The signed fast part of a placed top child evaluated by an alternating
multilinear response in the original endpoint coordinates of (6.58).
Each ordered retained selection restores its own offset and its retained
Fermi phases. The top contraction remains the complete connected Pfaffian. -/
theorem topFastChild_response_eq_endpointCoords (a : ℝ) {s d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))),
      F (W ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W) :
    let t := topPlacementEquiv endpoints p
    (topFastChildWords a endpoints p).response d F =
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
        ∑ color : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
          let u : TopCanonicalPlacement d := ⟨⟨s, endpoints⟩, e, color, t⟩
          let word := (topContourPlacementDatum endpoints u.2).1.val
          let x := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
          topPlacedCoefficient a u * (∏ i, fermiPhase (word i).2 x) *
            F (fun i => planeFieldAt (translateResolvedWord word x i)) := by
  classical
  intro t
  let degree := fun i => (endpoints i).degree
  let offset (b : PlaneSlot degree) := (endpoints b.1).sites b.2
  let B := ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
    ∏ i, (endpoints i).activity a
  have h := contractFastWords_sum_response (topBareChildAt a endpoints t) d F hF
  change (topFastChildWords a endpoints p).response d F =
    B * ∑ e, topResponseSelection (fun b => bareFieldAt (Fin.cases 0 t b.1 + offset b)) e F at h
  rw [h]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [topResponseSelection_translate_retained offset t e F]
  dsimp only
  rw [topResponseSelection_resolve_colors]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun color _ => ?_
  let u : TopCanonicalPlacement d := ⟨⟨s, endpoints⟩, e, color, t⟩
  let q := (topContourPlacementWord endpoints u.2).val
  let D := planeTopContourWick q
  let word := planeTopContourOutput q
  let x := Fin.cases 0 t (e 0).1 + offset (e 0)
  let G := F (fun i => planeFieldAt (translateResolvedWord word x i))
  have htranslate :
      (F.compLinearMap (fun _ => translateFieldWithPhase x))
        (fun i => planeFieldAt (word i)) =
          (∏ i, fermiPhase (word i).2 x) * G := by
    change F (fun i => translateFieldWithPhase x (planeFieldAt (word i))) = _
    simp only [translateFieldWithPhase_at, F.map_smul_univ, smul_eq_mul, G, translateResolvedWord]
  change B * (if (planeInternalSlots D).isEmpty then 0 else
    planeExternalSign D * planeConnectedPfaffian (dressedLine 0 0) D word *
      (∏ b, constantSiteVector (q.1 b).1 (q.1 b).2) *
        (F.compLinearMap (fun _ => translateFieldWithPhase x)) (fun i => planeFieldAt (word i))) =
      topPlacedCoefficient a u * (∏ i, fermiPhase (word i).2 x) * G
  rw [htranslate, topPlacedCoefficient_eq_ordered,
    show dressedLine 0 0 = planeCovariance 0 0 by simp [dressedLine]]
  change B * (if (planeInternalSlots D).isEmpty then 0 else _) =
    (if (planeInternalSlots D).isEmpty then 0 else _) * _ * _
  split_ifs
  · simp
  · ring

end TiltedIsing.Impl.Reference.GMT17Printed
