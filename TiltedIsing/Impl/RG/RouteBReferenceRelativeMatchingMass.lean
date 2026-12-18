-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickPinnedSum
import TiltedIsing.Impl.Reference.LabelTupleInterchange

/-! # Absolute relative mass of a connected sourced lattice matching -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference

/-- Each fixed connected matching has absolute relative mass with an
arbitrary number of retained field slots and an arbitrary pinned child
center. The retained legs stay in their incoming child words. -/
theorem packet9RouteB_relativeFieldMatching_summable_of_childMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {r q f n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f)) (root : Fin r)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin n → Fin r)
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖g.value (a,x) (b,0)‖)) :
    let Child (i : Fin r) :=
      {z : Fin (A.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} ×
        ({l : Fin n // owner l = i} → CoefficientRgEdge)
    let child (i : Fin r) (z : Child i) :=
      U ((item5AllocationSlots owner i).map z.2) (A.words i).length
        (fun l => (z.1.val l).1) (fun l => (z.1.val l).2)
    (∀ i, Summable (fun z => ‖child i z‖)) →
    let I := ((i : Fin r) → Child i) × {x : Fin r → Pt // x root = 0}
    let place (y : I) (l : Fin (q+q+f)) :=
      let z := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (z.1,z.2 + y.2.val (A.owner l))
    Summable (fun y : I => ‖(∏ i, child i (y.1 i)) *
      gaussianMomentCoefficient (jetKernelOneStepCovariance g.value (place y ∘ Fin.castAdd f)) σ‖) := by
  intro Child child hChild I place
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
  let b (e : Fin q) := Fin.castAdd f (Fin.castAdd q (σ e))
  let c (e : Fin q) := Fin.castAdd f (Fin.natAdd q e)
  let Z := (i : Fin r) → Child i
  let off (z : Z) (l : Fin (q+q+f)) := (z (A.owner l)).1.val (A.wordSlot l)
  let F (x : Pt) : ℝ := ∑ a : JetLeg, ∑ b : JetLeg, ‖g.value (a,x) (b,0)‖
  let W (z : Z) := ∏ i, ‖child i (z i)‖
  have hF : Summable F :=
    summable_sum (fun a _ => summable_sum (fun b _ => hLine a b))
  have hF₀ (x : Pt) : 0 ≤ F x := by unfold F; positivity
  have hW₀ (z : Z) : 0 ≤ W z := by unfold W; positivity
  have hW : Summable W := Packet7R1.summable_prod_pi_of_summable
    (fun i z => ‖child i z‖) hChild
  let shift (z : Z) (e : Fin q) := (off z (b e)).2 - (off z (c e)).2
  have h := referenceShiftedProduct_summable G W shift (fun _ => F) hW₀ hW
    (fun _ => hF₀) (fun _ => hF)
  let E : I ≃ DiracAnchoredPositions G × Z := Equiv.prodComm _ _
  apply (h.comp_injective E.injective).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro y
  have hCov (e : Fin q) :
      ‖g.value (place y (b e)) (place y (c e))‖ ≤ F (G.increments y.2 e + shift y.1 e) := by
    let l := place y (b e)
    let t := place y (c e)
    have hDiff : l.2 - t.2 = G.increments y.2 e + shift y.1 e := by
      change ((off y.1 (b e)).2 + y.2.val (A.owner (b e))) -
        ((off y.1 (c e)).2 + y.2.val (A.owner (c e))) =
        (y.2.val (A.owner (b e)) - y.2.val (A.owner (c e))) + _
      unfold shift
      abel
    rw [← hDiff]
    have hTranslate : g.value l t = g.value (l.1,l.2-t.2) (t.1,0) := by
      have hT := g.translate (-t.2) l t
      simpa only [neg_add_cancel, ← sub_eq_add_neg, add_comm (-t.2), sub_self] using hT.symm
    rw [show place y (b e) = l by rfl, show place y (c e) = t by rfl, hTranslate]
    exact (Finset.single_le_sum (f := fun a => ∑ b : JetLeg, ‖g.value (a,l.2-t.2) (b,0)‖)
      (fun _ _ => by positivity) (Finset.mem_univ l.1)).trans'
      (Finset.single_le_sum (f := fun b : JetLeg => ‖g.value (l.1,l.2-t.2) (b,0)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ t.1))
  change _ ≤ W y.1 * ∏ e, F (G.increments y.2 e + shift y.1 e)
  simp only [gaussianMomentCoefficient, jetKernelOneStepCovariance, norm_mul, norm_prod]
  have hSign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  rw [hSign, one_mul]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun e _ => hCov e)) (hW₀ y.1)

/-- The spatial sums of the individual shell lines and of the rooted
incoming child words give an absolute sum on a scalar matching fibre.
All source offsets are included even for a repeated edge or an empty
child subword. -/
theorem packet9RouteB_relativeMatching_summable_of_childMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (n+1) → Fin r)
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖g.value (a,x) (b,0)‖)) :
    let Child (i : Fin r) := Item5ChildAllocation (L := JetLeg) A pivot owner i
    let child (i : Fin r) (z : Child i) :=
      U ((item5AllocationSlots owner i).map z.2) (A.words i).length
        (fun l => (z.1.val l).1) (fun l => (z.1.val l).2)
    (∀ i, Summable (fun z => ‖child i z‖)) →
    let I := ((i : Fin r) → Child i) × {x : Fin r → Pt // x (owner 0) = 0}
    let place (y : I) (l : Fin (q+q+0)) :=
      let z := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (z.1,z.2 + y.2.val (A.owner l))
    Summable (fun y : I => ‖(∏ i, child i (y.1 i)) *
      gaussianMomentCoefficient (jetKernelOneStepCovariance g.value (place y)) σ‖) := by
  exact packet9RouteB_relativeFieldMatching_summable_of_childMass g U A (owner 0) pivot owner σ hc hLine

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
