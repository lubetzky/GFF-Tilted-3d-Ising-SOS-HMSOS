-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPinnedHistory
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedHistory
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLift
import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeMeasure
import Mathlib.Tactic

/-! # The exact centered history in its central tree chart -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- In the pinned signed test every selected line can be put in its
central square simultaneously. The central region uses the actual
offset of each selected black–white contraction, and the residual
matrix is evaluated on those same coherent translates. -/
theorem nativeCenteredOccupiedHistory_pinnedIntegral_eq_central
    {n m : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1))
    (root : Fin (n+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let T := (packet7InitialRadius D/2)*L
    let G := ReferenceUVSquareTorus T
    let S := H.1.val
    let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
    let C := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (n+1) // i ≠ root}
    let p := renormalizedAnchorParent A C root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (z : I → G) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let edge (z : I → ℝ × ℝ) (i : I) :=
      if fwd i then z i + (off i - P z (p i)) else P z (p i) + (off i - z i)
    let central := {z : I → ℝ × ℝ | ∀ i, ‖edge z i‖ ≤ T/2}
    let F (z : Fin (n+1) → ℝ × ℝ) :=
      (T : ℂ)^2 * nativeCenteredOccupiedHistoryTest D g w L j x τ S H.2.val pick χ ψ β
        (fun i l => y i l + z i)
    (∫ z : I → G, F (fun i => referenceUV_squareCellLift T (Z z i))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in central, F (P z) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  classical
  intro T G S A C I p k b a off fwd Z P edge central F
  let rank (i : Fin (n+1)) := A.dist i root
  have hr (i : Fin (n+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact C.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases A C root
  let lift (z : I → G) (i : I) := referencePlanar_coherentTreeLift T root rank p hp fwd (Z z) off i.val
  let μ := Measure.pi (fun _ : I => (volume : Measure G))
  let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  have hμ : MeasurePreserving lift μ (ν.restrict central) := by
    convert referencePlanar_measurePreserving_coherentTreeLift T root 0 rank hr p hp off fwd using 2
    ext z
    simp [edge, P, central, referenceUV_squareCellLift_zero, Set.mem_pi,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩
  have hP : Measurable P := Measurable.of_eval fun v => by
    by_cases hv : v ≠ root
    · simpa only [P, dite_eq_left hv] using (measurable_pi_apply (⟨v, hv⟩ : I))
    · simp only [P, dite_eq_right hv]
      exact measurable_const
  have hF : Measurable F :=
    ((occupiedHistory_continuous D g w L j x τ S H.1.property H.2.val pick χ ψ β).measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun _ => measurable_const.add
        (measurable_pi_apply i))).const_mul _
  have hLift (z : I → G) (i : Fin (n+1)) :
      P (lift z) i = referencePlanar_coherentTreeLift T root rank p hp fwd (Z z) off i := by
    by_cases hi : i = root
    · subst i
      simp [P, Z, referencePlanar_coherentTreeLift_root, referenceUV_squareCellLift_zero]
    · simp only [P, dite_eq_left hi, lift]
  have hsame (z : I → G) : F (P (lift z)) =
      F (fun i => referenceUV_squareCellLift T (Z z i)) := by
    let u (i : Fin (n+1)) := referenceUV_squareCellLift T (Z z i)
    let v := P (lift z)
    let k (i : Fin (n+1)) := referenceUV_liftImageIndex T (u i) (v i)
    have hq (i : Fin (n+1)) : referenceUV_toSquareTorus T (v i) =
        referenceUV_toSquareTorus T (u i) := by
      dsimp only [v, u]
      rw [hLift, referencePlanar_coherentTreeLift_quotient, referenceUV_squareCellLift_quotient]
    have hv (i : Fin (n+1)) : v i = u i + referenceUV_imageDisplacement T (k i) :=
      referenceUV_add_image_of_quotient_eq T _ _ (hq i)
    have hy : (fun i l => y i l + v i) = fun i l => match l with
        | .inl l => (y i (.inl l) + u i) + referenceUV_imageDisplacement T (k i)
        | .inr l => Fin.elim0 l := by
      funext i l
      cases l with
      | inl l => simp only [hv, add_assoc]
      | inr l => exact Fin.elim0 l
    have he := occupiedHistory_images D g w L hL j x τ S H.2.val pick χ ψ β
      (fun i l => y i l + u i) (fun i _ => k i)
    dsimp only at he
    rw [Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul] at he
    change F v = F u
    unfold F
    rw [hy]
    exact congrArg ((T : ℂ)^2 * ·) he
  calc
    _ = ∫ z, F (P (lift z)) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun z => (hsame z).symm)
    _ = _ := by
      have hf := integral_map (μ := μ) hμ.measurable.aemeasurable (hF.comp hP).aestronglyMeasurable
      rw [hμ.map_eq] at hf
      exact hf.symm

end TiltedIsing.Impl.Reference.Packet7R1
