-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedRowVolume
public import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeMeasure
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import Mathlib.Tactic

/-! # Coherent central coordinates for the occupied shell rows -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- For fixed incoming relative positions, one coherent lift suffices for
all lines and slow probes of a signed occupied row. The individual vertex
lift changes have sign one because each input has even field degree. -/
theorem packet7C3OccupiedSignedRow_pinned_integral_eq_coherent
    {n m t : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (A : GaussianOccurrenceFamily (Fin (n+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (hf : ∀ i, Even (f i)) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool) :
    let T := s*L
    let I := {i : Fin (n+1) // i ≠ root}
    let extend (y : I → ℝ × ℝ) (i : Fin (n+1)) := if hi : i ≠ root then y ⟨i, hi⟩ else 0
    let Y (y : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then y ⟨i, hi⟩ else 0)
    let D (y : I → ℝ × ℝ) (i : I) :=
      if fwd i then y i + (d i - extend y (p i)) else extend y (p i) + (d i - y i)
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let F := packet7C3OccupiedSignedRow P s L j z A e β u S H
    (∫ y, F (fun i k => x i k + Y y i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))) =
      ∫ y in D ⁻¹' central, F (fun i k => x i k + extend y i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  classical
  intro T I extend Y D central F
  let G := ReferenceUVSquareTorus T
  let q (y : I → G) (i : Fin (n+1)) := if hi : i ≠ root then y ⟨i, hi⟩ else 0
  let Z (y : I → G) (i : Fin (n+1)) :=
    referencePlanar_coherentTreeLift T root rank p hp fwd (q y) d i
  let μ := Measure.pi (fun _ : I => (volume : Measure G))
  let ν := (Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))).restrict (D ⁻¹' central)
  let fP (y : I → ℝ × ℝ) := F (fun i k => x i k + extend y i)
  have hMP : MeasurePreserving (fun y i => Z y i.val) μ ν := by
    simpa only [Z, q, ν, D, extend, referenceUV_squareCellLift_zero] using
      referencePlanar_measurePreserving_coherentTreeLift T root (0 : G) rank hr p hp d fwd
  have hRoot (y : I → G) : Z y root = 0 := by
    change referencePlanar_coherentTreeLift T root rank p hp fwd (q y) d root = 0
    rw [referencePlanar_coherentTreeLift_root]
    simp only [q, dite_eq_right (not_not_intro rfl), referenceUV_squareCellLift_zero]
  have hExt (y : I → G) (i : Fin (n+1)) : extend (fun a => Z y a.val) i = Z y i := by
    by_cases hi : i ≠ root
    · exact dif_pos hi
    · have he : i = root := not_ne_iff.mp hi
      subst i
      rw [hRoot, show extend (fun a => Z y a.val) root = 0 from dif_neg (not_not_intro rfl)]
  have hF := (packet7C3OccupiedSignedRow_continuous_bounded P s L j z A e β u S hS H).1
  have hfP : Measurable fP := by
    apply hF.measurable.comp
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_const.add ?_
    by_cases hi : i ≠ root
    · simpa only [extend, dite_eq_left hi] using
        (measurable_pi_apply (⟨i,hi⟩ : I) : Measurable (fun y : I → ℝ × ℝ => y ⟨i,hi⟩))
    · simp only [extend, dite_eq_right hi]
      exact measurable_const
  have hIntegral := integral_map (μ := μ) hMP.measurable.aemeasurable hfP.aestronglyMeasurable
  rw [hMP.map_eq] at hIntegral
  change (∫ y, F (fun i k => x i k + Y y i) ∂μ) = ∫ y, fP y ∂ν
  rw [hIntegral]
  apply integral_congr_ae
  filter_upwards with y
  have hQ (i : Fin (n+1)) :
      referenceUV_toSquareTorus T (Z y i) = referenceUV_toSquareTorus T (Y y i) :=
    (referencePlanar_coherentTreeLift_quotient T root rank p hp fwd (q y) d i).trans
      (referenceUV_squareCellLift_quotient T (q y i)).symm
  let γ i := referenceUV_liftImageIndex T (Y y i) (Z y i)
  have hLift (i : Fin (n+1)) : Z y i = Y y i + referenceUV_imageDisplacement T (γ i) :=
    referenceUV_add_image_of_quotient_eq T _ _ (hQ i)
  have hShift : (fun i k => x i k + extend (fun i => Z y i.val) i) =
      (fun i k => (x i k + Y y i) + referenceUV_imageDisplacement T (γ i)) := by
    funext i k
    rw [hExt, hLift, add_assoc]
  have hChar : (∏ i, referenceUV_liftSign (fun _ : Fin (f i) ⊕ Fin 0 => γ i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp only [referenceUV_liftSign, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨a,ha⟩ := hf i
    rw [ha, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
  change F (fun i k => x i k + Y y i) = fP (fun i => Z y i.val)
  rw [show fP (fun i => Z y i.val) = F _ from rfl, hShift]
  rw [show F (fun i k => (x i k + Y y i) + referenceUV_imageDisplacement T (γ i)) =
      (∏ i, referenceUV_liftSign (fun _ : Fin (f i) ⊕ Fin 0 => γ i)) *
        F (fun i k => x i k + Y y i) from
    packet7C3OccupiedSignedRow_add_images P s L hs hL j z A e β u S H _ _,
    hChar, one_mul]

/-- For a compatible signed history the central restrictions can be
chosen on its actual selected tree edges, with the fixed incoming
positions providing their offsets. -/
theorem packet7C3OccupiedSignedRow_pinned_integral_eq_centralChart
    {n m t : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ)
    (e : Fin (m+m+t) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (hf : ∀ i, Even (f i)) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (root : Fin (n+1)) :
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      let S := H.1.val
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
      let p := renormalizedAnchorParent G (wickSpanningTrees_isTree H.1.property).connected root
      let k := jetKernelOneStepParentLineIndex S H.1.property root
      let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
      let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
      let E := e.trans (jetKernelOneStepInputEnum f).symm
      let v (i : Fin (m+m+t)) := x (E i).1 (.inl (E i).2)
      let b (i : Fin m) := Fin.castAdd t (Fin.castAdd m i)
      let w (i : Fin m) := Fin.castAdd t (Fin.natAdd m i)
      let T := s*L
      let I := {i : Fin (n+1) // i ≠ root}
      let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
      let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
      let extend (y : I → ℝ × ℝ) (i : Fin (n+1)) := if hi : i ≠ root then y ⟨i, hi⟩ else 0
      let Y (y : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
        referenceUV_squareCellLift T (if hi : i ≠ root then y ⟨i, hi⟩ else 0)
      let D (y : I → ℝ × ℝ) (i : I) :=
        if fwd i then y i + (offset i - extend y (p i))
        else extend y (p i) + (offset i - y i)
      let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
      let F := packet7C3OccupiedSignedRow P s L j z A E β u S H.2.val
      (∫ y, F (fun i k => x i k + Y y i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))) =
        ∫ y in D ⁻¹' central, F (fun i k => x i k + extend y i)
          ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  intro A H S G p k ib iw E v b w T I offset fwd extend Y D central F
  let hc : G.Connected := (wickSpanningTrees_isTree H.1.property).connected
  have hr (i : Fin (n+1)) (hi : i ≠ root) : G.dist root root < G.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hc.pos_dist_of_ne hi
  exact packet7C3OccupiedSignedRow_pinned_integral_eq_coherent P s L hs hL j z A E β u S
    H.1.property H.2.val hf x root (fun i => G.dist i root) hr p
    (renormalizedAnchorParent_decreases G hc root) offset fwd

end TiltedIsing.Impl.Reference
