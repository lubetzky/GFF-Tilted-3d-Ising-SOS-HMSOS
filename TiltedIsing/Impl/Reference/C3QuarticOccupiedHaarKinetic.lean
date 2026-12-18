-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarPair
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedLocalProbes
import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadoutContinuity
import Mathlib.Tactic

/-! # Coherent central coordinates for the kinetic Haar test -/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The four-mode Haar combination with the two Fourier areas and the
first-moment normalization removed. The sign is that of the two-point kernel. -/
@[expose] noncomputable def packet7C3OccupiedHaarKinetic
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (e : Fin (m+m+2) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (d : Bool)
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  if hT : 0 < s*L then
    letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let slots := e.trans (jetKernelOneStepInputEnum f).symm
    (-((s*L : ℝ) : ℂ)^5 / (4 * Real.pi)) * gradCombo d (fun n =>
      if hn : n ∈ irModes (2*s) L then
        let U := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
        packet7C3OccupiedHaarReadout P s L j z A slots β U H.1.val H.2.val root x
      else 0)
  else 0

/-- The normalized signed kinetic test is measurable before pairing
against the incoming measures. -/
theorem packet7C3OccupiedHaarKinetic_measurable
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (e : Fin (m+m+2) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (d : Bool) :
    Measurable (packet7C3OccupiedHaarKinetic P s L j z e β H root d) := by
  by_cases hT : 0 < s*L
  · letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let slots := e.trans (jetKernelOneStepInputEnum f).symm
    let Q (n : ℤ × ℤ) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
      if hn : n ∈ irModes (2*s) L then
        let U := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
        packet7C3OccupiedHaarReadout P s L j z A slots β U H.1.val H.2.val root x
      else 0
    have hQ (n : ℤ × ℤ) : Measurable (Q n) := by
      by_cases hn : n ∈ irModes (2*s) L
      · rw [show Q n = _ from funext fun _ => dite_eq_left hn]
        exact packet7C3OccupiedHaarReadout_measurable P s L j z A slots β _
          H.1.val H.1.property H.2.val root
      · rw [show Q n = fun _ => 0 from funext fun _ => dite_eq_right hn]
        exact measurable_const
    have hEq : packet7C3OccupiedHaarKinetic P s L j z e β H root d =
        fun x => (-((s*L : ℝ) : ℂ)^5 / (4 * Real.pi)) * gradCombo d (fun n => Q n x) := by
      funext x
      unfold packet7C3OccupiedHaarKinetic
      rw [dite_eq_left hT]
    rw [hEq]
    exact measurable_const.mul ((((hQ _).sub (hQ _)).add (hQ _)).sub (hQ _))
  · have hEq : packet7C3OccupiedHaarKinetic P s L j z e β H root d = fun _ => 0 := by
      funext x
      unfold packet7C3OccupiedHaarKinetic
      rw [dite_eq_right hT]
    rw [hEq]
    exact measurable_const

/-- On the central chart the actual four-mode test inserts the signed
slow pair probe into the same connected fast row at each mode. -/
theorem packet7C3OccupiedHaarKinetic_eq_central
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+2) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (βIn : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i)) (d : Bool) :
    let P := packet7C3Parameters G
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let slots := e.trans (jetKernelOneStepInputEnum f).symm
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd 2 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 2 (Fin.natAdd m i)
    let χ i := (βIn (slots (b i)).1 (slots (b i)).2).1
    let ψ i := (βIn (slots (w i)).1 (slots (w i)).2).1
    let retained (i : Fin 2) := slots (Fin.natAdd (m+m) i)
    let β i := βIn (retained i).1 (retained i).2
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let R (L : ℝ) := packet7C3OccupiedHaarKinetic P s L j z e βIn H root d
    ∀ input : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ,
    let v i := input (slots i).1 (.inl (slots i).2)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
    let extend (a : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then a ⟨i, hi⟩ else 0
    let D (a : I → ℝ × ℝ) (i : I) := if fwd i then a i + (offset i - extend a (p i))
      else extend a (p i) + (offset i - a i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let x (a : I → ℝ × ℝ) (i : Fin m) := v (b i) + extend a (A.blackVertex i)
    let y (a : I → ℝ × ℝ) (i : Fin m) := v (w i) + extend a (A.whiteVertex i)
    let C (L : ℝ) a := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x a) (y a)
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    let slow (u : I → ℝ × ℝ) (i : Fin 2) :=
      v (Fin.natAdd (m+m) i) + extend u (A.owner (Fin.natAdd (m+m) i))
    let E (L : ℝ) u := (((s*L : ℝ) : ℂ) / (4 * Real.pi)) * gradCombo d
      (packet7C3OccupiedPairProbe (2*s) L (s*L) a (β 0) (β 1) (slow u 0) (slow u 1))
    ∀ L : ℝ, 0 < L →
      R L input = ∫ u in Q L, F (C L u) * E L u ∂ν := by
  classical
  intro P A slots S J I p k ib iw b w χ ψ retained β a R input v offset fwd extend D Q ν x y C F slow E L hL
  have hT := mul_pos hs hL
  letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
  let T := s*L
  let U (n : ℤ × ℤ) (hn : n ∈ irModes (2*s) L) :=
    pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
  let B (n : ℤ × ℤ) (u : I → ℝ × ℝ) :=
    if hn : n ∈ irModes (2*s) L then
      packet7C3OccupiedSignedRow P s L j z A slots βIn (U n hn) S H.2.val
        (fun i l => input i l + extend u i)
    else 0
  let μ := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))
  have hConnected := (wickSpanningTrees_isTree H.1.property).connected
  have hRank (i : Fin (r+1)) (hi : i ≠ root) : J.dist root root < J.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hConnected.pos_dist_of_ne hi
  let lift (y : I → ReferenceUVSquareTorus T) :=
    fun i : I => referencePlanar_coherentTreeLift T root (fun k => J.dist k root) p
      (renormalizedAnchorParent_decreases J hConnected root) fwd
      (fun k => if hk : k ≠ root then y ⟨k,hk⟩ else 0) offset i.val
  have hMP : MeasurePreserving lift μ (ν.restrict (Q L)) :=
    by simpa only [lift, μ, ν, Q, D, extend, referenceUV_squareCellLift_zero] using
      referencePlanar_measurePreserving_coherentTreeLift T root (0 : ReferenceUVSquareTorus T)
        (fun k => J.dist k root) hRank p (renormalizedAnchorParent_decreases J hConnected root) offset fwd
  have hInt (n : ℤ × ℤ) : Integrable (B n) (ν.restrict (Q L)) := by
    let finiteMeasure : IsFiniteMeasure (ν.restrict (Q L)) :=
      hMP.map_eq ▸ (inferInstance : IsFiniteMeasure (μ.map lift))
    by_cases hn : n ∈ irModes (2*s) L
    · obtain ⟨hCont,K,hK⟩ := packet7C3OccupiedSignedRow_continuous_bounded
        P s L j z A slots βIn (U n hn) S H.1.property H.2.val
      rw [show B n = _ from funext fun _ => dite_eq_left hn]
      apply Integrable.of_bound _ K (Eventually.of_forall fun u => hK _)
      apply (hCont.measurable.comp _).aestronglyMeasurable
      exact Measurable.of_eval fun i => Measurable.of_eval fun l =>
        measurable_const.add (packet7C3_pinnedTreePosition_continuous root i).measurable
    · rw [show B n = fun _ => 0 from funext fun _ => dite_eq_right hn]
      exact integrable_zero _ _ _
  have hRow (n : ℤ × ℤ) (u : I → ℝ × ℝ) :
      (-((T : ℂ)^4)) * B n u =
        F (C L u) * packet7C3OccupiedPairProbe (2*s) L T a (β 0) (β 1) (slow u 0) (slow u 1) n := by
    by_cases hn : n ∈ irModes (2*s) L
    · rw [show B n u = _ from dite_eq_left hn, ← packet7C3OccupiedSlowWedge_pairSet _ _ _ _ n hn β (slow u)]
      simp only [packet7C3OccupiedSignedRow, referenceUV_markedDensity,
        Matrix.submatrix_id_id, map_smul, smul_eq_mul]
      have hOwner (i : Fin (m+m+2)) : A.owner i = (slots i).1 := rfl
      have hx : (fun i => input (slots (b i)).1 (.inl (slots (b i)).2) + extend u (slots (b i)).1) =
          x u := funext fun i => congrArg (fun k => v (b i) + extend u k) (hOwner (b i)).symm
      have hy : (fun i => input (slots (w i)).1 (.inl (slots (w i)).2) + extend u (slots (w i)).1) =
          y u := funext fun i => congrArg (fun k => v (w i) + extend u k) (hOwner (w i)).symm
      change (-((T : ℂ)^4)) * (F (packet7C3OccupiedProbeMatrix P s L j z χ ψ
        (fun i => input (slots (b i)).1 (.inl (slots (b i)).2) + extend u (slots (b i)).1)
        (fun i => input (slots (w i)).1 (.inl (slots (w i)).2) + extend u (slots (w i)).1)) *
        _) = F (C L u) * ((-((T : ℂ)^4)) * _)
      rw [hx, hy, show packet7C3OccupiedProbeMatrix P s L j z χ ψ (x u) (y u) = C L u from rfl]
      rw [mul_left_comm (-((T : ℂ)^4))]
      rfl
    · rw [show B n u = 0 from dite_eq_right hn, packet7C3OccupiedPairProbe, dite_eq_right hn, mul_zero, mul_zero]
  let Rₙ (n : ℤ × ℤ) := if hn : n ∈ irModes (2*s) L then
    packet7C3OccupiedHaarReadout P s L j z A slots βIn (U n hn) S H.2.val root input
    else 0
  have hChart (n : ℤ × ℤ) : Rₙ n = ∫ u in Q L, B n u ∂ν := by
    by_cases hn : n ∈ irModes (2*s) L
    · rw [show Rₙ n = _ from dite_eq_left hn, show B n = _ from funext fun _ => dite_eq_left hn]
      exact packet7C3OccupiedSignedRow_pinned_integral_eq_centralChart
        P s L hs hL j z e βIn (U n hn) hf input root H
    · rw [show Rₙ n = 0 from dite_eq_right hn, show B n = fun _ => 0 from funext fun _ => dite_eq_right hn,
        integral_zero]
  have hNormed : R L input = (-((T : ℂ)^5) / (4 * Real.pi)) * gradCombo d Rₙ := by
    dsimp only [R, packet7C3OccupiedHaarKinetic]
    rw [dite_eq_left hT]
  have hGrad : gradCombo d Rₙ = ∫ u in Q L, gradCombo d (fun n => B n u) ∂ν := by
    unfold gradCombo
    simp only [hChart]
    let P := B (0,0) - B (gradMode₁ d)
    let Q₁ := P + B (gradMode₂ d)
    have hP : Integrable P (ν.restrict (Q L)) := (hInt _).sub (hInt _)
    have hQ₁ : Integrable Q₁ (ν.restrict (Q L)) := hP.add (hInt _)
    have hLast := integral_sub hQ₁ (hInt (-1,-1))
    have hAdd := integral_add hP (hInt (gradMode₂ d))
    have hSub := integral_sub (hInt (0,0)) (hInt (gradMode₁ d))
    exact (hLast.trans ((congrArg (· - ∫ u in Q L, B (-1,-1) u ∂ν) hAdd).trans
      (congrArg (fun n => n + (∫ u in Q L, B (gradMode₂ d) u ∂ν) -
        (∫ u in Q L, B (-1,-1) u ∂ν)) hSub))).symm
  rw [hNormed, hGrad, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [E]
  rw [show (-((T : ℂ)^5) / (4 * Real.pi)) =
    ((T : ℂ) / (4 * Real.pi)) * (-((T : ℂ)^4)) by ring]
  rw [mul_assoc]
  simp only [gradCombo, mul_sub, mul_add, hRow]
  ring

end TiltedIsing.Impl.Reference
