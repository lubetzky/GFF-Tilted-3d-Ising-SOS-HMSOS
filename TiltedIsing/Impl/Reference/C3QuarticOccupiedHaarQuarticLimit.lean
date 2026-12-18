-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarQuartic
import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegralBound
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadoutContinuity
import Mathlib.Tactic

/-! # Uniform fixed-row convergence of the occupied Haar quartic -/

public section

open MeasureTheory Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The normalized periodic quartic test is its coherent central
integral with the same signed fast factors and the exact surviving
quartic wedge of the occupied logarithm. -/
theorem packet7C3OccupiedHaarQuartic_eq_central
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (βIn : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i)) :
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
    let b (i : Fin m) := Fin.castAdd 4 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 4 (Fin.natAdd m i)
    let χ i := (βIn (slots (b i)).1 (slots (b i)).2).1
    let ψ i := (βIn (slots (w i)).1 (slots (w i)).2).1
    let retained (i : Fin 4) := slots (Fin.natAdd (m+m) i)
    let β i := βIn (retained i).1 (retained i).2
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let R (L : ℝ) := packet7C3OccupiedHaarQuartic P s L j z e βIn H root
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
    let slow (u : I → ℝ × ℝ) (i : Fin 4 ⊕ Fin 0) := i.elim
      (fun k => v (Fin.natAdd (m+m) k) + extend u (A.owner (Fin.natAdd (m+m) k))) Fin.elim0
    let E (L : ℝ) u := if h : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
      let iPlus := irEquiv (2*s) L (⟨(0,0),h⟩,1)
      let iMinus := irEquiv (2*s) L (⟨(0,0),h⟩,-1)
      let probe k := phiGen (shiftGen
        (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β k) (slow u (.inl k))))
      (((s*L : ℝ) : ℂ)^2)^4 * (monomialBasis _).coord (quadSet iPlus iMinus)
        (ExteriorAlgebra.ιMulti ℂ 4 probe)
      else 0
    ∀ L : ℝ, 0 < L → (∀ _h : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L,
      R L input = ∫ u in Q L, F (C L u) * E L u ∂ν) := by
  classical
  intro P A slots S J I p k ib iw b w χ ψ retained β a R input v offset fwd extend D Q ν x y C F slow E L hL hn
  have hT := mul_pos hs hL
  letI positivePeriod : Fact (0 < s*L) := ⟨hT⟩
  let U := packet7C3OccupiedQuarticSupport (2*s) L hn
  let Jrow := packet7C3OccupiedSignedRow P s L j z A slots βIn U S H.2.val
  have hCentral := packet7C3OccupiedSignedRow_pinned_integral_eq_centralChart
    P s L hs hL j z e βIn U hf input root H
  have hChart : packet7C3OccupiedHaarReadout P s L j z A slots βIn U S H.2.val root input =
      ∫ u in Q L, Jrow (fun i l => input i l + extend u i) ∂ν := hCentral
  have hNormed : R L input = ((s*L : ℝ) : ℂ)^8 *
      packet7C3OccupiedHaarReadout P s L j z A slots βIn U S H.2.val root input := by
    dsimp only [R, packet7C3OccupiedHaarQuartic]
    rw [dite_eq_left ⟨hT,hn⟩]
  rw [hNormed,hChart,← integral_const_mul]
  apply setIntegral_congr_fun
  · apply (MeasurableSet.univ_pi fun _ => measurableSet_closedBall).preimage
    unfold D
    apply Measurable.of_eval
    intro i
    have hExt : Continuous (fun u : I → ℝ × ℝ => extend u (p i)) :=
      packet7C3_pinnedTreePosition_continuous root (p i)
    split_ifs
    · exact (continuous_apply i |>.add (continuous_const.sub hExt)).measurable
    · exact (hExt.add (continuous_const.sub (continuous_apply i))).measurable
  · intro u _
    dsimp only
    rw [show E L u = _ from dite_eq_left hn, ← pow_mul]
    simp only [Jrow, packet7C3OccupiedSignedRow, referenceUV_markedDensity,
      Matrix.submatrix_id_id, map_smul, smul_eq_mul]
    have hOwner (i : Fin (m+m+4)) : A.owner i = (slots i).1 := rfl
    have hx : (fun i => input (slots (b i)).1 (.inl (slots (b i)).2) + extend u (slots (b i)).1) =
        x u := funext fun i => congrArg (fun j => v (b i) + extend u j) (hOwner (b i)).symm
    have hy : (fun i => input (slots (w i)).1 (.inl (slots (w i)).2) + extend u (slots (w i)).1) =
        y u := funext fun i => congrArg (fun j => v (w i) + extend u j) (hOwner (w i)).symm
    change ((s*L : ℝ) : ℂ)^8 * (F (packet7C3OccupiedProbeMatrix P s L j z χ ψ
      (fun i => input (slots (b i)).1 (.inl (slots (b i)).2) + extend u (slots (b i)).1)
      (fun i => input (slots (w i)).1 (.inl (slots (w i)).2) + extend u (slots (w i)).1)) *
      _) = F (C L u) * (((s*L : ℝ) : ℂ)^8 * _)
    rw [hx,hy,show packet7C3OccupiedProbeMatrix P s L j z χ ψ (x u) (y u) = C L u from rfl]
    rw [mul_left_comm ((((s*L : ℝ) : ℂ)^8))]
    rfl

/-- Every signed four-slot row converges against the outgoing local
probe, with a bound chosen before the incoming relative positions and
the period. The plane limit retains the actual signed exterior
allocation and the limiting signed covariance. -/
theorem packet7C3OccupiedHaarQuartic_tendsto
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/2)
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (βIn : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i))
    (L₀ : ℝ) (h₀ : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L₀) :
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
    let b (i : Fin m) := Fin.castAdd 4 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 4 (Fin.natAdd m i)
    let χ i := (βIn (slots (b i)).1 (slots (b i)).2).1
    let ψ i := (βIn (slots (w i)).1 (slots (w i)).2).1
    let retained (i : Fin 4) := slots (Fin.natAdd (m+m) i)
    let β i := βIn (retained i).1 (retained i).2
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let R (L : ℝ) := packet7C3OccupiedHaarQuartic P s L j z e βIn H root
    ∃ B ≥ 0, (∀ᶠ L in atTop, Measurable (R L) ∧ ∀ x, ‖R L x‖ ≤ B) ∧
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
    let C₀ a : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i l =>
      if χ i = ψ l then -(P.sqrtDisc : ℂ) *
        shellInverseFourierInterpolation
          (packet7C3WardVacuumMultiplier P 2 j z (if χ i then 1 else -1)) (y a l - x a i)
      else 0
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    let slow (u : I → ℝ × ℝ) (i : Fin 4 ⊕ Fin 0) := i.elim
      (fun k => v (Fin.natAdd (m+m) k) + extend u (A.owner (Fin.natAdd (m+m) k))) Fin.elim0
    let E (L : ℝ) u := if h : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
      let iPlus := irEquiv (2*s) L (⟨(0,0),h⟩,1)
      let iMinus := irEquiv (2*s) L (⟨(0,0),h⟩,-1)
      let probe k := phiGen (shiftGen
        (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β k) (slow u (.inl k))))
      (((s*L : ℝ) : ℂ)^2)^4 * (monomialBasis _).coord (quadSet iPlus iMinus)
        (ExteriorAlgebra.ιMulti ℂ 4 probe)
      else 0
    let E₀ := a⁻¹^4 * packet7C3QuarticLabelSign (2*s) L₀ (0,0) h₀ β
    Tendsto (fun L => R L input) atTop (𝓝 (∫ u, F (C₀ u) * E₀ ∂ν)) := by
  classical
  intro P A slots S J I p k ib iw b w χ ψ retained β a R
  have hc : 0 < 2*s := by positivity
  have hModes : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 2 ≤ s*L ∧
      ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2/s),
      eventually_minimalMode_mem (2*s) hc (Or.inl rfl)] with L hL hSide hn
    exact ⟨hL,mul_comm L s ▸ (div_le_iff₀ hs).mp hSide,hn⟩
  obtain ⟨B,hB,hBound⟩ := packet7C3OccupiedRow_integral_norm_le_of_slowFactor
    G s hs j z hz A H root χ ψ
  let E₀ := a⁻¹^4 * packet7C3QuarticLabelSign (2*s) L₀ (0,0) h₀ β
  refine ⟨B * ‖E₀‖,mul_nonneg hB (norm_nonneg _),?_,?_⟩
  · filter_upwards [hModes] with L hL
    obtain ⟨hL,hSide,hn⟩ := hL
    have hT := mul_pos hs hL
    constructor
    · exact packet7C3OccupiedHaarQuartic_measurable P s L j z e βIn H root
    · intro input
      have hCentral : R L input = _ :=
        packet7C3OccupiedHaarQuartic_eq_central G s hs j z e βIn H root hf input L hL hn
      rw [hCentral]
      refine hBound (fun i => input (slots i).1 (.inl (slots i).2)) L hL hSide _ ‖E₀‖ (norm_nonneg _) ?_
      intro u _
      dsimp only
      rw [dite_eq_left hn, packet7C3OccupiedSlowWedge_quadSet _ _ _ hT,
        packet7C3QuarticLabelSign_eq (2*s) L (2*s) L₀ (0,0) (0,0) hn h₀,
        ← mul_assoc, norm_mul, packet7C3OccupiedQuarticPhase_norm, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun _ _ =>
        le_add_of_nonneg_right (norm_nonneg _))
  · intro input
    have hLimit := packet7C3OccupiedQuarticRow_integral_tendsto G s hs j z hz A H root
      (fun i => input (slots i).1 (.inl (slots i).2)) χ ψ a β L₀ h₀
    refine hLimit.congr' ?_
    filter_upwards [hModes] with L hL
    exact (packet7C3OccupiedHaarQuartic_eq_central G s hs j z e βIn H root hf input L hL.1 hL.2.2).symm

end TiltedIsing.Impl.Reference
