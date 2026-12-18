-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusSourcePeriodization
import Mathlib.Tactic

/-! # Sum ordered source roots before or after finite Fourier evaluation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped BigOperators

/-- The Fourier phase and the independent factorial of a source-anchored
row commute with its signed root sum. The absolute-position mass is
joint in the root and all field positions, including the first field. -/
theorem GridModes.source_coord_hasSum_of_summable {I : Type*} {n : ℕ}
    (F : GridModes n) (j : ℕ) (K : I → Raw)
    (hK : ∀ d a, Summable (fun v : I × (Fin d → Pt) => ‖K v.1 d a v.2‖))
    (B : Finset (Fin (2*n))) :
    HasSum (fun i => (monomialBasis n).coord B (F.source j (K i)))
      ((monomialBasis n).coord B (F.source j (fun d a x => ∑' i, K i d a x))) := by
  classical
  letI _sites := F.sites
  let M := Fin 4 × AddChar (Pt ⧸ F.period) ℂ
  let q (a : M) := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2)
  let ψ (a : M) := finiteVolumeBBFGridField F.period F.index a.1 a.2
  let P := (monomialBasis n).coord B ∘ₗ
    (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))).toLinearMap
  let eval d (a : Fin d → M) (R : Raw) := ∑ m : Fin d → JetMultiIndex,
    (∑' x, R d (fun i => ((a i).1,m i)) x * jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) x) *
      jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)
  have hcoord (R : Raw) : (monomialBasis n).coord B (F.source j R) =
      ∑ k ∈ Finset.range (2*n), ∑ a : Fin (k+2) → M,
        (((k+2).factorial : ℂ)⁻¹ * eval (k+2) a R) *
          P (ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)) := by
    unfold GridModes.source
    simp only [map_sum, map_smul, smul_eq_mul, eval, P, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rfl
  simp_rw [hcoord]
  apply hasSum_sum
  intro k _
  apply hasSum_sum
  intro a _
  apply HasSum.mul_right
  apply HasSum.mul_left
  unfold eval
  apply hasSum_sum
  intro m _
  apply HasSum.mul_right
  let α := fun i => ((a i).1,m i)
  let X := Fin (k+2) → Pt
  let phase := jetSymbolPhase (Prod.fst ∘ a) (q ∘ a)
  let f (v : I × X) := K v.1 (k+2) α v.2 * phase v.2
  have hphase (x : X) : ‖phase x‖ = 1 := by
    unfold phase jetSymbolPhase
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact Complex.norm_exp_I_mul_ofReal _
  have hf : Summable f := by
    apply Summable.of_norm
    simpa only [f, norm_mul, hphase, mul_one] using hK (k+2) α
  have hsum : Summable (fun i => ∑' x : X, f (i,x)) := hf.prod
  have hswap : (∑' i, ∑' x : X, f (i,x)) =
      ∑' x : X, (∑' i, K i (k+2) α x) * phase x := by
    simp only [← tsum_mul_right]
    exact hf.tsum_comm.symm
  rw [← hswap]
  exact hsum.hasSum

private theorem hasSum_after_summing_images {I Y : Type*}
    (f : I × Y → ℂ) (hf : Summable f) (g : Y → ℂ)
    (hg : ∀ y, HasSum (fun i => f (i,y)) (g y)) :
    HasSum (fun i => ∑' y, f (i,y)) (∑' y, g y) := by
  have hs : (∑' i : I, ∑' y : Y, f (i,y)) = ∑' y, g y := by
    calc
      _ = ∑' y : Y, ∑' i : I, f (i,y) :=
        (Summable.tsum_comm (f := fun (i : I) (y : Y) => f (i,y)) hf).symm
      _ = _ := tsum_congr fun y => (hg y).tsum_eq
  rw [← hs]
  exact hf.prod.hasSum

private theorem sourceImages_coord_hasSum {I Y : Type*} {n : ℕ}
    (F : GridModes n) (j : ℕ) (U : I → Y → Raw)
    (hU : ∀ d a, Summable (fun v : (I × Y) × (Fin d → Pt) => ‖U v.1.1 v.1.2 d a v.2‖))
    (B : Finset (Fin (2*n))) :
    HasSum (fun i => ∑' y, (monomialBasis n).coord B (F.source j (U i y)))
      (∑' y, (monomialBasis n).coord B (F.source j (fun d a x => ∑' i, U i y d a x))) := by
  let c := (monomialBasis n).coord B
  let R (v : I × Y) := U v.1 v.2
  let f (v : I × Y) := c (F.source j (R v))
  have hf : Summable f := (F.source_coord_hasSum_of_summable j R
    hU B).summable
  have hg (y : Y) : HasSum (fun i => f (i,y))
      (c (F.source j (fun d a x => ∑' i, U i y d a x))) := by
    refine F.source_coord_hasSum_of_summable j (fun i => U i y) ?_ B
    intro d a
    let ι (v : I × (Fin d → Pt)) : (I × Y) × (Fin d → Pt) := ((v.1,y),v.2)
    have hι : Function.Injective ι := by
      intro v w h
      exact Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.2) h)
    have h : Summable (fun v : (I × Y) × (Fin d → Pt) => ‖R v.1 d a v.2‖) := hU d a
    exact h.comp_injective hι
  exact hasSum_after_summing_images f hf _ hg

/-- Readout of a source polynomial on the grid commutes with its root
sum. The independent relative source images are included in the joint
absolute mass. In particular all images at the repeated word
`fun _ : Fin 2 => e` are retained. -/
theorem GridModes.sourceValue_coord_hasSum_of_summable {I : Type*} {n : ℕ}
    (F : GridModes n) (m j : ℕ) (S : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource S) (K : I → SourceWord → Raw)
    (hK : ∀ k < m, ∀ e : Fin (k+1) → S,
      let Y := (i : Fin k) → {a : CoefficientRgEdge //
        a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period}
      let word (v : Y) := (e 0).val :: List.ofFn (fun i => (v i).val)
      ∀ d a, Summable (fun v : (I × Y) × (Fin d → Pt) =>
        ‖K v.1.1 (word v.1.2) d a v.2‖))
    (B : Finset (Fin (2*n))) :
    HasSum (fun i => (monomialBasis n).coord B (F.sourceValue m j S A (K i)))
      ((monomialBasis n).coord B
        (F.sourceValue m j S A (fun e d a x => ∑' i, K i e d a x))) := by
  classical
  let c := (monomialBasis n).coord B
  let Y {k} (e : Fin (k + 1) → S) := (i : Fin k) → {a : CoefficientRgEdge //
    a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period}
  let word {k} (e : Fin (k + 1) → S) (v : Y e) := (e 0).val :: List.ofFn (fun i => (v i).val)
  have hcoord (U : SourceWord → Raw) : c (F.sourceValue m j S A U) =
      ∑ k ∈ Finset.range m, ∑ e : Fin (k+1) → S, (∏ i, A (e i)) *
        ∑' v : Y e, c (F.source j (U (word e v))) := by
    unfold GridModes.sourceValue
    rw [map_sum, Finset.sum_eq_single B]
    · simp [c, Y, word]
    · intro a _ ha
      simp [c, Ne.symm ha]
    · simp
  change HasSum (fun i => c (F.sourceValue m j S A (K i)))
    (c (F.sourceValue m j S A (fun e d a x => ∑' i, K i e d a x)))
  simp_rw [hcoord]
  apply hasSum_sum
  intro k hk
  apply hasSum_sum
  intro e _
  apply HasSum.mul_left
  exact sourceImages_coord_hasSum F j (fun i y => K i (word e y))
    (hK k (Finset.mem_range.mp hk) e) B

end TiltedIsing.Impl.RG.Packet3

