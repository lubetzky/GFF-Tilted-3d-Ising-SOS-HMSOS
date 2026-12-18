-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWindingReserve
public import TiltedIsing.Impl.RG.ReferencePlanarResidualWindingWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarScaledShellMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import Mathlib.Tactic

/-! # Pinned Haar mass of the residual shell defect with a prescribed rate cap -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The residual replacement in a single actual history pays the common
Gram bound and one finite-size gain after Haar integration. The winding
reserve charges each incoming block once. Absorbing the rest in the
shell weights leaves the ordinary mass for every selected line.
The residual decay exponent is at most `cmax` and uses the spatial
weight scale. The Gram factor and shell Haar masses keep the shell scale. -/
theorem referencePlanar_finiteShell_residualDifference_pinnedHaarMass_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C K B c κ₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < B ∧ 0 < c ∧ c ≤ cmax ∧ 0 < κ₀ ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (σ : ℝ),
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σ → σ ≤ (2 : ℝ)^h →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q n degree : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (root : Fin (r+1)) (y₀ : ReferenceUVSquareTorus L)
        (u : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool),
      let S := H.1.val
      let m := q - S.toList.length
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
      let hc := (wickSpanningTrees_isTree H.1.property).connected
      let I := {i : Fin (r+1) // i ≠ root}
      let p := renormalizedAnchorParent G hc root
      let rank := fun v => G.dist v root
      let k := jetKernelOneStepParentLineIndex S H.1.property root
      let ib (j : Fin S.toList.length) := jetKernelOneStepHistoryBlackEmbedding H.2.val j
      let iw (j : Fin S.toList.length) := jetKernelOneStepHistoryWhiteEmbedding H.2.val j
      let b (j : Fin S.toList.length) := Fin.castAdd n (Fin.castAdd q (ib j))
      let w (j : Fin S.toList.length) := Fin.castAdd n (Fin.natAdd q (iw j))
      let fwd (i : I) : Bool := decide (a.owner (b (k i)) = i.val)
      let d (i : I) := u (b (k i)) - u (w (k i))
      let Q (i : I) := referenceUV_toSquareTorus L (d i)
      let extend (y : I → ReferenceUVSquareTorus L) (v : Fin (r+1)) :=
        if hv : v ≠ root then y ⟨v, hv⟩ else y₀
      let δ (y : I → ReferenceUVSquareTorus L) (i : I) :=
        if fwd i then y i + (Q i - extend y (p i)) else extend y (p i) + (Q i - y i)
      let Z (y : I → ReferenceUVSquareTorus L) := referencePlanar_coherentTreeLift L root rank p
        (renormalizedAnchorParent_decreases G hc root) fwd (extend y) d
      let z (y : I → ReferenceUVSquareTorus L) (j : Fin (q+q+n)) := Z y (a.owner j) + u j
      let bx (y : I → ReferenceUVSquareTorus L) i := z y (Fin.castAdd n (Fin.castAdd q i))
      let wy (y : I → ReferenceUVSquareTorus L) i := z y (Fin.castAdd n (Fin.natAdd q i))
      let T y := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ (bx y) (wy y)
      let P y : Matrix (Fin q) (Fin q) ℂ := fun i j => if χ i = ψ j then
        -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
          (-(bx y i - wy y j)) else 0
      let J (D : Matrix (Fin q) (Fin q) ℂ) :=
        ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex D t H.2.val).det
      let s := (2 : ℝ)^h
      let W (κ' : ℝ) (i : I) (x : ReferenceUVSquareTorus L) :=
        referenceUV_steinerEdgeWeight κ' (σ • referenceUV_squareCellLift L x) 0 *
          ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))
            (referenceUV_squareCellLift L x)‖
      let blocks := ∑ v, √(σ * Metric.diam (Set.range (fun j => u ((a.words v).get j))))
      m ≤ degree →
      (∫⁻ y : I → ReferenceUVSquareTorus L,
        ENNReal.ofReal ((4 / 5 : ℝ)^degree * ‖J (P y) - J (T y)‖ *
          ∏ i, W κ i (δ y i)) ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))) ≤
      ENNReal.ofReal ((C*s)^m * (K * Real.exp (-c * √(σ*(L/4))) * Real.exp (c*blocks))) *
        ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨B, κmax, hB, hκmax, hmass⟩ := referencePlanar_finiteShell_scaledHaarMass cstar hcstar
  obtain ⟨C, K, c, hC, hK, hc, hcap, hdef⟩ :=
    referencePlanar_finiteShell_residualDifference_winding_of_weightScale cstar (min κmax cmax) hcstar (lt_min hκmax hcmax)
  refine ⟨C, K, B, c, κmax/2, hC, hK, hB, hc, hcap.trans (min_le_right _ _), by positivity, ?_⟩
  intro L _ hL M h σ hL1 hh hstop hσ hσs κ hκ hk r q n degree a H root y₀ u χ ψ S m G hcG I p rank
    k ib iw b w fwd d Q extend δ Z z bx wy T P J s W blocks hdeg
  let X := ReferenceUVSquareTorus L
  let ν := Measure.pi (fun _ : I => (volume : Measure X))
  have : (volume : Measure X).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have : (volume : Measure X).IsNegInvariant := by
    constructor
    have hn := Measure.measurePreserving_neg (volume : Measure (AddCircle L))
    exact (hn.prod hn).map_eq
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    change G.dist root root < G.dist i root
    rw [SimpleGraph.dist_self]
    exact hcG.pos_dist_of_ne hi
  have hδ : MeasurePreserving δ ν ν :=
    referencePlanar_measurePreserving_orientedTreeCoordinates
      (volume : Measure X) root y₀ rank hr p (renormalizedAnchorParent_decreases G hcG root) Q fwd
  let E := (C*s)^m * (K * Real.exp (-c * √(σ*(L/4))) * Real.exp (c*blocks))
  let A (i : I) (x : X) := ENNReal.ofReal (W (κ+c/2) i x)
  have hW₀ (κ' : ℝ) (i : I) (x : X) : 0 ≤ W κ' i x := by
    unfold W referenceUV_steinerEdgeWeight
    positivity
  have hA (i : I) : Measurable (A i) := by
    have hw : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight (κ+c/2) (σ • x) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    have hT : Continuous (referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))) := by
      unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
      fun_prop
    exact (hw.mul hT.norm).measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)
  have hpoint (y : I → X) :
      ENNReal.ofReal ((4 / 5 : ℝ)^degree * ‖J (P y) - J (T y)‖ * ∏ i, W κ i (δ y i)) ≤
        ENNReal.ofReal E * ∏ i, A i (δ y i) := by
    let lin := (∑ v, √(σ * Metric.diam (Set.range (fun j => z y ((a.words v).get j))))) +
      ∑ j : Fin S.toList.length, √(σ * dist (z y (b j)) (z y (w j)))
    have hres := hdef L hL M h σ hL1 hh hstop hσ hσs (degree := degree) a H (z y) χ ψ hdeg
    change (4 / 5 : ℝ)^degree * ‖J (P y) - J (T y)‖ ≤
      (C*s)^m * (K * Real.exp (-c * √(σ*(L/4))) * Real.exp (c*lin)) at hres
    have hfactor := referencePlanar_historyLift_winding_absorb L hL a H root u (extend y) σ κ c hσ.le
    have hext (i : I) : extend y i.val = y i := by simp [extend, i.property]
    simp only [hext] at hfactor
    change Real.exp (c*lin) *
      (∏ i, referenceUV_steinerEdgeWeight κ (σ • referenceUV_squareCellLift L (δ y i)) 0) =
        Real.exp (c*blocks) *
          ∏ i, referenceUV_steinerEdgeWeight (κ+c/2) (σ • referenceUV_squareCellLift L (δ y i)) 0 at hfactor
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hW₀ _ i (δ y i)),
      ← ENNReal.ofReal_mul (by change 0 ≤ E; unfold E; positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hres (Finset.prod_nonneg fun i _ => hW₀ _ i (δ y i))).trans_eq ?_
    simp only [E, W, Finset.prod_mul_distrib]
    calc
      _ = ((C*s)^m * (K * Real.exp (-c * √(σ*(L/4))))) *
          (Real.exp (c*lin) * (∏ i, referenceUV_steinerEdgeWeight κ
            (σ • referenceUV_squareCellLift L (δ y i)) 0)) *
          (∏ i, ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))
            (referenceUV_squareCellLift L (δ y i))‖) := by ring
      _ = _ := by rw [hfactor]; ring
  let Aprod (x : I → X) := ∏ i, A i (x i)
  have hAp : Measurable Aprod :=
    Finset.measurable_prod _ fun i _ => (hA i).comp (measurable_pi_apply i)
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal E * Aprod (δ y) ∂ν := lintegral_mono hpoint
    _ = ENNReal.ofReal E * ∏ i, ∫⁻ x, A i x ∂volume := by
      change (∫⁻ y, ENNReal.ofReal E * (Aprod ∘ δ) y ∂ν) = _
      rw [lintegral_const_mul _ (hAp.comp hδ.measurable)]
      simp only [Function.comp_apply]
      rw [hδ.lintegral_comp hAp]
      exact congrArg (ENNReal.ofReal E * ·) (referencePlanar_lintegral_pi_prod _ _ hA)
    _ ≤ _ := by
      refine mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => ?_)
      have hκ' : 0 ≤ κ+c/2 := by positivity
      have hk' : κ+c/2 ≤ κmax := by
        have hcκ : c ≤ κmax := hcap.trans (min_le_left _ _)
        linarith
      have hm := hmass L hL M h (χ (ib (k i))) (κ+c/2) σ hh hstop hκ' hk' hσ.le hσs
      have hAeq (x : X) : A i x =
          ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+c/2) (σ • referenceUV_squareCellLift L x) 0) *
            ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))
              (referenceUV_squareCellLift L x)‖ₑ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
      simpa only [hAeq] using hm

end TiltedIsing.Impl.RG
