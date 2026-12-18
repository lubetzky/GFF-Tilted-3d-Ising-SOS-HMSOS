-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryDefect
public import TiltedIsing.Impl.RG.ReferencePlanarPinnedTreeDifference
public import TiltedIsing.Impl.RG.ReferencePlanarResidualHaarWeightScale
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Weighted central defect with a prescribed winding rate cap -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- On the coherent lift the whole central difference of the two signed
densities pays a marked tree line or a residual winding factor.
The bound includes the selected chirality constraints and reserves one
factor per incoming block, uniformly down to the stopping scale. The residual decay exponent is
at most `cmax`. -/
theorem referencePlanar_shellHistory_centralMass_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < κ₀ ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (σw : ℝ),
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q n degree d₀ : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (e : Fin n → GeneratorSpace d₀) (output : Finset (Fin (2*d₀)))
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
      let s := (2 : ℝ)^h
      let wt (x : ReferenceUVSquareTorus L) :=
        referenceUV_steinerEdgeWeight κ (σw • referenceUV_squareCellLift L x) 0
      let blocks := ∑ v, √(σw * Metric.diam (Set.range (fun j => u ((a.words v).get j))))
      let A := ‖(monomialBasis d₀).coord output (ExteriorAlgebra.ιMulti ℂ n e)‖
      let ν := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))
      m ≤ degree →
      (∫⁻ y : I → ReferenceUVSquareTorus L, ENNReal.ofReal ((4 / 5 : ℝ)^degree *
        ‖referenceUV_markedDensity a id id e (T y) output S H.2.val -
          referenceUV_markedDensity a id id e (P y) output S H.2.val‖ *
          ∏ i, wt (δ y i)) ∂ν) ≤
      ENNReal.ofReal (A * (B*s)^m) *
        (∑ l : I, ∏ i : I, if i = l then
          ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * Real.exp (-c₁ * √(s * L)))
          else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h))) +
      ENNReal.ofReal A *
        (ENNReal.ofReal ((C₂*s)^m * (K₂ * Real.exp (-c₂ * √(σw*(L/4))) *
          Real.exp (c₂*blocks))) * ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h))) := by
  classical
  obtain ⟨C₁, B₁, c₁, κ₁, hC₁, hB₁, hc₁, hκ₁, htree⟩ :=
    referencePlanar_finiteShell_treeDifference_pinnedHaarMass cstar hcstar
  obtain ⟨C₂, K₂, B₂, c₂, κ₂, hC₂, hK₂, hB₂, hc₂, hcap, hκ₂, hres⟩ :=
    referencePlanar_finiteShell_residualDifference_pinnedHaarMass_of_weightScale cstar cmax hcstar hcmax
  obtain ⟨B, hB, hgram⟩ := referencePlanar_shellResidualIntegral_le
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, min κ₁ κ₂,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, lt_min hκ₁ hκ₂, ?_⟩
  intro L _ hL M h σw hL1 hh hstop hσw hσws κ hκ hκ₀ r q n degree d₀ a H e output root y₀ u χ ψ
    S m G hcG I p rank k ib iw b w fwd d Q extend δ Z z bx wy T P s wt blocks A ν hdeg
  let J (D : Matrix (Fin q) (Fin q) ℂ) :=
        ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex D t H.2.val).det
  let W (i : I) (x : ReferenceUVSquareTorus L) := wt x *
        ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))
          (referenceUV_squareCellLift L x)‖

  let X := ReferenceUVSquareTorus L
  let ω (i : I) := χ (ib (k i))
  let active (i : I) : Bool := decide (χ (ib (k i)) = ψ (iw (k i)))
  let tor (i : I) (x : X) := if active i then -(wt x : ℂ) *
    referenceDensityFiniteTorusShellKernel L hL M h (ω i) (referenceUV_squareCellLift L x) else 0
  let pla (i : I) (x : X) := if active i then -(wt x : ℂ) *
    shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i))
      (-(referenceUV_squareCellLift L x)) else 0
  let treeDef (y : I → X) := ‖(∏ i, tor i (δ y i)) - ∏ i, pla i (δ y i)‖ₑ
  let resDef (y : I → X) :=
    ENNReal.ofReal ((4 / 5 : ℝ)^degree * ‖J (P y) - J (T y)‖ * ∏ i, W i (δ y i))
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    change G.dist root root < G.dist i root
    rw [SimpleGraph.dist_self]
    exact hcG.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases G hcG root
  have hs : 0 ≤ s := by unfold s; positivity
  have hw (x : X) : 0 ≤ wt x := by unfold wt referenceUV_steinerEdgeWeight; positivity
  have ht : (∫⁻ y : I → X, treeDef y ∂ν) ≤
      ∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * Real.exp (-c₁ * √(s * L)))
        else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h)) :=
    htree L hL M h κ σw hh hstop hκ (hκ₀.trans (min_le_left _ _)) hσw.le hσws
      root y₀ rank hr p hp Q fwd ω active
  have hj : (∫⁻ y : I → X, resDef y ∂ν) ≤
      ENNReal.ofReal ((C₂*s)^m * (K₂ * Real.exp (-c₂ * √(σw*(L/4))) * Real.exp (c₂*blocks))) *
        ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)) :=
    hres L hL M h σw hL1 hh hstop hσw hσws κ hκ (hκ₀.trans (min_le_right _ _)) a H root y₀ u χ ψ hdeg
  have hext (i : I) (y : I → X) : extend y i.val = y i := by simp [extend, i.property]
  have hδ (i : I) : Measurable (fun y : I → X => δ y i) := by
    have he : Measurable (fun y : I → X => extend y (p i)) := by
      by_cases hi : p i ≠ root
      · simpa only [extend, dite_eq_left hi] using (measurable_pi_apply (⟨p i, hi⟩ : I))
      · simp only [extend, dite_eq_right hi]
        exact measurable_const
    cases hf : fwd i
    · simpa only [δ, hf, Bool.false_eq_true, ite_false, Pi.add_def, Pi.sub_def] using
        he.add (measurable_const.sub (measurable_pi_apply i))
    · simpa only [δ, hf, ite_true, Pi.add_def, Pi.sub_def] using
        (measurable_pi_apply i).add (measurable_const.sub he)
  have htreeM : Measurable treeDef := by
    have hm : Measurable (fun x : X => (wt x : ℂ)) := by
      have hwc : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (σw • x) 0) := by
        simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
        fun_prop
      exact Complex.continuous_ofReal.measurable.comp
        (hwc.measurable.comp (referenceUV_squareCellLift_measurable L))
    have htor (i : I) : Measurable (tor i) := by
      have hK : Continuous (referenceDensityFiniteTorusShellKernel L hL M h (ω i)) := by
        unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
        fun_prop
      cases hi : active i
      · simp [tor, hi]
      · simpa only [tor, hi, ite_true, Pi.mul_def, Pi.neg_def, Function.comp_apply] using
          hm.neg.mul (hK.measurable.comp (referenceUV_squareCellLift_measurable L))
    have hpla (i : I) : Measurable (pla i) := by
      have hK := (Reference.continuous_shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator_contDiff h (ω i)).continuous
        (referenceDensityShellProfilePropagator_hasCompactSupport h (ω i))).comp continuous_neg
      cases hi : active i
      · simp [pla, hi]
      · simpa only [pla, hi, ite_true, Pi.mul_def, Pi.neg_def, Function.comp_apply] using
          hm.neg.mul (hK.measurable.comp (referenceUV_squareCellLift_measurable L))
    exact ((Finset.measurable_prod _ fun i _ => (htor i).comp (hδ i)).sub
      (Finset.measurable_prod _ fun i _ => (hpla i).comp (hδ i))).enorm
  have hweight (y : I → X) : 0 ≤ ∏ i, wt (δ y i) := Finset.prod_nonneg fun _ _ => hw _
  have hA : 0 ≤ A := norm_nonneg _
  have hreserve : (4 / 5 : ℝ)^degree ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let endpoint := ENNReal.ofReal (A*(B*s)^m)
  calc
    _ ≤ ∫⁻ y, endpoint * treeDef y + ENNReal.ofReal A * resDef y ∂ν := by
      apply lintegral_mono
      intro y
      let lT := contractionCovarianceProduct (T y) H.2.val
      let lP := contractionCovarianceProduct (P y) H.2.val
      let wtProd : ℝ := ∏ i, wt (δ y i)
      have harg (i : I) :
          (if fwd i then Z y i.val + (d i - Z y (p i)) else Z y (p i) + (d i - Z y i.val)) =
            referenceUV_squareCellLift L (δ y i) := by
        simpa only [hext] using referencePlanar_coherentTreeLift_line L root rank p hp
          fwd (extend y) d i
      have hprod (K : Fin q → Fin q → (ℝ × ℝ) → ℂ) :
          contractionCovarianceProduct (fun i j => K i j (bx y i - wy y j)) H.2.val =
          ∏ i : I, K (ib (k i)) (iw (k i)) (referenceUV_squareCellLift L (δ y i)) := by
        have he := referencePlanar_historyLine_covarianceProduct a H root u (Z y) K
        have hm : (fun i j => K i j (bx y i - wy y j) : Matrix (Fin q) (Fin q) ℂ) =
            fun i j => K i j
              ((u (Fin.castAdd n (Fin.castAdd q i)) + Z y (a.blackVertex i)) -
                (u (Fin.castAdd n (Fin.natAdd q j)) + Z y (a.whiteVertex j))) := by
          ext i j
          simp only [bx, wy, z, add_comm (Z y _)]
          rfl
        rw [hm]
        refine he.trans (Finset.prod_congr rfl fun i _ => ?_)
        rw [← harg i]
        simp only [fwd, d, decide_eq_true_eq, ib, iw, b, w, k, p, G, S]
        rfl
      have hlT : lT = ∏ i : I, if active i then
          -referenceDensityFiniteTorusShellKernel L hL M h (ω i) (referenceUV_squareCellLift L (δ y i))
          else 0 := by
        dsimp only [lT, T]
        rw [referencePlanar_torusOccurrenceCovariance_singleShell]
        simpa only [active, ω, decide_eq_true_eq] using hprod (fun i j x =>
          if χ i = ψ j then -referenceDensityFiniteTorusShellKernel L hL M h (χ i) x else 0)
      have hlP : lP = ∏ i : I, if active i then
          -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i))
            (-(referenceUV_squareCellLift L (δ y i))) else 0 := by
        simpa only [lP, P, active, ω, decide_eq_true_eq] using hprod (fun i j x =>
          if χ i = ψ j then -shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h (χ i)) (-x) else 0)
      have htor : (wtProd : ℂ) * lT = ∏ i, tor i (δ y i) := by
        rw [hlT]
        simp only [wtProd, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases hi : active i <;> simp [tor, hi]
      have hpla : (wtProd : ℂ) * lP = ∏ i, pla i (δ y i) := by
        rw [hlP]
        simp only [wtProd, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases hi : active i <;> simp [pla, hi]
      have htreeEq : treeDef y = ENNReal.ofReal (wtProd * ‖lT-lP‖) := by
        dsimp only [treeDef]
        rw [← htor, ← hpla, ← mul_sub, ← ofReal_norm, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hweight y)]
      have hlTb : wtProd * ‖lT‖ ≤ ∏ i, W i (δ y i) := by
        dsimp only [wtProd]
        rw [hlT, norm_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (hw _) (norm_nonneg _))
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw _)
        cases hi : active i
        · simp only [Bool.false_eq_true, ite_false, norm_zero, norm_nonneg]
        · simp only [ite_true, norm_neg, ω, le_rfl]
      have hJ := hgram h S a.blackVertex a.whiteVertex H.2.val χ ψ (bx y) (wy y)
      change ‖J (P y)‖ ≤ (B*s)^m at hJ
      have hd := referencePlanar_markedDensity_sub_le a e output S H.2.val (T y) (P y)
      change _ ≤ (‖lT-lP‖ * ‖J (P y)‖ + ‖lT‖ * ‖J (T y) - J (P y)‖) * A at hd
      change ENNReal.ofReal ((4 / 5 : ℝ)^degree * _ * wtProd) ≤
        endpoint * treeDef y + ENNReal.ofReal A * resDef y
      dsimp only [endpoint, resDef]
      have hG : 0 ≤ (B*s)^m := pow_nonneg (mul_nonneg hB.le hs) _
      have hwt : 0 ≤ wtProd := hweight y
      have hW : 0 ≤ ∏ i, W i (δ y i) :=
        Finset.prod_nonneg fun i _ => mul_nonneg (hw _) (norm_nonneg _)
      rw [htreeEq, ← ENNReal.ofReal_mul (mul_nonneg hA hG),
        ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) (by positivity),
        norm_sub_rev (J (P y)) (J (T y))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (4 / 5 : ℝ)^degree *
            ((‖lT-lP‖ * ‖J (P y)‖ + ‖lT‖ * ‖J (T y) - J (P y)‖) * A) * wtProd :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (hweight y)
        _ = (A * (‖J (P y)‖ * (4 / 5 : ℝ)^degree)) * (wtProd * ‖lT-lP‖) +
            A * ((4 / 5 : ℝ)^degree * ‖J (T y)-J (P y)‖ * (wtProd * ‖lT‖)) := by ring
        _ ≤ _ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hreserve).trans hJ) hA)
              (mul_nonneg hwt (norm_nonneg _))
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlTb (by positivity)) hA
    _ = endpoint * (∫⁻ y, treeDef y ∂ν) + ENNReal.ofReal A * (∫⁻ y, resDef y ∂ν) := by
      have hmeas : Measurable (fun y => endpoint * treeDef y) := measurable_const.mul htreeM
      rw [lintegral_add_left hmeas, lintegral_const_mul _ htreeM,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl ht) (mul_le_mul' le_rfl hj)

end TiltedIsing.Impl.RG
