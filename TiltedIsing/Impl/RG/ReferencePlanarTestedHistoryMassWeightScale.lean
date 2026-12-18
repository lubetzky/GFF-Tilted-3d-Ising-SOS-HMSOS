-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTestedHistory
public import TiltedIsing.Impl.RG.ReferencePlanarTestedHistoryCentralWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarTestedHistoryTailWeightScale
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Finite-size mass of a tested square-torus BBF history -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Comparison for one history with the incoming positions
held fixed. The signed central defect and noncentral planar tail give
three finite-size contributions. The planar integral uses the signed
periodization of the same test as the torus integral, with the residual decay rate bounded by `cmax`. -/
theorem referencePlanar_testedShellHistory_mass_le_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < κ₀ ∧
    ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (σw : ℝ),
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
    ∀ {r q n q' d degree : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (_ha : ∀ v, Even (a.words v).length) (_hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (χ ψ : Fin q → Bool) (v : Fin (q+q+n) → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → Fin (r+1))
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (_hF : Measurable F)
    (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L) (testBound : ℝ), 0 ≤ testBound →
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let T₀ := ReferenceUVSquareTorus L
    let p := renormalizedAnchorParent G hc root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (a.blackVertex (ib (k i)) = i.val)
    let extendT (z : I → T₀) (i : Fin (r+1)) :=
      if hi : i ≠ root then z ⟨i, hi⟩ else z₀
    let extendP (z : I → ℝ × ℝ) (i : Fin (r+1)) :=
      if hi : i ≠ root then z ⟨i, hi⟩ else referenceUV_squareCellLift L z₀
    let Z := referencePlanar_coherentTreeLift L root (fun i => G.dist i root) p
      (renormalizedAnchorParent_decreases G hc root) fwd
    let _lift (z : I → T₀) := Z (extendT z) offset
    let D (z : I → ℝ × ℝ) (i : I) := if fwd i then z i + (offset i - extendP z (p i))
      else extendP z (p i) + (offset i - z i)
    let _central := D ⁻¹' (Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2)))
    let μ := Measure.pi (fun _ : I => (volume : Measure T₀))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let test (z : Fin (r+1) → ℝ × ℝ) :=
      let o := fun i => out i + z (owner i)
      referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)
    let bx (z : Fin (r+1) → ℝ × ℝ) (i : Fin q) := v (b i) + z (a.blackVertex i)
    let wy (z : Fin (r+1) → ℝ × ℝ) (i : Fin q) := v (w i) + z (a.whiteVertex i)
    let T z := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ (bx z) (wy z)
    let P z : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
      -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
        (-(bx z i - wy z l)) else 0
    let density C := referenceUV_markedDensity a id id e C u S H.2.val
    let torus z := test z * density (T z)
    let planar z := test z * density (P z)
    let s := (2 : ℝ)^h
    let m := q - S.toList.length
    let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
    let blocks := ∑ x, √(σw * Metric.diam (Set.range (fun i => v ((a.words x).get i))))
    m ≤ degree →
    (∀ z, ‖test (extendP z)‖ ≤ testBound *
      ∏ i, referenceUV_steinerEdgeWeight κ (σw • D z i) 0) →
    ENNReal.ofReal ((4 / 5 : ℝ)^degree) *
      ‖(∫ z, torus (fun i => referenceUV_squareCellLift L (extendT z i)) ∂μ) -
        ∫ z, planar (extendP z) ∂ν‖ₑ ≤
      ENNReal.ofReal testBound *
        (ENNReal.ofReal (A * (B*s)^m) *
          (∑ l : I, ∏ i : I, if i = l then
            ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * Real.exp (-c₁ * √(s * L)))
            else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h))) +
        ENNReal.ofReal A *
          (ENNReal.ofReal ((C₂*s)^m * (K₂ * Real.exp (-c₂ * √(σw*(L/4))) *
            Real.exp (c₂*blocks))) * ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)))) +
      ENNReal.ofReal (testBound * (B₃*s)^m * A) *
        ∑ l : I, ∏ i : I, if i = l then
          ENNReal.ofReal (C₃ * (2 : ℝ)^(-h) * Real.exp (-c₃ * √(s * (L/2))))
          else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, κ₁, hC₁, hB₁, hc₁, hB,
    hC₂, hK₂, hB₂, hc₂, hcap, hκ₁, hcentral⟩ :=
    referencePlanar_shellHistory_centralMass_of_weightScale cstar cmax hcstar hcmax
  obtain ⟨C₃, B₃, c₃, κ₃, hC₃, hB₃, hc₃, hκ₃, htail⟩ :=
    referencePlanar_testedShellHistory_integrable_tailMass_of_weightScale
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, min κ₁ κ₃,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, lt_min hκ₁ hκ₃, ?_⟩
  intro L _ hL M h σw hL1 hh hstop hσw hσws κ hκ hκ₀ r q n q' d degree a ha hn e u H χ ψ v j out own F hF
    root z₀ testBound hTest S G hc I T₀ p k ib iw b w offset fwd extendT extendP Z lift D central μ ν
    owner test bx wy T P density torus planar s m A blocks hdeg hweight
  let δ (z : I → T₀) (i : I) :=
    let Q := referenceUV_toSquareTorus L (offset i)
    if fwd i then z i + (Q - extendT z (p i)) else extendT z (p i) + (Q - z i)
  let wt (x : T₀) := referenceUV_steinerEdgeWeight κ (σw • referenceUV_squareCellLift L x) 0
  let ρ := (4 / 5 : ℝ)^degree
  let Dens (z : I → T₀) := density (T (lift z)) - density (P (lift z))
  let W (z : I → T₀) := ∏ i, wt (δ z i)
  let DensMass (z : I → T₀) := ENNReal.ofReal (ρ * ‖Dens z‖ * W z)
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ₁ : ENNReal.ofReal ρ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))
  let η (z : I → T₀) (i : I) := lift z i.val
  have he (z : I → T₀) (i : Fin (r+1)) : extendP (η z) i = lift z i := by
    by_cases hi : i ≠ root
    · simp only [extendP, dite_eq_left hi, η]
    · have hi' : i = root := not_ne_iff.mp hi
      subst i
      simp only [extendP, dite_eq_right (not_not_intro rfl), lift, Z,
        referencePlanar_coherentTreeLift_root, extendT]
  have htest (z : I → T₀) : ‖test (lift z)‖ ≤ testBound * W z := by
    have hline (i : I) : D (η z) i = referenceUV_squareCellLift L (δ z i) := by
      have hz : extendT z i.val = z i := by simp [extendT, i.property]
      simp only [D, δ, he, η]
      simpa only [hz] using referencePlanar_coherentTreeLift_line L root (fun i => G.dist i root)
        p (renormalizedAnchorParent_decreases G hc root) fwd (extendT z) offset i
    have hb := hweight (η z)
    rw [show extendP (η z) = lift z from funext (he z)] at hb
    simpa only [hline] using hb
  have htc := hcentral L hL M h σw hL1 hh hstop hσw hσws κ hκ (hκ₀.trans (min_le_left _ _))
    a H e u root z₀ v χ ψ hdeg
  let bx' (z : I → T₀) (i : Fin q) := lift z (a.blackVertex i) + v (b i)
  let wy' (z : I → T₀) (i : Fin q) := lift z (a.whiteVertex i) + v (w i)
  let T' z := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ (bx' z) (wy' z)
  let P' z : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
    -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
      (-(bx' z i - wy' z l)) else 0
  change (∫⁻ z, ENNReal.ofReal (ρ * ‖density (T' z) - density (P' z)‖ * W z) ∂μ) ≤ _ at htc
  have hb' (z : I → T₀) (i : Fin q) : bx' z i = bx (lift z) i := add_comm _ _
  have hw' (z : I → T₀) (i : Fin q) : wy' z i = wy (lift z) i := add_comm _ _
  have ht' (z : I → T₀) : T' z = T (lift z) := by
    simp only [T', T, funext (hb' z), funext (hw' z)]
  have hp' (z : I → T₀) : P' z = P (lift z) := by
    ext i l
    change (if χ i = ψ l then
      -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
        (-(bx' z i - wy' z l)) else 0) = _
    rw [hb', hw']
  simp only [ht', hp'] at htc
  change (∫⁻ z, DensMass z ∂μ) ≤ _ at htc
  have htestM : Measurable test := by
    let o (z : Fin (r+1) → ℝ × ℝ) (i : Fin n ⊕ Fin q') := out i + z (owner i)
    have ho : Measurable o := Measurable.of_eval fun i =>
      measurable_const.add (measurable_pi_apply _)
    exact ((measurable_of_countable referenceUV_liftSign).comp
      ((referenceUV_wrapImages_measurable L j).comp ho)).mul
      (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp ho))
  obtain ⟨hPi, htt⟩ := htail h κ L σw hκ (hκ₀.trans (min_le_right _ _)) hσw hσws a H e u χ ψ v root
    (referenceUV_squareCellLift L z₀) test htestM testBound hTest hweight
  let centralError (z : I → T₀) := ‖test (lift z) * Dens z‖ₑ
  have hcenterMass : ENNReal.ofReal ρ * (∫⁻ z, centralError z ∂μ) ≤
      ENNReal.ofReal testBound * (∫⁻ z, DensMass z ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    change ENNReal.ofReal ρ * ‖test (lift z) * Dens z‖ₑ ≤
      ENNReal.ofReal testBound * DensMass z
    dsimp only [DensMass]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul hTest, norm_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ρ * ((testBound * W z) * ‖Dens z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (htest z) (norm_nonneg _)) hρ
      _ = _ := by ring
  have hfin : (∫⁻ z, DensMass z ∂μ) < ⊤ := by
    refine htc.trans_lt ?_
    apply ENNReal.add_lt_top.mpr
    constructor
    · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      apply ENNReal.sum_lt_top.mpr
      intro l _
      apply ENNReal.prod_lt_top
      intro i _
      split_ifs <;> exact ENNReal.ofReal_lt_top
    · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hcenterFin : (∫⁻ z, centralError z ∂μ) < ⊤ := by
    have hh' := hcenterMass.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    have hp : ENNReal.ofReal ρ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by unfold ρ; positivity))
    by_contra! hf
    rw [top_unique hf, ENNReal.mul_top hp] at hh'
    exact (lt_irrefl _) hh'
  have hTi : IntegrableOn (torus ∘ extendP) central ν := by
    let err (z : I → ℝ × ℝ) := torus (extendP z) - planar (extendP z)
    have hcont : Continuous extendP := continuous_pi fun i => by
      by_cases hi : i ≠ root
      · simpa only [extendP, dite_eq_left hi] using (continuous_apply (⟨i, hi⟩ : I))
      · simpa only [extendP, dite_eq_right hi] using continuous_const
    have hTm (i l : Fin q) : Continuous (fun z => T z i l) := by
      simp only [T, referencePlanar_torusOccurrenceCovariance_singleShell]
      by_cases hχ : χ i = ψ l
      · simp only [ite_eq_left hχ]
        have hk : Continuous (referenceDensityFiniteTorusShellKernel L hL M h (χ i)) := by
          unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
          fun_prop
        exact hk.neg.comp (by dsimp only [bx, wy]; fun_prop)
      · simp only [ite_eq_right hχ]
        exact continuous_const
    have htor : Measurable torus := htestM.mul
      (referenceUV_markedDensity_continuous a e u T hTm S H.1.property H.2.val).measurable
    have herrM : AEStronglyMeasurable err (ν.restrict central) :=
      ((htor.comp hcont.measurable).aestronglyMeasurable.sub hPi.integrableOn.aestronglyMeasurable)
    have hr (i : Fin (r+1)) (hi : i ≠ root) : G.dist root root < G.dist i root := by
      rw [SimpleGraph.dist_self]
      exact hc.pos_dist_of_ne hi
    have hη : MeasurePreserving η μ (ν.restrict central) :=
      referencePlanar_measurePreserving_coherentTreeLift L root z₀ (fun i => G.dist i root)
        hr p (renormalizedAnchorParent_decreases G hc root) offset fwd
    have hErr : IntegrableOn err central ν := by
      refine ⟨herrM, ?_⟩
      change (∫⁻ z, ‖err z‖ₑ ∂ν.restrict central) < ⊤
      rw [← hη.map_eq]
      have hm : AEMeasurable (fun z => ‖err z‖ₑ) (Measure.map η μ) := by
        rw [hη.map_eq]
        exact herrM.aemeasurable.enorm
      rw [lintegral_map' hm hη.measurable.aemeasurable]
      refine lt_of_eq_of_lt ?_ hcenterFin
      apply lintegral_congr
      intro z
      dsimp only [err, centralError, Dens]
      rw [show extendP (η z) = lift z from funext (he z)]
      simp only [torus, planar, mul_sub]
    apply (hErr.add hPi.integrableOn).congr
    filter_upwards with z
    exact sub_add_cancel _ _
  have hΔ := referencePlanar_testedShellHistory_sub_le_of_integrable a ha hn e u H L hL M h
    χ ψ v j out own F hF root z₀ hTi hPi
  refine (mul_le_mul' le_rfl hΔ).trans ?_
  rw [mul_add]
  exact add_le_add (hcenterMass.trans (mul_le_mul' le_rfl htc))
    ((mul_le_mul' hρ₁ (le_refl _)).trans (by simpa only [one_mul] using htt))

end TiltedIsing.Impl.RG
