-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestWeight
public import TiltedIsing.Impl.RG.ReferencePlanarTestedHistoryMassWeightScale
import Mathlib.Tactic

/-! # Finite-size BBF mass with the scaled torus output weight -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- For an actual placed history. The output may be any
measurable test dominated by the scaled torus weight. After pulling it
back, the factors of the incoming weights multiply the central and
noncentral error terms, with the residual decay rate bounded by `cmax`. -/
theorem referencePlanar_testedShellHistory_scaledMass_le_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < κ₀ ∧
    ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)],
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
    ∀ {r q n q' d degree : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (_ha : ∀ v, Even (a.words v).length) (_hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (hOwner : ∀ i, a.owner i = (pick i).1)
    (src : Fin q' → Σ i, Fin (g i))
    (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (_hF : Measurable F)
    (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
      referenceUV_torusSteinerWeight (σw * L) κ (fun i => σw • x i)) →
    let v (k : Fin (q+q+n)) := pos (pick k).1 (.inl (pick k).2)
    let out := Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i)) (fun i => pos (src i).1 (.inr (src i).2))
    let own := fun i => (src i).1
    let testBound := K * ∏ i, referenceUV_steinerWeight κ
      (Finset.univ.image fun u => σw • pos i u)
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
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hκ₀, hMass⟩ :=
    referencePlanar_testedShellHistory_mass_le_of_weightScale cstar cmax hcstar hcmax
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hκ₀, ?_⟩
  intro L _ hL M h σw _ hL₁ hM hstop hσw hσws κ hκ hκ₀ r q n q' d degree a ha hn e u H χ ψ
    f g pick hOwner src pos j F hF root z₀ K hK hWeighted
  intro v out own testBound S G hc I T₀ p k ib iw b w offset fwd extendT extendP Z lift D central
    μ ν owner test bx wy T P density torus planar s m A blocks hm
  have hTestPos : 0 ≤ testBound := by
    dsimp only [testBound, referenceUV_steinerWeight]
    positivity
  refine hMass L hL M h σw hL₁ hM hstop hσw hσws κ hκ hκ₀ a ha hn e u H χ ψ v j out own F hF
    root z₀ testBound hTestPos hm ?_
  intro z
  let y := Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i) + extendP z (a.owner (Fin.natAdd (q+q) i)))
    (fun i => pos (src i).1 (.inr (src i).2) + extendP z (src i).1)
  have hy : (fun i => out i + extendP z (owner i)) = y := by
    funext i
    cases i <;> rfl
  change ‖referenceUV_liftSign (referenceUV_wrapImages L j (fun i => out i + extendP z (owner i))) *
    F (referenceUV_wrapReanchor L j (fun i => out i + extendP z (owner i)))‖ ≤ _
  rw [hy]
  have hP (i : I) : extendP z i.val = z i := by
    simp only [extendP, dite_eq_left i.property]
    exact congrArg z (Subtype.ext rfl)
  have hBound := referencePlanar_historyTest_weight_le_placedTree a H root f g pick hOwner src pos (extendP z)
    L σw κ hκ j F K hK hWeighted
  dsimp only at hBound
  simp_rw [hP] at hBound
  simpa only [decide_eq_true_eq] using hBound

end TiltedIsing.Impl.RG
