-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSupportGram
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingExternalCosts
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSupportProduct
import TiltedIsing.Impl.RG.TorusFirstTreesSelectedPinSlots
import TiltedIsing.Impl.RG.FirstTreesPatternRooting

/-! # The explicit support-tree majorant of a moving ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Dimers Grassmann
open scoped Classical ENNReal

/-- Positive cost of a node in the moving support tree. Its three black
budgets are for the identity complement, selected interior, and selected
boundary, respectively. The labelled scalar includes the original edge
factors (Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
@[expose] noncomputable def torusFirstTreesMovingSupportActivity
    {n t : ℕ} (S : SelectedPatchSupport n t) (C : FirstStepFamilyConstants)
    (u rB rW q geometry : ℝ) (coef det : ℂ) : ℝ≥0∞ :=
  let eB j := if S.patch j = none then C.externalMass
    else if S.IsWhiteInterior j then C.externalMass * C.scale
    else 3 * Real.exp C.externalExponent * C.externalMass
  let gB j := if S.patch j = none then C.rowMass / u
    else if S.IsWhiteInterior j then 1 else 3 * (C.rowMass / u)
  ENNReal.ofReal (‖coef / det‖ * firstNodeCompletedEnvelope
    (fun _ => rW * (Real.exp q * C.externalMass))
    (fun _ => max 1 (Real.sqrt (1 + u ^ 2)))
    (fun j => rB * (Real.exp q * eB j)) (fun j => max 1 (gB j)) * Real.exp geometry)

/-- The actual ordered moving finite site coefficient is bounded by
the support-tree weight with the explicit node activities, for both
choices of root (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem torusFirstTrees_movingSiteTuple_le_of_class
    {r d : ℕ} {n t : Fin (r+1) → ℕ} (T : RGTorusShape)
    (a b : Fin (r+1) → ℝ) (P : Fin (r+1) → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hn : ∀ v, n v = (P v).val.card)
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (u rB rW s ε : ℝ) (hu : 0 < u) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hq : 2*s + ε ≤ C.externalExponent)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (coef : Fin (r+1) → ℂ) :
    let Γ := rgPeriodLattice T.basis
    let ST i := torusEntropyPatches_quotientPatchSupport T (a i) (b i) (P i) (S i) (hB i) (hW i)
    let A i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T K.weights y)
    let mf := movingFastCovarianceSymbol (sourceFastSetup F p)
    let ms := K.externalMultiplier p
    let support i := rgTorusPatternSupport (P i)
    let g := torusFirstTreesMovingPhysicalFastRow T y mf
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) g x z
    let z i := coef i * ((P i).val.toList.map (rgBerezinEdgeCoefficient T K.weights y)).prod
    let activity i := torusFirstTreesMovingSupportActivity (S i) C u rB rW (2*s + ε)
      (2*s*(3*(support i).card)) (z i) (A i).det
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y mf)
        (fun i => torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P i) (coef i)))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let bound := firstTreePatternTupleWeight support activity k id
    (∀ i, coef i ≠ 0 → (A i).det ≠ 0) →
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ i, ∑ x ∈ support i,
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro Γ ST A mf ms support g k z activity wt bound hdet
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  obtain ⟨W, B, hgram, hwhite, hinterior, hresidual, hordinary⟩ :=
    torusFirstTrees_movingTupleGram_of_class T a b P S hB hW y hy₀ hy₁ hy₂ F K p hfast hmu u hu
  have h := torusFirstTrees_movingSiteTuple_le_of_gram T a b P S hn hB hW K.weights y hy
    mf ms rB rW hrB hrW out s ε hs hε marks hmarks coef W B hdet (fun x j _ _ => hgram x j)
  let q := 2*s + ε
  let ext (x : FirstTreePatchLabel n) := (if x.2 then rW else rB) * (Real.exp q *
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) q
        (torusFirstTreesMovingPatchExternalRow ST A y ms x))
  let label := firstTreeInputSlotLabel (firstTreePatchWord n)
  let gram (x : FirstTreePatchLabel n) := if x.2 then ‖W x‖ else ‖B x‖
  let extCap (x : FirstTreePatchLabel n) := if x.2 then rW * (Real.exp q * C.externalMass) else
    rB * (Real.exp q * (if (S x.1.1).patch x.1.2 = none then C.externalMass
      else if (S x.1.1).IsWhiteInterior x.1.2 then C.externalMass * C.scale
      else 3 * Real.exp C.externalExponent * C.externalMass))
  let gramCap (x : FirstTreePatchLabel n) := if x.2 then Real.sqrt (1 + u ^ 2) else
    if (S x.1.1).patch x.1.2 = none then C.rowMass / u
    else if (S x.1.1).IsWhiteInterior x.1.2 then 1 else 3 * (C.rowMass / u)
  have hext x : 0 ≤ ext x := (torusFirstTrees_movingExternal_markedBudgets T a b P S hB hW
    K.weights y ms rB rW hrB hrW out s ε hs hε x).1
  have hE x : ext x ≤ extCap x := by
    have hmass := torusFirstTrees_movingPatchExternalRow_mass_le_of_class T a b P S hB hW
      y hy₀ hy₁ hy₂ F K p hfast hsmall hprofile hq x
    cases hx : x.2
    · simp only [ext, extCap, hx, Bool.false_eq_true, ite_false] at ⊢
      simp only [hx, Bool.false_eq_true, ite_false] at hmass
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le) hrB
    · simp only [ext, extCap, hx, ite_true] at ⊢
      simp only [hx, ite_true] at hmass
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le) hrW
  have hG (x : FirstTreePatchLabel n) : gram x ≤ gramCap x := by
    cases hx : x.2
    · simp only [gram, gramCap, hx, Bool.false_eq_true, ite_false]
      split_ifs with hp hi
      · exact hordinary x hp
      · exact hinterior x hi
      · exact hresidual x hi
    · simpa only [gram, gramCap, hx, ite_true] using hwhite x
  let f j := ext (label j) + if (label j).2 then max 1 ‖W (label j)‖ else max 1 ‖B (label j)‖
  have hf j : f j = ext (label j) + max 1 (gram (label j)) := by
    cases hj : (label j).2 <;> simp [f, gram, hj]
  let fCap j := extCap (label j) + max 1 (gramCap (label j))
  have hprod : (∏ j, f j) ≤ ∏ j, fCap j := by
    apply Finset.prod_le_prod₀
    · intro j _
      rw [hf j]
      exact add_nonneg (hext (label j)) (zero_le_one.trans (le_max_left _ _))
    · intro j _
      rw [hf j]
      exact add_le_add (hE (label j)) (max_le_max le_rfl (hG (label j)))
  let geom := Real.exp (2*s*(3*∑ i, ((support i).card : ℝ)))
  let X := ∏ i, ‖z i / (A i).det‖
  let Y := (∏ j, f j) * geom
  let Ycap := (∏ j, fCap j) * geom
  have hX : 0 ≤ X := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hY : 0 ≤ Y := by
    refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (Real.exp_pos _).le
    rw [hf j]
    exact add_nonneg (hext (label j)) (zero_le_one.trans (le_max_left _ _))
  have hYle : Y ≤ Ycap := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  have hgroup : ENNReal.ofReal X * ENNReal.ofReal Ycap = ∏ i, activity i := by
    have hE₀ x : 0 ≤ extCap x := (hext x).trans (hE x)
    have hrw := torusFirstTrees_occurrenceCosts_prod_eq n extCap gramCap hE₀ z (fun i => (A i).det)
      (fun i => 3*((support i).card : ℝ)) (2*s)
    rw [← ENNReal.ofReal_mul hX]
    have hEq : (2*s*(3*∑ i, ((support i).card : ℝ))) =
        2*s*∑ i, 3*((support i).card : ℝ) := by rw [Finset.mul_sum]
    unfold Ycap geom fCap
    rw [hEq]
    rw [show X = ∏ i, ‖z i / (A i).det‖ from rfl]
    dsimp only at hrw
    rw [hrw, ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro i _
      simp [activity, torusFirstTreesMovingSupportActivity, extCap, gramCap, q]
    · intro i _
      unfold firstNodeCompletedEnvelope
      positivity
  let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge k
      (support (firstTreeLabelledParent F j)) (support j.succ)
  have hbound : bound = (∏ i, activity i) * trees := by
    unfold bound firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
    rw [Finset.mul_sum]
    rfl
  constructor
  · have hh := h.1
    change _ ≤ ENNReal.ofReal X * (ENNReal.ofReal Y * trees) at hh
    rw [hbound, ← hgroup, mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hYle) bot_le) bot_le)
  · intro root
    let profile (x : QuotientHexVertex Γ) := Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)
    let L := ∑ j, profile (torusFirstTreesSelectedSite Γ S (label j))
    have hh := h.2 root
    change _ ≤ ENNReal.ofReal X * (ENNReal.ofReal (Y * L) * trees) at hh
    rw [ENNReal.ofReal_mul hY] at hh
    have hpin : L ≤ 2 * ∑ i, ∑ x ∈ support i, profile x := by
      have hy i := torusFirstTrees_physicalPatchSupport T (a i) (b i) (P i) (S i) (hB i) (hW i)
      exact torusFirstTrees_selectedPin_sum_le Γ S support (fun i => (hy i).1) (fun i => (hy i).2)
        profile (fun _ => (Real.exp_pos _).le)
    rw [hbound, ← hgroup]
    refine hh.trans ?_
    calc
      _ = (ENNReal.ofReal X * ENNReal.ofReal Y) * trees * ENNReal.ofReal L := by ac_rfl
      _ ≤ _ := mul_le_mul'
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hYle) bot_le) bot_le)
        (ENNReal.ofReal_le_ofReal hpin)

end TiltedIsing.Impl.RG
