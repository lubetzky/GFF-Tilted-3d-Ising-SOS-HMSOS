-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedHistory
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedGram
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
import Mathlib.Tactic

/-! # Summing the displaced selected row in the actual BBF coordinates -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators ContDiff

/-- Translate the black endpoint by the path offsets when the black leg
moves. When the white leg moves, translate it by the negatives of those
offsets. In either case the offsets track the signed black-minus-white
difference. The line weight is taken at the current intermediate site. -/
@[expose] noncomputable def sourceRGSelectedAxisRow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ s : ℝ)
    (endpoints : (JetLeg × (ℤ × ℤ)) × (JetLeg × (ℤ × ℤ)))
    (moveBlack : Bool) (u : ℤ × ℤ) : ℝ :=
  let l := endpoints.1
  let m := endpoints.2
  let black (z : ℤ × ℤ) := (l.1, if moveBlack then l.2 + z else l.2)
  let white (z : ℤ × ℤ) := (m.1, if moveBlack then m.2 else m.2 - z)
  let line (base step : ℤ × ℤ) :=
    s ^ 2 * jetKernelOneStepLineWeight κ s ((black base).2 - (white base).2) *
      ‖g.value (black (base + step)) (white (base + step)) -
        g.value (black base) (white base)‖
  (∑ k ∈ Finset.range u.1.natAbs,
    line (sourceDisplacementHorizontal u k) (u.1.sign, 0)) +
  ∑ k ∈ Finset.range u.2.natAbs,
    line (sourceDisplacementVertical u k) (0, u.2.sign)

/-- Adding the same anchor to both legs leaves each intermediate line
weight and pairing difference unchanged. -/
theorem sourceRGSelectedAxisRow_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ s : ℝ)
    (l m : JetLeg × (ℤ × ℤ)) (moveBlack : Bool) (u t : ℤ × ℤ) :
    sourceRGSelectedAxisRow g κ s ((l.1, l.2 + t), (m.1, m.2 + t)) moveBlack u =
      sourceRGSelectedAxisRow g κ s (l, m) moveBlack u := by
  have hb (d : ℤ × ℤ) :
      (if moveBlack then l.2 + t + d else l.2 + t) =
        (if moveBlack then l.2 + d else l.2) + t := by
    cases moveBlack <;> simp [add_right_comm]
  have hw (d : ℤ × ℤ) :
      (if moveBlack then m.2 + t else m.2 + t - d) =
        (if moveBlack then m.2 else m.2 - d) + t := by
    cases moveBlack <;> simp [add_sub_right_comm]
  simp only [sourceRGSelectedAxisRow, hb, hw, add_sub_add_right_eq_sub]
  have ht (d : ℤ × ℤ) := g.translate t
    (l.1, if moveBlack then l.2 + d else l.2)
    (m.1, if moveBlack then m.2 else m.2 - d)
  dsimp only at ht
  simp only [ht]

/-- The displaced row in parent coordinates equals the row obtained by
moving the actual selected occurrence in the original spatial configuration.
The parent can own either of the two selected slots. -/
theorem sourceRGSelectedAxisRow_eq_spatialEquiv
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v : {v : Fin (r + 1) // v ≠ root}) (moveBlack : Bool) (u : ℤ × ℤ) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root v
    sourceRGSelectedAxisRow g κ s
      (jetKernelOneStepParentEndpoints a h root pivot y v (x.val v.val - x.val P))
      moveBlack u = sourceRGSelectedAxisRow g κ s (z b, z w) moveBlack u := by
  classical
  intro z b w G P
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y w
  have hz (j : Fin (q + q + n)) :
      z j = ((jetKernelOneStepRelativeOccurrence a pivot y j).1,
        (jetKernelOneStepRelativeOccurrence a pivot y j).2 + x.val (a.owner j)) :=
    jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x j
  have hh := jetKernelOneStep_parent_slot_owners a h root v
  change (a.owner b = v.val ∧ a.owner w = P) ∨
    (a.owner b = P ∧ a.owner w = v.val) at hh
  rw [hz b, hz w]
  change sourceRGSelectedAxisRow g κ s
    ((l.1, l.2 + if a.owner b = v.val then x.val v.val - x.val P else 0),
      (m.1, m.2 + if a.owner b = v.val then 0 else x.val v.val - x.val P)) moveBlack u =
    sourceRGSelectedAxisRow g κ s
      ((l.1, l.2 + x.val (a.owner b)), (m.1, m.2 + x.val (a.owner w))) moveBlack u
  rcases hh with ⟨hb, hw⟩ | ⟨hb, hw⟩
  · simp only [hb, hw, ite_true, add_zero]
    have ht := sourceRGSelectedAxisRow_translate g κ s
      (l.1, l.2 + (x.val v.val - x.val P)) m moveBlack u (x.val P)
    simpa only [Prod.eta, add_assoc, sub_add_cancel] using ht.symm
  · have hn : P ≠ v.val := (renormalizedAnchorParent_adj G
        (wickSpanningTrees_isTree h.1.property).connected root v).ne.symm
    simp only [hb, hw, hn, ite_false, add_zero]
    have ht := sourceRGSelectedAxisRow_translate g κ s
      l (m.1, m.2 + (x.val v.val - x.val P)) moveBlack u (x.val P)
    simpa only [Prod.eta, add_assoc, sub_add_cancel] using ht.symm

/-- The selected axis row of an actual Wick history obeys the displaced
shell estimate in its parent anchor variable. This preserves both jet
orders and pays exactly one scaled displacement moment
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGShellParentAxisRow_of_rescaledJets
    (D : AdaptedInfraredCutoffData) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        ∀ {κ : ℝ}, κ ≤ c / 2 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
          (v : {v : Fin (r + 1) // v ≠ root}) (moveBlack : Bool) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
          let row t := sourceRGSelectedAxisRow (sourceRGShellPairing D G) κ s
            (endpoints t) moveBlack u
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (1 + (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order) *
              (s * ‖rgIntegerDisplacement u‖) := by
  classical
  obtain ⟨C, c, hC, hc, H⟩ := sourceShellSelectedAxisRows_of_rescaledJets D A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro j G hG hsupp hjets κ hκ r q n a h root pivot y v moveBlack u s endpoints row
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y w
  let ν := infraredLabelFlavor l.1.1
  let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) l.1.2 m.1.2 ν
  let reverse : Bool := decide (a.owner b ≠ v.val)
  have he (t : ℤ × ℤ) :
      endpoints t = ((l.1, l.2 + if a.owner b = v.val then t else 0),
        (m.1, m.2 + if a.owner b = v.val then 0 else t)) := rfl
  have hd (t : ℤ × ℤ) :
      (endpoints t).1.2 - (endpoints t).2.2 =
        (if reverse then -t else t) + (l.2 - m.2) := by
    rw [he]
    by_cases hb : a.owner b = v.val
    · simp [reverse, hb]
      abel
    · simp [reverse, hb]
      abel
  let line (base step t : ℤ × ℤ) :=
    let x := (if reverse then -t else t) + (l.2 - m.2) + base
    s ^ 2 * jetKernelOneStepLineWeight κ s x * ‖J (x + step) - J x‖
  let R (t : ℤ × ℤ) :=
    (∑ k ∈ Finset.range u.1.natAbs,
      line (sourceDisplacementHorizontal u k) (u.1.sign, 0) t) +
    ∑ k ∈ Finset.range u.2.natAbs, line (sourceDisplacementVertical u k) (0, u.2.sign) t
  have hR : Summable R ∧ (∑' t, R t) ≤
      C * s ^ (1 + l.1.2.order + m.1.2.order) * (s * ‖rgIntegerDisplacement u‖) :=
    H j G ν (hG ν) (hsupp ν) (hjets ν) l.1.2 m.1.2 hκ u (l.2 - m.2) reverse
  change Summable row ∧ (∑' t, row t) ≤
    C * s ^ (1 + l.1.2.order + m.1.2.order) * (s * ‖rgIntegerDisplacement u‖)
  by_cases hcolor : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      ν = infraredLabelFlavor m.1.1
  · have hr (t : ℤ × ℤ) : row t = R t := by
      have hp (z : ℤ × ℤ) :
          (if moveBlack then (endpoints t).1.2 + z else (endpoints t).1.2) -
            (if moveBlack then (endpoints t).2.2 else (endpoints t).2.2 - z) =
            (if reverse then -t else t) + (l.2 - m.2) + z := by
        rw [← hd]
        cases moveBlack <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> abel
      simp only [row, sourceRGSelectedAxisRow, sourceRGShellPairing,
        jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
      have hl : (endpoints t).1.1 = l.1 := rfl
      have hm : (endpoints t).2.1 = m.1 := rfl
      simp only [hl, hm, hcolor, true_and, ite_true, hp, add_assoc, R, line, ν, J]
    exact ⟨hR.1.congr (fun t => (hr t).symm), (tsum_congr hr).trans_le hR.2⟩
  · have hr (t : ℤ × ℤ) : row t = 0 := by
      have hl : (endpoints t).1.1 = l.1 := rfl
      have hm : (endpoints t).2.1 = m.1 := rfl
      simp [row, sourceRGSelectedAxisRow, sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, hl, hm, hcolor, ν]
    refine ⟨summable_zero.congr (fun t => (hr t).symm), ?_⟩
    rw [tsum_congr hr, tsum_zero]
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    positivity

/-- The selected-row estimate on the normalized shell of the matched
output. Its smallness threshold precedes the member, the scale and the
history, and the tested pairing is the one in its raw Gaussian step. -/
theorem matchedBulkFlow_parentAxisRow_of_causal (D : AdaptedInfraredCutoffData) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
      ∀ {κFlow ρ K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
        O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
        ∀ (j : ℕ) {κ : ℝ}, κ ≤ c / 2 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
          (v : {v : Fin (r + 1) // v ≠ root}) (moveBlack : Bool) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
          let row t := sourceRGSelectedAxisRow (sourceRGPairing D O.normalizedShells j) κ s
            (endpoints t) moveBlack u
          Summable row ∧ (∑' t, row t) ≤
            C * s ^ (1 + (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order) *
              (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨ε, A, B, hε, hA, hB, hjet⟩ := criticalCausalShells_rescaledJets_of_small_history D
  obtain ⟨C, c, hC, hc, hrow⟩ := sourceRGShellParentAxisRow_of_rescaledJets D hA hB
  refine ⟨ε, C, c, hε, hC, hc, ?_⟩
  intro κFlow ρ K O hflow hnorm hsmall j κ hκ r q n a h root pivot y v moveBlack u
  let Dh := criticalHalfCutoff D
  let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  have hscalar (k : ℕ) : |R.z k| ≤ ε := by
    cases k with
    | zero => rw [R.z_zero, abs_zero]; exact hε.le
    | succ k =>
      rw [← show O.referenceNormalization (k + 1) / O.referenceNormalization k - 1 =
        R.z (k + 1) from hnorm.ratio_eq_scalarJet k]
      exact (hnorm.2.2 k).trans hsmall
  obtain ⟨_, _, _, _, _, hhistory, _, _, hshell, _, _⟩ := hflow
  have hshell' : O.normalizedShells =
      criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false := by
    dsimp only [R]
    rw [hhistory]
    exact hshell
  have hj := hjet R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2)
    false j (fun k _ => hscalar k) j le_rfl
  rw [hshell']
  exact hrow j _ (fun w => (hj w).1) (fun w => (hj w).2.1) (fun w => (hj w).2.2)
    hκ a h root pivot y v moveBlack u

/-! ## Statement

The row is on the selected black and white slots of the actual Wick
history. Its anchor variable is the child anchor minus the parent anchor.
The two values of `moveBlack` describe the same oriented line difference.
The bounds retain `s²` from the site sum and both jet powers. The additional
`s * ‖u‖` is the first moment from the moved marked leg in the proof of Proposition 5.31 [`prop:source-flow-bound`].
The theorem sums a single selected line. The total history sum still uses
the other lines, the residual Gram determinant and the input masses. -/

end TiltedIsing.Impl.RG
