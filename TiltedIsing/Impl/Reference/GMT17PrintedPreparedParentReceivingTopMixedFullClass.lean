-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedQuadraticCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchRawMass
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlateau
import Mathlib.Tactic

/-! # The incoming class of a first positive-shell mixed branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem mixed_history_guards (a w z : ℝ) (hz : |z| ≤ 1 / 96) :
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    (∀ i, 1 + (s i).2 ≠ 0) ∧ (∀ i, dressingDefined i.val (s i).2) ∧
      (∀ i, ‖((s i).2 : ℂ)‖ < 1) := by
  intro s
  have hguard (i : Fin 2) : ‖((s i).2 : ℂ)‖ ≤ 1 / 2 := by
    fin_cases i
    · norm_num [s]
    · simp only [s, Complex.norm_real, Real.norm_eq_abs]
      exact hz.trans (by norm_num)
  have hZ (i : Fin 2) : 1 + (s i).2 ≠ 0 := by
    have h := hguard i
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    intro he
    have hh : (s i).2 = -1 := by linarith only [he]
    norm_num [hh] at h
  have hD (i : Fin 2) : dressingDefined i.val (s i).2 := by
    intro p _ he
    have h := chartDressing_norm_lower (hguard i) i.val p
    have hc : 1 + ((s i).2 : ℂ) * (cutoffLift i.val p : ℂ) = 0 := by exact_mod_cast he
    rw [hc, norm_zero] at h
    norm_num at h
  exact ⟨hZ, hD, fun i => (hguard i).trans_lt (by norm_num)⟩

/-- The balanced quadratic packet of the actual prepared mixed branch
has the sampled child's signed sum at receiver two. -/
theorem printedPreparedShellOne_mixedBranch_prepared_hasSum_quadratic_of_balanced (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z w' z' : ℝ),
      |a| < r → |w| < r → |z| ≤ 1 / 96 → |z'| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 2),
      InfraredBalancedLabels q.color →
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
          .inr τ} => (printedPreparedReceivingRepresentative D 2
            ((O.term v.val).normalize (1 + (z' : ℂ)))).lowForm 0 (preparedParentCellProbe D q))
        ((printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)).lowForm 0
          (preparedParentCellProbe D q)) := by
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedShellOne_mixedBranch_hasSum_printed D
  obtain ⟨κ, b, r₁, hκ, hb, hr₁, hMass⟩ := printedPreparedShellOne_mixedBranch_rawReceivingMass D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a w z w' z' ha hw hz hz' k trees q hq R s g O τ
  obtain ⟨hZ, hD, hg⟩ := mixed_history_guards a w z hz
  let I := {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ}
  let K (v : I) := (O.term v.val).normalize (1 + (z' : ℂ))
  have hm := hMass a w z z' (ha.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) hz hz' trees
  have hraw (Q : Probe 2 2) :
      HasSum (fun v : I => (K v).lowForm 0 (preparedParentCellProbe D Q))
        (rescaleEven z' 0 * (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          torusPairing (preparedParentChargeProbe Q γ) (printedPreparedTreeQuadraticSymbol a 1 s τ γ))) := by
    have h := hRaw a w z (ha.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) hz trees 0 Q
    change HasSum (fun v : I => (O.term v.val).lowForm 0 (preparedParentCellProbe D Q))
      (printedPreparedFibreFactor 2 * preparedParentSampledForestFibre D a 0 s 0 Q (.inr τ)) at h
    rw [printedPreparedTree_sampledQuadraticFibre_eq D a 0 s τ hZ hD (hg _) Q] at h
    refine (h.mul_left (rescaleEven z' 0)).congr_fun fun v => ?_
    rw [← JetKernel.lowForm_smul]
    have hv : (K v).value 2 = ((O.term v.val).smul (rescaleEven z' 0)).value 2 := by
      funext α x
      simp [K, JetKernel.normalize, JetKernel.smul, rescaleEven, Complex.ofReal_add]
    simp only [JetKernel.lowForm, Nat.zero_add, hv]
  have h := printedPreparedReceiving_quadratic_hasSum_of_raw D a z' 1 s τ hZ hD K
    hκ hb hm.1 hm.2.1 hraw q hq
  have hL := printedPreparedSampledMixedBranch_lowForm_eq_printedFibre D a s hZ hD trees
    (fun i => by cases trees i <;> trivial) rfl hg w' z' 0 q (Or.inr hq)
  exact hL.symm ▸ h

/-- All even degrees of the actual prepared mixed branch have the
same signed receiving sum as the sampled child. -/
theorem printedPreparedShellOne_mixedBranch_prepared_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z w' z' : ℝ),
      |a| < r → |w| < r → |z| ≤ 1 / 96 → |z'| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0)
        (d : ℕ) (q : Probe 2 (2 * (d + 1))),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      HasSum (fun v : {v : O.Ix //
        printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ} =>
          (printedPreparedReceivingRepresentative D 2 ((O.term v.val).normalize (1 + (z' : ℂ)))).lowForm
            (2 * d) (preparedParentCellProbe D q))
        ((printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)).lowForm
          (2 * d) (preparedParentCellProbe D q)) := by
  obtain ⟨r₁, hr₁, H₁⟩ := printedPreparedShellOne_mixedBranch_prepared_hasSum_quadratic_of_balanced D
  obtain ⟨r₂, hr₂, H₂⟩ := printedPreparedShellOne_mixedBranch_prepared_hasSum_quartic D
  obtain ⟨r₃, hr₃, H₃⟩ := printedPreparedShellOne_mixedBranch_prepared_hasSum_high D
  let r := min r₁ (min r₂ r₃)
  refine ⟨r, lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro a w z w' z' ha hw hz hz' k trees d q R s g O τ
  have h₁ : r ≤ r₁ := min_le_left _ _
  have h₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  rcases d with _ | _ | d
  · by_cases hq : InfraredBalancedLabels q.color
    · exact H₁ a w z w' z' (ha.trans_le h₁) (hw.trans_le h₁) hz hz' trees q hq
    · exact printedPreparedShellOne_mixedBranch_prepared_hasSum_quadratic_of_unbalanced D a w z w' z' trees q hq
  · exact H₂ a w z w' z' (ha.trans_le h₂) (hw.trans_le h₂) hz hz' trees q
  · exact H₃ a w z w' z' (ha.trans_le h₃) (hw.trans_le h₃) hz trees (d + 2) (by omega) q

/-- On the branching tags at receiver two, the actual prepared-address
sum has exactly the signed printed placement value, with the external
factorial. This is the prepared-child transport on those tags. -/
theorem printedPreparedShellOne_mixedBranch_prepared_hasSum_printed (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z z' : ℝ),
      |a| < r → |w| < r → |z| ≤ 1 / 96 → |z'| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0)
        (d : ℕ) (q : Probe 2 (2 * (d + 1))),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      HasSum (fun v : {v : O.Ix //
        printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ} =>
          (printedPreparedReceivingRepresentative D 2 ((O.term v.val).normalize (1 + (z' : ℂ)))).lowForm
            (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions 1, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord z')) d γ)) := by
  obtain ⟨r₀, hr₀, H⟩ := printedPreparedShellOne_mixedBranch_prepared_hasSum D
  obtain ⟨r₁, hr₁, Hzero⟩ := printedPreparedShellOne_mixedBranch_preparedQuadratic_eq_zero_of_unbalanced D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a w z z' ha hw hz hz' k trees d q R s g O τ
  obtain ⟨hZ, hD, hg⟩ := mixed_history_guards a w z hz
  by_cases hq : 0 < d ∨ InfraredBalancedLabels q.color
  · have hL := printedPreparedSampledMixedBranch_lowForm_eq_printedFibre D a s hZ hD trees
      (fun i => by cases trees i <;> trivial) rfl hg 0 z' d q hq
    have h := H a w z 0 z' (ha.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) hz hz' trees d q
    change HasSum _ ((printedPreparedSampledChildKernel D a 1 s 0 z' (.inr τ)).lowForm
      (2 * d) (preparedParentCellProbe D q)) at h
    exact hL ▸ h
  · have hd : d = 0 := by omega
    subst d
    have hQ : ¬ InfraredBalancedLabels q.color := fun h => hq (Or.inr h)
    have hz₀ := Hzero a w z z' (ha.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) hz trees q hQ
    change (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions 1, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord z')) 0 γ)) = 0 at hz₀
    simp only [hz₀, mul_zero]
    exact hasSum_zero.congr_fun fun _ => quadratic_lowForm_eq_zero_of_unbalanced D _ q hQ

/-- The actual recursively prepared chart fibre and the sampled child agree
on the entire closed receiving plateau, in every degree, at this mixed
branch. The two prescribed quartics remain independent of its jets. -/
theorem printedPreparedShellOne_mixedBranch_prepared_lowEquivalent (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z w' z' : ℝ),
      |a| < r → |w| < r → |z| ≤ 1 / 96 → |z'| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      let C := JetKernel.tsum (fun v : {v : O.Ix //
        printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ} =>
          printedPreparedReceivingRepresentative D 2 ((O.term v.val).normalize (1 + (z' : ℂ))))
      C.LowEquivalent (chartCellSamplingRadius D 2)
        (printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)) := by
  obtain ⟨κ, b, r₀, hκ, hb, hr₀, HM⟩ := printedPreparedShellOne_mixedBranch_rawReceivingMass D
  obtain ⟨r₁, hr₁, H⟩ := printedPreparedShellOne_mixedBranch_prepared_hasSum D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a w z w' z' ha hw hz hz' k trees R s g O τ C
  obtain ⟨hZ, hD, _⟩ := mixed_history_guards a w z hz
  let t := infraredScale D 2
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hM := (HM a w z z' (ha.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) hz hz' trees).2.2
  have hL := printedPreparedSampledChildKernel_finiteAt_zero D a 1 s hZ hD w' z' (.inr τ) b t
  apply printedPrepared_chartFibre_lowEquivalent_of_probeHasSum D (by decide) _ _
    hκ.le hb' ht hM hL
  exact H a w z w' z' (ha.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) hz hz' trees

end TiltedIsing.Impl.Reference.GMT17Printed
