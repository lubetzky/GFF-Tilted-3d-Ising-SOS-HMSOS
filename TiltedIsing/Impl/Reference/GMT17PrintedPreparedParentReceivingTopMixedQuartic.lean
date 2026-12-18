-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedPrepared
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchRawMass
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuartic
import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import Mathlib.Tactic

/-! # Receiving the first mixed branch in degree four -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- At receiver two the actual normalized and prepared chart addresses
of a first positive-shell mixed branch sum to the sampled child on
every common four-leg probe. The signed quartic subtraction acts on the
same addresses as the raw fibre, with the two prescribed quartics
independent of the collapsed coefficient. -/
theorem printedPreparedShellOne_mixedBranch_prepared_hasSum_quartic (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z w' z' : ℝ),
      |a| < r → |w| < r → |z| ≤ 1 / 96 → |z'| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 4),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
          .inr τ} => (printedPreparedReceivingRepresentative D 2
            ((O.term v.val).normalize (1 + (z' : ℂ)))).lowForm 2 (preparedParentCellProbe D q))
        ((printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)).lowForm 2
          (preparedParentCellProbe D q)) := by
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedShellOne_mixedBranch_hasSum_printed D
  obtain ⟨κ, b, r₁, hκ, hb, hr₁, hMass⟩ := printedPreparedShellOne_mixedBranch_rawReceivingMass D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a w z w' z' ha hw hz hz' k trees q R s g O τ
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
  have hg (i : Fin 2) : ‖((s i).2 : ℂ)‖ < 1 := (hguard i).trans_lt (by norm_num)
  let I := {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ}
  let K (v : I) := (O.term v.val).normalize (1 + (z' : ℂ))
  have hm := hMass a w z z' (ha.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) hz hz' trees
  have hraw (Q : Probe 2 4) :
      HasSum (fun v : I => (K v).lowForm 2 (preparedParentCellProbe D Q))
        (rescaleEven z' 1 * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          torusPairing (preparedParentChargeProbe Q γ) (printedPreparedTreeQuarticSymbol a 1 s τ γ))) := by
    have h := hRaw a w z (ha.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) hz trees 1 Q
    change HasSum (fun v : I => (O.term v.val).lowForm 2 (preparedParentCellProbe D Q))
      (printedPreparedFibreFactor 4 * preparedParentSampledForestFibre D a 0 s 1 Q (.inr τ)) at h
    rw [printedPreparedTree_sampledQuarticFibre_eq D a 0 s τ hZ hD (hg _) Q] at h
    exact (h.mul_left (rescaleEven z' 1)).congr_fun fun v =>
      normalizedRawQuartic_lowForm (O.term v.val) z' (preparedParentCellProbe D Q)
  have h := printedPreparedReceiving_quartic_hasSum_of_raw D a z' 1 s τ hZ hD K hκ hb hm.2.1 hraw q
  have hL := printedPreparedSampledMixedBranch_lowForm_eq_printedFibre D a s hZ hD trees
    (fun i => by cases trees i <;> trivial) rfl hg w' z' 1 q (Or.inl Nat.one_pos)
  exact hL.symm ▸ h

end TiltedIsing.Impl.Reference.GMT17Printed
