-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSignedSuccessor
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFibreScaleTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSignedSuccessor
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Both signed fibre sums for the recursively prepared printed roots -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private def receivingRootsTag (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) :
    (j : ℕ) → (printedPreparedReceivingRoots D a w z j).Ix → ShellTree j
  | 0 => printedPreparedShellOneTree D a (z 1)
  | j + 1 => receivingChildTag (receivingRootsTag D a w z j)

/-- The actual recursively prepared printed roots satisfy both signed
fibre sums. One activity radius works for all depths, at the prescribed
ratios and with the external factorial for every even output degree. -/
theorem printedPreparedReceivingRoots_fibreTransport (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ),
      0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ i, |w i| ≤ η) → (∀ i, |z i| ≤ 1 / 96) →
      PrintedPreparedFibreTransport D a w z (printedPreparedReceivingRoots D a w z) := by
  obtain ⟨κ, b, C, r, c₁, cΓ, hκ, hb, hC, hr, _, hc₁, hcΓ, hreserve, Hmass⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  obtain ⟨r₀, hr₀, Hseed⟩ := printedPreparedShellOneSeed_hasSum_fibre D
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hcΓ.le
  let ε := min r (min (r₀ / 2) (1 / (1 + lam * C)))
  have hε : 0 < ε := lt_min hr (lt_min (half_pos hr₀) (by positivity))
  refine ⟨ε, hε, ?_⟩
  intro a w z η hη hηε ha hw₀ hz₀ hw hg
  have hηr : η ≤ r := hηε.trans (min_le_left _ _)
  have hηr₀ : |a| < r₀ :=
    ((ha.trans hηε).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr₀)
  have hsmall : lam * (C * η) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + lam * C)).mp
      (hηε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [h, hη]
  let R := printedPreparedReceivingRoots D a w z
  let child := receivingRootsTag D a w z
  let hist (j : ℕ) : ShellHistory j := fun i => (w i, z i)
  have hinit (j : ℕ) : hist j 0 = (bareCoordinate a, 0) := Prod.ext hw₀ hz₀
  have hhalf (i : ℕ) : ‖(z i : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hg i).trans (by norm_num)
  have hZ (i : ℕ) : 1 + z i ≠ 0 := by
    intro h
    linarith [(abs_le.mp (hg i)).1]
  have hζ (i : ℕ) : (1 : ℂ) + (z i : ℂ) ≠ 0 := by exact_mod_cast hZ i
  have hζguard (i : ℕ) : ‖(1 : ℂ) + (z i : ℂ) - 1‖ ≤ 1 / 96 := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hg i
  have hD (i : ℕ) : dressingDefined i (z i) := by
    intro k _ hk
    have hc : 1 + (z i : ℂ) * (cutoffLift i k : ℂ) = 0 := by exact_mod_cast hk
    have H := chartDressing_norm_lower (hhalf i) i k
    rw [hc, norm_zero] at H
    norm_num at H
  have hreserve₀ := hreserve 1 (by norm_num)
  rw [norm_one, mul_one, one_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))] at hreserve₀
  have hStep (j : ℕ) (hIn : PrintedPreparedSignedIncoming D a (z (j + 1))
      (hist j) (R j) (child j)) :
      let U := (R j).insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
      let O := U.contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory (hist (j + 1))))
      ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d),
        let tag : Unit ⊕ ShellTree (j + 1) := τ.map (fun _ => ()) id
        HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (child j) v = tag} =>
          (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) *
            preparedParentSampledForestFibre D a j (hist (j + 1)) d q τ) := by
    obtain ⟨_, hNorm, _, ⟨S₀⟩⟩ := Hmass η hη hηr a w z ha hz₀ hw hg j
    let Q : JetKernelTreeNormParameters :=
      ⟨0, b, infraredScale D (j + 1), zero_lt_one.trans_le hb, S₀.scale_pos⟩
    apply printedPreparedOutput_hasSum_of_signedIncoming D a (hist (j + 1))
      (hinit _) (fun i => hg i) (fun i => hZ i) (fun i => hD i) (R j) Q S₀
      rfl hreserve₀ (C * η) (by positivity) hsmall (child j) hIn
    exact (ENNReal.tsum_le_tsum fun i => JetKernel.normAt_le_of_spatialWeight_le _
      S₀.scale_pos.le hκ.le).trans hNorm
  have hIncoming (j : ℕ) :
      PrintedPreparedSignedIncoming D a (z (j + 1)) (hist j) (R j) (child j) := by
    induction j with
    | zero =>
      intro τ d q
      have hs : hist 0 = fun _ => (bareCoordinate a, 0) := by
        funext i
        rw [Fin.eq_zero i, hinit 0]
      rw [hs]
      exact Hseed a (z 1) hηr₀ (hg 1) d q τ
    | succ j ih =>
      obtain ⟨hMass, _, ⟨S⟩, _⟩ := Hmass η hη hηr a w z ha hz₀ hw hg j
      let U := (R j).insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory (hist (j + 1)))
      let ζ : ℂ := 1 + (z (j + 2) : ℂ)
      obtain ⟨hpre, hK⟩ := printedPrepared_rawReceivingMass_of_joinedMass D (j + 1) U g S
        hκ.le (zero_lt_one.trans_le hb) ζ (hζ _) (hζguard _) (hreserve ζ (hζguard _))
        (by positivity : 0 ≤ C * η) hsmall hMass
      exact printedPreparedReceivingRoots_signedSuccessor_of_output D a w z (child j) hκ hb
        (hhalf _) (fun i => hZ i) (fun i => hD i) hpre hK
        (fun τ d q => hStep j ih d q (.inr τ))
  intro j
  refine ⟨child j, printedPreparedOutputTree (child j), ?_, ?_⟩
  · intro d q τ
    exact hIncoming j τ d q
  · intro d q τ
    have H := hStep j (hIncoming j) d q τ
    rcases τ with v | τ <;> exact H

/-- A fixed auxiliary datum provides one activity interval for the
signed fibre identities on all receiver data, including resizes. -/
theorem printedPreparedReceivingRoots_fibreTransport_uniform (E : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ),
      0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ i, |w i| ≤ η) → (∀ i, |z i| ≤ 1 / 96) →
      PrintedPreparedFibreTransport D a w z (printedPreparedReceivingRoots D a w z) := by
  obtain ⟨ε, hε, H⟩ := printedPreparedReceivingRoots_fibreTransport E
  refine ⟨ε, hε, ?_⟩
  intro D a w z η hη hab ha hw₀ hz₀ hw hz
  have hg (j : ℕ) : ‖(z (j + 1) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hz _).trans_lt (by norm_num)
  exact printedPreparedInheritedFibreTransport_of_auxiliaryDatum D E a w z hg
    (H a w z η hη hab ha hw₀ hz₀ hw hz)

/-- One activity interval identifies every actual incoming child with
its sampled representative on the full receiving plateau, uniformly
over receiver data. The displayed child tag is the one used in both
signed fibre sums. -/
theorem printedPreparedReceivingRoots_incomingClasses_uniform (E : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ),
      0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ i, |w i| ≤ η) → (∀ i, |z i| ≤ 1 / 96) →
      ∀ j : ℕ,
        let R := printedPreparedReceivingRoots D a w z j
        let U := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
        let past : ShellHistory j := fun i => (w i, z i)
        ∃ child : R.Ix → ShellTree j,
          PrintedPreparedSignedIncoming D a (z (j + 1)) past R child ∧
          ∀ τ : Unit ⊕ ShellTree j,
            (JetKernel.tsum (fun v : {v : U.Ix // v.map id child = τ} => U.term v.val)).LowEquivalent
              (chartCellSamplingRadius D (j + 1))
              (printedPreparedSampledChildKernel D a j past (w (j + 1)) (z (j + 1)) τ) := by
  obtain ⟨ε, hε, HF⟩ := printedPreparedReceivingRoots_fibreTransport_uniform E
  obtain ⟨κ, b, C, r, hκ, hb, _, hr, _, HM⟩ :=
    printedPreparedReceivingRoots_joinedMass_of_ratioGuard E
  refine ⟨min ε r, lt_min hε hr, ?_⟩
  intro D a w z η hη hle ha hw₀ hz₀ hw hz j R U past
  obtain ⟨child, _, hChild, _⟩ :=
    HF D a w z η hη (hle.trans (min_le_left _ _)) ha hw₀ hz₀ hw hz j
  have hZ (i : Fin (j + 1)) : 1 + (past i).2 ≠ 0 := by
    intro he
    change 1 + z i = 0 at he
    linarith [(abs_le.mp (hz i)).1]
  have hD (i : Fin (j + 1)) : dressingDefined i.val (past i).2 := by
    intro k _ hk
    have hr : ‖(z i : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hz i).trans (by norm_num)
    have hc : 1 + (z i : ℂ) * (cutoffLift i.val k : ℂ) = 0 := by exact_mod_cast hk
    have H := chartDressing_norm_lower hr i.val k
    rw [hc, norm_zero] at H
    norm_num at H
  have hc := printedPreparedSampledChild_fullCoefficient D a j past
    (Prod.ext hw₀ hz₀) (fun i => hz i) (w (j + 1)) (z (j + 1))
  have hSigned : PrintedPreparedSignedIncoming D a (z (j + 1)) past R child :=
    fun τ d q => hChild d q τ
  have hs : 0 < infraredScale E (j + 1) := div_pos E.dStar.property (by positivity)
  have hmass : (∑' v, (U.term v).normAt κ b (infraredScale E (j + 1))) < ⊤ := by
    have HR : R = printedPreparedReceivingRoots E a w z j :=
      printedPreparedInheritedRoots_eq D E a w z j
    unfold U
    rw [HR, preparedParentPrintedQuarticKernel_eq_of_positive D E (Nat.succ_pos j)]
    exact (HM η hη (hle.trans (min_le_right _ _)) a w z ha hz₀ hw hz j).2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨child, hSigned, ?_⟩
  exact printedPreparedIncoming_lowEquivalent_of_signedFibre D a (w (j + 1)) (z (j + 1))
    past hZ hD R child hκ.le (zero_lt_one.trans_le hb) hs (fun τ => hc (.inr τ)) hSigned hmass

end TiltedIsing.Impl.Reference.GMT17Printed
