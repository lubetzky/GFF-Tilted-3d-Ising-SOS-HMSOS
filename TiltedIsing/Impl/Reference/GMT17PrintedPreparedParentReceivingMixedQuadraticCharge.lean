-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadratic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedPrepared
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadratic
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticChargePairing
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticFold
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import TiltedIsing.Impl.RG.JetKernelLowLabelSelection
import Mathlib.Tactic

/-! # Signed cancellation of suppressed quadratic charge packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory Filter
open scoped Topology

private theorem treeQuadratic_sine_eq_zero_of_raw {l : ℕ} (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (α : Fin 2 → Fin 4)
    (hRaw : ∀ q : Probe l 2, q.color = α →
      (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (printedPreparedTreeQuadraticSymbol a j s τ γ)) = 0) :
    let F := printedPreparedTreeQuadraticSymbol a j s τ
    let g (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    ∀ p : Momentum,
      (∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (g c) p) = 0 := by
  intro F g p
  let G (k : Momentum) := ∑ c : Fin 4,
    (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) * g c k
  let V (q : Probe l 2) := ∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)
  have hV (q : Probe l 2) (hc : q.color = α) : V q = 0 := hRaw q hc
  have hNative : HasConservingGerm V α (preparedParentChargeDensity α F ∘ conservingMomenta) :=
    preparedParent_charge_hasConservingGerm α F (continuous_printedPreparedTreeQuadraticSymbol a j s τ hZ hD)
  have hZero : HasConservingGerm V α (fun _ => 0) :=
    ⟨1, zero_lt_one, continuousOn_const, fun q hq _ => by simp [hV q hq, conservingPairing]⟩
  let L : Momentum → FreeMomenta 1 := fun k _ => k
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    have hc : Continuous L := continuous_pi fun _ => continuous_id
    exact hc.continuousAt
  have hgerm : G =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [(hNative.eventuallyEq hZero).comp_tendsto hL] with k hk
    change preparedParentChargeDensity α F (conservingMomenta (L k)) = 0 at hk
    rw [quadratic_conserving_tuple, preparedParentChargeDensity_quadratic_conserving] at hk
    exact (mul_eq_zero.mp hk).resolve_left (Complex.exp_ne_zero _)
  have hx : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0 : Momentum)) :=
    (show ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) 0 by fun_prop)
  have hy : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 (0 : Momentum)) :=
    (show ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) 0 by fun_prop)
  have hz : printedQuadraticSineJet G p = 0 := by
    have h₁ := (hgerm.comp_tendsto hx).deriv_eq
    have h₂ := (hgerm.comp_tendsto hy).deriv_eq
    simpa [printedQuadraticSineJet, Function.comp_def, deriv_const] using
      congrArg₂ (fun x y : ℂ => x * (Real.sin p.1 : ℂ) + y * (Real.sin p.2 : ℂ)) h₁ h₂
  have hdiff (c : Fin 4) : DifferentiableAt ℝ (fun t : ℝ => g c (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => g c (0, t)) 0 := by
    have hc := (printedPreparedTreeQuadraticSymbol_sineJet a j s τ hZ hD c).1
    exact ⟨(hc.comp (by fun_prop)).differentiableAt, (hc.comp (by fun_prop)).differentiableAt⟩
  have hsum : printedQuadraticSineJet G p =
      ∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (g c) p := by
    unfold G
    rw [quadraticSineJet_sum Finset.univ _ (fun c _ => ⟨(hdiff c).1.const_mul _, (hdiff c).2.const_mul _⟩)]
    apply Finset.sum_congr rfl
    intro c _
    exact quadraticSineJet_mul _ _ (hdiff c) _
  exact hsum.symm.trans hz

private theorem treeQuadratic_subtraction_pairing {l : ℕ} (a z : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (q : Probe (l + 1) 2) :
    let F := printedPreparedTreeQuadraticSymbol a j s τ
    let P := printedPreparedTreePreparedQuadraticSymbol a z j s τ
    let g (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    rescaleEven z 0 * (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
      (∑ γ, torusPairing (preparedParentChargeProbe q γ) (P γ)) =
      rescaleEven z 0 * conservingPairing q (fun p =>
        positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
          ∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
            printedQuadraticSineJet (g c) (p 0)) := by
  intro F P g
  have hF : ∀ γ, Continuous (F γ) := continuous_printedPreparedTreeQuadraticSymbol a j s τ hZ hD
  rw [preparedParent_chargeQuadratic_conservingPairing _ _ hF,
    preparedParent_chargeQuadratic_conservingPairing _ _ (continuous_printedPreparedTreePreparedQuadraticSymbol a z j s τ hZ hD)]
  let A := preparedParentChargeDensity q.color F ∘ conservingMomenta
  let B := preparedParentChargeDensity q.color P ∘ conservingMomenta
  let C (p : FreeMomenta 1) :=
    positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
      ∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
        printedQuadraticSineJet (g c) (p 0)
  let ζ := rescaleEven z 0
  have hB (p : FreeMomenta 1) : ζ * A p - B p = ζ * C p := by
    dsimp only [A, B, C, Function.comp_apply]
    rw [quadratic_conserving_tuple, preparedParentChargeDensity_quadratic_conserving,
      preparedParentChargeDensity_quadratic_conserving]
    have hP (c : Fin 4) : P (fun _ => c) ![-p 0,p 0] =
        ζ * (g c (p 0) - printedQuadraticSineJet (g c) (p 0)) :=
      printedPreparedTreeQuadraticSymbol_prepared a z j s τ hZ hD c (p 0)
    let d (c : Fin 4) := chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)
    have hmul (c : Fin 4) : d c * (ζ * (g c (p 0) - printedQuadraticSineJet (g c) (p 0))) =
        ζ * (d c * g c (p 0) - d c * printedQuadraticSineJet (g c) (p 0)) := by ring
    have hSum : (∑ c : Fin 4, d c * P (fun _ => c) ![-p 0,p 0]) =
        ζ * ((∑ c, d c * g c (p 0)) - ∑ c, d c * printedQuadraticSineJet (g c) (p 0)) := by
      calc
        _ = ∑ c : Fin 4, ζ * (d c * g c (p 0) - d c * printedQuadraticSineJet (g c) (p 0)) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [hP]
          exact hmul c
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    let χ := positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0)
    change ζ * (χ * ∑ c, d c * g c (p 0)) -
      χ * (∑ c : Fin 4, d c * P (fun _ => c) ![-p 0,p 0]) =
        ζ * (χ * ∑ c : Fin 4, d c * printedQuadraticSineJet (g c) (p 0))
    rw [hSum]
    ring
  have hAint := integrable_quadraticConservingTest q A (quadratic_charge_density_continuous _ _ hF)
  have hBint := integrable_quadraticConservingTest q B (quadratic_charge_density_continuous _ _ (continuous_printedPreparedTreePreparedQuadraticSymbol a z j s τ hZ hD))
  change ζ * conservingPairing q A - conservingPairing q B = ζ * conservingPairing q C
  unfold conservingPairing
  have hmul (p : FreeMomenta 1) :
      ζ * (A p * conservingWeight q p) - B p * conservingWeight q p =
        ζ * (C p * conservingWeight q p) := by
    simpa only [sub_mul, mul_assoc] using congrArg (· * conservingWeight q p) (hB p)
  have hInt := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hmul)
  rw [integral_sub (hAint.const_mul _) hBint, integral_const_mul, integral_const_mul] at hInt
  linear_combination (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 1))⁻¹ * hInt

/-- If the raw two-leg packet vanishes for a charge word, the signed
prepared placement sum still vanishes there. The sine subtraction is
taken after the signed placement sum using the first spatial moment. -/
theorem printedPreparedTree_preparedQuadratic_eq_zero_on_positiveProbe_of_raw {l : ℕ} (a z : ℝ)
    (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (q : Probe (l + 1) 2)
    (hRaw : ∀ Q : Probe (l + 1) 2, Q.color = q.color →
      (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe Q γ)
        (printedPreparedTreeQuadraticSymbol a j s τ γ)) = 0) :
    (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 0 γ)) = 0 := by
  have h := treeQuadratic_subtraction_pairing a z j s τ hZ hD q
  have hS := treeQuadratic_sine_eq_zero_of_raw a j s τ hZ hD q.color hRaw
  simp only [hS, hRaw q rfl, mul_zero, zero_sub, conservingPairing, zero_mul, integral_zero, neg_eq_zero] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro γ _
  let countPositions : Countable (τ.Positions j) := τ.countable_positions j
  let P (p : τ.Positions j) : TreeWords := (τ.words a j s 0 p).flatMap (prepareWord z)
  exact (treeWords_hasSum_torusPairing_of_symbolMass (d := 0) P (preparedParentChargeProbe q γ)
    (treePlacement_prepared_symbolMass_summable a z j s τ hZ hD)).tsum_eq

/-- The positive-probe cancellation on the original outgoing test shell. -/
theorem printedPreparedTree_preparedQuadratic_eq_zero_of_raw (a z : ℝ)
    (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (q : Probe (j + 1) 2)
    (hRaw : ∀ Q : Probe (j + 1) 2, Q.color = q.color →
      (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe Q γ)
        (printedPreparedTreeQuadraticSymbol a j s τ γ)) = 0) :
    (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) 0 γ)) = 0 :=
  printedPreparedTree_preparedQuadratic_eq_zero_on_positiveProbe_of_raw a z j s τ hZ hD q hRaw

private theorem quadratic_lowForm_eq_zero_of_unbalanced (D : InfraredShellData) {l : ℕ}
    (K : JetKernel chartCellFermi) (q : Probe l 2) (h : ¬ InfraredBalancedLabels q.color) :
    K.lowForm 0 (preparedParentCellProbe D q) = 0 := by
  let φ (i : Fin 2) := preparedParentCellPacket D (q.packet i) (q.color i)
  have hForm : K.lowForm 0 (preparedParentCellProbe D q) =
      K.lowForm 0 (jetLowSelectLabels q.color φ) := by
    simp only [φ, K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm,
      preparedParentCellProbe_select_value D q]
  rw [hForm, K.lowForm_selectLabels]
  have hK (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
      K.value 2 (fun i => (q.color i, m i)) x = 0 :=
    K.support _ _ (fun hh => h hh.2.2) x
  simp [hK]

/-- On a first positive-shell mixed branch the two-leg subtraction
retains charge balance on the common tested packet. The raw
cancellation follows from the actual chart fibre, and the signed
sine jet is transported before testing the prepared placement sum. -/
theorem printedPreparedShellOne_mixedBranch_preparedQuadratic_eq_zero_of_unbalanced
    (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z z' : ℝ), |a| < r → |w| < r → |z| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 2),
      ¬ InfraredBalancedLabels q.color →
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions 1, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord z')) 0 γ)) = 0 := by
  obtain ⟨r, hr, hRaw⟩ := printedPreparedShellOne_mixedBranch_hasSum_printed D
  refine ⟨r, hr, ?_⟩
  intro a w z z' ha hw hz k trees q hq s τ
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
  have hlast : ‖((s (Fin.last 1)).2 : ℂ)‖ < 1 := (hguard _).trans_lt (by norm_num)
  apply printedPreparedTree_preparedQuadratic_eq_zero_of_raw a z' 1 s τ hZ hD q
  intro Q hQ
  have hQ' : ¬ InfraredBalancedLabels Q.color := hQ.symm ▸ hq
  have h := (hRaw a w z ha hw hz trees 0 Q).tsum_eq
  let R := printedPreparedShellOneSeed D a z
  let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
  let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
  change (∑' v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ},
      (O.term v.val).lowForm 0 (preparedParentCellProbe D Q)) =
    printedPreparedFibreFactor 2 * preparedParentSampledForestFibre D a 0 s 0 Q (.inr τ) at h
  rw [printedPreparedTree_sampledQuadraticFibre_eq D a 0 s τ hZ hD hlast Q] at h
  let I := {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v = .inr τ}
  have hs : (∑' v : I, (O.term v.val).lowForm 0 (preparedParentCellProbe D Q)) = 0 :=
    (tsum_congr fun v : I => quadratic_lowForm_eq_zero_of_unbalanced D (O.term v.val) Q hQ').trans tsum_zero
  rw [hs, printedPreparedFibreFactor_two] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- Both actual representatives of a first positive-shell mixed branch
give the same quadratic packet sum on unbalanced test labels. -/
theorem printedPreparedShellOne_mixedBranch_prepared_hasSum_quadratic_of_unbalanced
    (D : InfraredShellData) (a w z w' z' : ℝ)
    {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 2)
    (hq : ¬ InfraredBalancedLabels q.color) :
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
  intro R s g O τ
  simp only [quadratic_lowForm_eq_zero_of_unbalanced D _ q hq]
  exact hasSum_zero

end TiltedIsing.Impl.Reference.GMT17Printed
