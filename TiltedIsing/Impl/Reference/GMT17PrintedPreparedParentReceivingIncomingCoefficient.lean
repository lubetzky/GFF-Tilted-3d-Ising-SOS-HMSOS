-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingIncomingCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchClasses
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchPreparation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSecondBranchPrepared
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedQuadraticCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadratic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import Mathlib.Tactic

/-! # Full signed coefficients of a prepared branching child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- A raw mixed branch with matched incoming child coefficients is
charge balanced on every positive packet in its incoming plateau.
The signed sum uses the actual placement addresses, with all fresh
physical starts restored. -/
theorem printedPreparedBranch_rawFibre_eq_zero_of_coefficients {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (trees i))
    (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) (hq : ¬ InfraredBalancedLabels q.color) :
    let τ : ShellTree (j + 1) := .inr ⟨r, trees⟩
    (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions (j + 1),
      torusPairing (preparedParentChargeProbe q γ) ((τ.words a (j + 1) s 0 p).symbol d γ)) = 0 := by
  intro τ
  let past := s ∘ Fin.castSucc
  let here := s (Fin.last (j + 1))
  have hZ' (i : Fin (j + 1)) : 1 + (past i).2 ≠ 0 := hZ i.castSucc
  have hD' (i : Fin (j + 1)) : dressingDefined i.val (past i).2 := hD i.castSucc
  rw [printedPreparedBranch_rawFibre_eq_evenStarts_of_packet_le D a s hZ hD hz trees hjl q,
    printedPrepared_evenBranchSum_eq_degreeSums_of_packet_le D a past hZ' hD'
      here.1 here.2 hz trees hjl q]
  apply Finset.sum_eq_zero
  intro degree _
  exact printedPreparedDegreePointSumOn_eq_zero_of_coefficients D a past hZ' hD'
    here.1 here.2 (preparedParentCellFiniteHistory s) hz rfl Q S hκ trees hFull
    (fun i => (degree i).val) hjl q hq

private theorem printedLocalQuartic_chargePairing_eq_zero {l : ℕ} (q : Probe l 4)
    (hq : ¬ InfraredBalancedLabels q.color) :
    (∑ γ : Fin 4 → Fin 4, localQuartic l 1 1 (preparedParentChargeProbe q γ)) = 0 := by
  classical
  have hn : ¬ Function.Injective q.color := by
    intro hi
    let π := Equiv.ofBijective q.color
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, rfl⟩)
    exact hq ((jetBalanced_comp jetQuarticWord π).mpr jetQuarticWord_balanced)
  obtain ⟨i, k, he, hne⟩ := Function.not_injective_iff.mp hn
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun γ i => chartMajoranaInverseEntry γ (q.color i)
  have hz : A.det = 0 := Matrix.det_zero_of_column_eq hne
    (fun γ => congrArg (chartMajoranaInverseEntry γ) he)
  have h := localQuartic_charge_hasSum 1 q
  change HasSum (fun t : Position => (↑(1 : ℝ) : ℂ) * A.det *
    ∏ i, packetAt (q.packet i) (t - chartCellSite (q.color i) 0)) _ at h
  simpa only [hz, mul_zero, zero_mul, tsum_zero] using h.tsum_eq.symm

/-- Preparation preserves the charge cancellation of the raw printed
tree on the coefficient packets. This tests both local subtractions
before constructing the balanced exterior coefficient. -/
theorem printedPreparedSampledInherited_fullCoefficient_of_rawBalance {j : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (τ : ShellTree (j + 1))
    (hRaw : ∀ (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))),
      ¬ InfraredBalancedLabels q.color →
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions (j + 1),
        torusPairing (preparedParentChargeProbe q γ) ((τ.words a (j + 1) s 0 p).symbol d γ)) = 0) :
    PrintedPreparedSampledChildFullCoefficient D a (j + 1) s w z (.inr τ) := by
  intro d α x P
  simp only [P, Sum.isLeft, Bool.false_eq_true, ite_false, one_mul]
  by_cases hα : InfraredBalancedLabels α
  · exact printedPreparedSampledChildKernel_value_inherited D a (j + 1) s hZ hD
      w z τ (2 * d + 1) α hα (by omega) x
  have hZero := (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).support
      (2 * (d + 1)) (fun i => (α i, JetMultiIndex.zero)) (fun h => hα h.2.2) x
  rw [hZero]
  symm
  rw [printedPreparedInheritedChild_pointSeries_eq_coefficientPacket D a w z
    (d := d) (Nat.succ_pos j) s τ hZ hD α x]
  let q : Probe (j + 1) (2 * (d + 1)) := ⟨α, fun i => printedPreparedCoefficientPacket D (Nat.succ_pos j) (x i)⟩
  have hq : ¬ InfraredBalancedLabels q.color := hα
  have hRawTest := hRaw d q hq
  change (∑ γ, ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
    (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) d γ)) = 0
  rcases d with _ | _ | d
  · apply printedPreparedTree_preparedQuadratic_eq_zero_on_positiveProbe_of_raw a z
      (j + 1) s τ hZ hD q
    intro q' hq'
    have hq'' : ¬ InfraredBalancedLabels q'.color := hq'.symm ▸ hq
    have h' := hRaw 0 q' hq''
    let countPositions : Countable (τ.Positions (j + 1)) := τ.countable_positions (j + 1)
    have htest (γ : Fin 2 → Fin 4) :
        torusPairing (preparedParentChargeProbe q' γ)
          (printedPreparedTreeQuadraticSymbol a (j + 1) s τ γ) =
        ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q' γ)
          ((τ.words a (j + 1) s 0 p).symbol 0 γ) :=
      (treeWords_hasSum_torusPairing_of_symbolMass (d := 0) (τ.words a (j + 1) s 0)
        (preparedParentChargeProbe q' γ) (treePlacement_quadratic_symbolMass a (j + 1) s τ hZ hD)).tsum_eq.symm
    simp_rw [htest]
    exact h'
  · let countPositions : Countable (τ.Positions (j + 1)) := τ.countable_positions (j + 1)
    have hlocal := printedLocalQuartic_chargePairing_eq_zero q hq
    have htest (γ : Fin 4 → Fin 4) :=
      treeWords_hasSum_torusPairing_of_symbolMass (d := 1) (τ.words a (j + 1) s 0)
        (preparedParentChargeProbe q γ) (treeQuarticPlacement_symbolMass a (j + 1) s τ hZ hD)
    let F := printedPreparedTreeQuarticSymbol a (j + 1) s τ
    have hP (γ : Fin 4 → Fin 4) :
        (∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) 1 γ)) =
        rescaleEven z 1 * (torusPairing (preparedParentChargeProbe q γ) (F γ) -
          F id 0 * localQuartic (j + 1) 1 1 (preparedParentChargeProbe q γ)) :=
      (printedPreparedTree_quarticPlacement_hasSum_onProbe D a z (j + 1) s τ hZ hD
        (preparedParentChargeProbe q γ)).tsum_eq
    simp_rw [hP]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hlocal, mul_zero, sub_zero]
    have hr (γ : Fin 4 → Fin 4) :
        torusPairing (preparedParentChargeProbe q γ) (F γ) =
          ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
            ((τ.words a (j + 1) s 0 p).symbol 1 γ) := (htest γ).tsum_eq.symm
    simp_rw [hr]
    rw [hRawTest, mul_zero]
  · have hp (γ : Fin (2 * (d + 2 + 1)) → Fin 4) (p : τ.Positions (j + 1)) :
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) (d + 2) γ) =
        rescaleEven z (d + 2) * torusPairing (preparedParentChargeProbe q γ)
          ((τ.words a (j + 1) s 0 p).symbol (d + 2) γ) := by
      rw [show TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) (d + 2) γ =
          (fun k => rescaleEven z (d + 2) * (τ.words a (j + 1) s 0 p).symbol (d + 2) γ k) from
        funext (barePrepared_highSymbol z _ (by omega : 2 ≤ d + 2) γ)]
      simp only [torusPairing, mul_assoc, MeasureTheory.integral_const_mul]
      ring
    have hRaw' : (∑ γ, ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
        ((τ.words a (j + 1) s 0 p).symbol (d + 2) γ)) = 0 := hRawTest
    simp_rw [hp, tsum_mul_left, ← Finset.mul_sum]
    rw [hRaw', mul_zero]

/-- A prepared branching child has its complete signed sampled
coefficient provided the one-shell predecessor coefficients have
already been identified. Both subtractions preserve charge support
on the broader coefficient packets from the input sampler. -/
theorem printedPreparedSampledBranch_fullCoefficient_of_coefficients {r j : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (trees i)) :
    PrintedPreparedSampledChildFullCoefficient D a (j + 1) s w z (.inr (.inr ⟨r, trees⟩)) := by
  apply printedPreparedSampledInherited_fullCoefficient_of_rawBalance D a w z s hZ hD
  intro d q hq
  exact printedPreparedBranch_rawFibre_eq_zero_of_coefficients D a s hZ hD hz Q S hκ
    trees hFull le_rfl q hq

/-- Discharge the shell control on the positive native chart before
using the signed coefficient transport. -/
theorem printedPreparedSampledBranch_fullCoefficient_of_guardedCoefficients {r j : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory (j + 1))
    (hguard : ∀ i, |(s i).2| ≤ 1 / 96)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (trees i)) :
    PrintedPreparedSampledChildFullCoefficient D a (j + 1) s w z (.inr (.inr ⟨r, trees⟩)) := by
  obtain ⟨c₁, cΓ, cap, _, _, hcap, H⟩ := printedPreparedPositiveShellControl D
  let W (i : ℕ) := if hi : i < j + 2 then (s ⟨i, hi⟩).1 else 0
  let Z (i : ℕ) := if hi : i < j + 2 then (s ⟨i, hi⟩).2 else 0
  have hZB (i : ℕ) : |Z i| ≤ 1 / 96 := by
    by_cases hi : i < j + 2
    · simpa only [Z, dite_eq_left hi] using hguard ⟨i, hi⟩
    · norm_num [Z, hi]
  have hHist : (fun i : Fin (j + 2) => (W i, Z i)) = s := by
    funext i
    simp only [W, Z, dite_eq_left i.isLt, Fin.eta, Prod.eta]
  obtain ⟨S⟩ := H 0 le_rfl hcap.le W Z hZB j
  rw [hHist, zero_mul] at S
  let Q : JetKernelTreeNormParameters :=
    ⟨0, 1, infraredScale D (j + 1), zero_lt_one, div_pos D.dStar.property (by positivity)⟩
  have hS : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ := S
  have hnorm (i : Fin (j + 2)) : ‖((s i).2 : ℂ)‖ ≤ 1 / 96 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hguard i
  have hZ (i : Fin (j + 2)) : 1 + (s i).2 ≠ 0 := by
    apply ne_of_gt
    linarith only [(abs_le.mp (hguard i)).1]
  have hD (i : Fin (j + 2)) : dressingDefined i.val (s i).2 := by
    intro p _ he
    have hb := chartDressing_norm_lower ((hnorm i).trans (by norm_num)) i.val p
    have hc : 1 + ((s i).2 : ℂ) * (cutoffLift i.val p : ℂ) = 0 := by exact_mod_cast he
    rw [hc, norm_zero] at hb
    norm_num at hb
  exact printedPreparedSampledBranch_fullCoefficient_of_coefficients D a w z s hZ hD
    ((hnorm _).trans_lt (by norm_num)) Q hS rfl trees hFull

/-- The actual second positive-shell branch has every signed sampled
coefficient, including two-leg coefficients on the broader sampler
packets. The branch permits both unary and branching inherited
predecessors at the first positive shell. -/
theorem printedPreparedSampledShellTwoBranch_fullCoefficient (D : InfraredShellData)
    (a w₁ z₁ w₂ z₂ w₃ z₃ : ℝ) (hz₁ : |z₁| ≤ 1 / 96) (hz₂ : |z₂| ≤ 1 / 96)
    {r : ℕ} (trees : Fin (r + 2) → Unit ⊕ ShellTree 1) :
    PrintedPreparedSampledChildFullCoefficient D a 2
      ![(bareCoordinate a, 0), (w₁, z₁), (w₂, z₂)] w₃ z₃ (.inr (.inr ⟨r, trees⟩)) := by
  let s : ShellHistory 2 := ![(bareCoordinate a, 0), (w₁, z₁), (w₂, z₂)]
  let p : ShellHistory 1 := ![(bareCoordinate a, 0), (w₁, z₁)]
  have hguard (i : Fin 3) : |(s i).2| ≤ 1 / 96 := by
    fin_cases i
    · norm_num [s]
    · exact hz₁
    · exact hz₂
  have hZ (i : Fin 2) : 1 + (p i).2 ≠ 0 := by
    fin_cases i
    · norm_num [p]
    · change 1 + z₁ ≠ 0
      linarith only [(abs_le.mp hz₁).1]
  have hnorm : ‖(z₁ : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz₁.trans (by norm_num)
  have hD (i : Fin 2) : dressingDefined i.val (p i).2 := by
    fin_cases i
    · simp [p, dressingDefined]
    · intro k _ hk
      change 1 + z₁ * cutoffLift 1 k = 0 at hk
      have hc : 1 + (z₁ : ℂ) * (cutoffLift 1 k : ℂ) = 0 := by exact_mod_cast hk
      have hb := chartDressing_norm_lower hnorm 1 k
      rw [hc, norm_zero] at hb
      norm_num at hb
  have hp : s ∘ Fin.castSucc = p := by
    funext i
    fin_cases i <;> rfl
  apply printedPreparedSampledBranch_fullCoefficient_of_guardedCoefficients D a w₃ z₃ s hguard trees
  intro i
  rw [hp]
  exact printedPreparedSampledShellOneChild_fullCoefficient D a w₁ z₁ w₂ z₂
    (hnorm.trans_lt (by norm_num)) hZ hD (trees i)

/-- The contracted branching tag on the original chart-root addresses
has its printed signed value whenever the actual prepared roots agree
with the incoming sampled classes. The coefficient transport uses the
same classes and the outgoing factor is the external factorial. -/
theorem printedPreparedOutputBranch_hasSum_printed_of_preparedClasses {j k : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (R : KernelRoots chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (child : R.Ix → ShellTree j) (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (trees i))
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let fresh := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let U := R.insert fresh
    let O := U.contract g
    let C (i : Fin (k + 2)) := JetKernel.tsum (fun v : {v : U.Ix // v.map id child = trees i} =>
      U.term v.val)
    let L (i : Fin (k + 2)) := printedPreparedSampledChildKernel D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (trees i)
    (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
    (∀ i, (C i).LowEquivalent (chartCellSamplingRadius D (j + 1)) (L i)) →
    HasSum (fun v : {v : O.Ix // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)} =>
      (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) *
        preparedParentSampledForestFibre D a j s d q (.inr (.inr ⟨k, trees⟩))) := by
  intro fresh g U O C L hMass hClass
  have hL (i : Fin (k + 2)) : (L i).FiniteAt Q.κ Q.ρ Q.s := by
    rw [hκ]
    exact printedPreparedSampledChildKernel_finiteAt_zero D a j (s ∘ Fin.castSucc)
      (fun u => hZ u.castSucc) (fun u => hD u.castSucc) _ _ (trees i) Q.ρ Q.s
  have hh := printedPreparedOutputBranch_hasSum_of_preparedClasses D s hz R Q S
    (by rw [hκ]) hreserve x hx hsmall child trees L hL d q hMass hClass
  have he := printedPrepared_branchColorSum_eq_printed_of_coefficients D a s hZ hD hz trees q
    Q S hκ hFull
  exact he ▸ hh

/-- The signed raw fibre and its receiving bounds give both the prepared
fibre on the original addresses and the incoming child equality on the
entire closed receiving plateau, for every positive shell. -/
theorem printedPreparedReceiving_hasSum_and_lowEquivalent_of_rawFibre
    {I : Type} {j : ℕ} (D : InfraredShellData) (a w z : ℝ)
    (s : ShellHistory (j + 1)) (τ : ShellTree (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hpre : (∑' i, (wickJoinedReweight ((K i).normalize (1 + (z : ℂ))) κ
      (infraredScale D (j + 1))).pretrimNorm κ b (infraredScale D (j + 1))) < ⊤)
    (hK : (∑' i, ((K i).normalize (1 + (z : ℂ))).normAt κ b (infraredScale D (j + 2))) < ⊤)
    (hraw : ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
      HasSum (fun i => (K i).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) *
          preparedParentSampledForestFibre D a j s d q (.inr τ))) :
    let A (i : I) := printedPreparedReceivingRepresentative D (j + 2)
      ((K i).normalize (1 + (z : ℂ)))
    (∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
      HasSum (fun i => (A i).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
          ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) d γ))) ∧
    (JetKernel.tsum A).LowEquivalent (chartCellSamplingRadius D (j + 2))
      (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)) := by
  intro A
  have hprepared := printedPreparedReceiving_hasSum_of_rawFibre D a z s τ hZ hD hz
    K hκ hb hpre hK hraw
  refine ⟨hprepared, ?_⟩
  let N (i : I) := (K i).normalize (1 + (z : ℂ))
  obtain ⟨κ', hκ', hmass⟩ := prepared_fibre_mass_of_pretrim D (j + 1) N hκ hb hpre
  let t := infraredScale D (j + 2)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let L := printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)
  have hL : L.FiniteAt 0 b t := printedPreparedSampledChildKernel_finiteAt_zero D a (j + 1) s hZ hD
    w z (.inr τ) b t
  apply printedPrepared_chartFibre_lowEquivalent_of_probeHasSum D (by omega) A L
    hκ'.le (zero_lt_one.trans_le hb) ht hmass hL
  intro d q
  by_cases hq : InfraredBalancedLabels q.color
  · rw [printedPreparedSampledInherited_lowForm_eq_printedFibre_of_balanced D a s hZ hD τ w z d q hq]
    exact hprepared d q
  · simp only [receiving_lowForm_eq_zero_of_unbalanced D _ d q hq]
    exact hasSum_zero

end TiltedIsing.Impl.Reference.GMT17Printed
