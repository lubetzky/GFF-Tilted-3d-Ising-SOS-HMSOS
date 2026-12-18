-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchSamplingFubini
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChargeRow
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryEvenStarts
import Mathlib.Tactic

/-! # The joint chart sample sum at a fixed branching datum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem chartCellDisplacement_add_here (x y : Position) :
    chartCellDisplacement (x + y) = chartCellDisplacement x + chartCellDisplacement y := by
  unfold chartCellDisplacement
  apply Prod.ext <;> simp <;> ring

private theorem chartCellDisplacement_siteCell (x : Position) :
    chartSiteCell (chartCellDisplacement x) = x := by
  have h : chartCellSite (0 : Fin 4) x = chartCellDisplacement x := by
    change chartCellDisplacement x + (0 : Position) = _
    exact add_zero _
  rw [← h, chartSiteCell_cellSite]

private theorem chartSampledFast_eq_packet (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (α β : Fin 4) (ha : α.val % 2 = 0) (hb : β.val % 2 = 1) (x y : Position) :
    ((chartTwoStartUnitCandidate D).pair h).value ((α, JetMultiIndex.zero), x)
      ((β, JetMultiIndex.zero), y) =
    packetAt (mixedChargeFastPacket j hj (KernelChart.z h) hz α β)
      (chartCellSite α x - chartCellSite β y) := by
  rw [mixedChargeFastPacket_at j hj _ hz α β ha hb, chartChargeFourierLine_eq_plane_of_norm_lt_one j hz]
  let g := ((chartCellCandidate D).pair h).value
  have hr : g ((β, JetMultiIndex.zero), y) ((α, JetMultiIndex.zero), x) = 0 := by
    simp [g, KernelChart.pair, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, hb]
  have he := chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D h hz α β x y
  change g ((α, JetMultiIndex.zero), x) ((β, JetMultiIndex.zero), y) -
    g ((β, JetMultiIndex.zero), y) ((α, JetMultiIndex.zero), x) = _ at he
  rw [hr, sub_zero] at he
  exact he

private theorem chartSampledSlow_eq_packet_of_le (D : InfraredShellData) {j l n : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) (q : Probe l n) (i : Fin n) (α : Fin 4) (x : Position) :
    (preparedParentCellProbe D q).jetValue i (α, JetMultiIndex.zero) x =
      packetAt (mixedChargeSlowPacket_of_le hj hjl q i α) (chartCellDisplacement x) := by
  rw [mixedChargeSlowPacket_of_le, scaleMixedPacket_at]
  by_cases h : q.color i = α
  · rw [ite_eq_left h, one_mul]
    subst α
    have H := bareCellPacket_at_site D (hj.trans hjl) (q.packet i) (q.color i) x
    rw [show chartCellSite (q.color i) x - chartCellSite (q.color i) 0 =
        chartCellDisplacement x from by
      have H := chartCellSite_add (q.color i) 0 x
      rw [zero_add] at H
      rw [H]
      abel] at H
    simpa only [preparedParentCellProbe, JetLowFamily.jetValue, JetLowFunction.jet_zero,
      ite_true, mixedPacket_onEarlierShell, jetShellSite, packetAt] using H
  · rw [ite_eq_right h, zero_mul]
    simp only [preparedParentCellProbe, JetLowFamily.jetValue, ite_eq_right h]
    exact freshPacket_zero_value D l α JetMultiIndex.zero x

/-- At fixed valences and a fixed retained selection, the actual
sampled chart covariance and outgoing packets have a jointly
summable signed series over samples, original points and parent
anchors. Each inherited coset is still separate here. The bound
allows the exact Fermi characters produced by unpinning. -/
theorem printedPreparedSampledBranch_chart_summable_of_packet_le {r m d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (start : Fin r → Position) (α : ∀ i, Fin (n i + 1) → Fin 4)
    (black white : Fin m → Σ i, Fin (n i + 1))
    (retained : Fin (d + 1) → Σ i, Fin (n i + 1))
    (ha : ∀ i, (α (black i).1 (black i).2).val % 2 = 0)
    (hb : ∀ i, (α (white i).1 (white i).2).val % 2 = 1)
    (hjl : j + 1 ≤ l) (q : Probe l (d + 1)) :
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i) ×
      (Position × (Fin (n i) → Position))
    ∀ (phase : (∀ i, P i) → (Fin r → Position) → ℂ), (∀ p x, ‖phase p x‖ ≤ 1) →
      let f (p : ∀ i, P i) := ∏ i,
        printedPreparedChildCoefficientRow D a j s w z (children i) (n i) (start i) (α i) (p i)
      let loc (p : ∀ i, P i) (x : Fin r → Position) (b : Σ i, Fin (n i + 1)) :=
        ((α b.1 b.2, JetMultiIndex.zero),
          Fin.cons (α := fun _ => Position) 0 (p b.1).2.2 b.2 + x b.1)
      let row (p : ∀ i, P i) (x : Fin r → Position) :=
        (f p * phase p x) *
          gaussianReplicaConnectedMoment (fun i => (black i).1) (fun i => (white i).1)
            (Matrix.of fun i k => ((chartTwoStartUnitCandidate D).pair h).value
              (loc p x (black i)) (loc p x (white k))) *
          ∏ i, (preparedParentCellProbe D q).jetValue i (loc p x (retained i)).1 (loc p x (retained i)).2
      Summable (fun v : (∀ i, P i) × (Fin r → Position) => ‖row v.1 v.2‖) ∧
        (∑' p, ∑' x, row p x) = ∑' x, ∑' p, row p x := by
  intro P phase hphase f loc row
  let J := j + 1
  let hJ : 1 ≤ J := Nat.succ_pos j
  let color (b : Σ i, Fin (n i + 1)) := α b.1 b.2
  let offset (p : ∀ i, P i) (b : Σ i, Fin (n i + 1)) :=
    Fin.cons (α := fun _ => Position) 0 (p b.1).2.2 b.2
  let fast (i k : Fin m) := mixedChargeFastPacket J hJ (KernelChart.z h) hz (color (black i)) (color (white k))
  let slow (i : Fin (d + 1)) := mixedChargeSlowPacket_of_le hJ hjl q i (color (retained i))
  let fOff (p : ∀ i, P i) (i k : Fin m) :=
    chartCellSite (color (black i)) (offset p (black i)) - chartCellSite (color (white k)) (offset p (white k))
  let sOff (p : ∀ i, P i) (i : Fin (d + 1)) :=
    chartCellDisplacement (offset p (retained i))
  let phase' (p : ∀ i, P i) (x : Fin r → Position) := phase p (fun i => chartSiteCell (x i))
  let E (u : (∀ i, P i) × (Fin r → Position)) := (u.1, fun i => chartCellDisplacement (u.2 i))
  have hE : Function.Injective E := by
    intro u v hv
    have hfst := congrArg (fun U : (∀ i, P i) × (Fin r → Position) => U.1) hv
    change u.1 = v.1 at hfst
    apply Prod.ext hfst
    funext i
    have he := congrArg (fun U : (∀ i, P i) × (Fin r → Position) => chartSiteCell (U.2 i)) hv
    simpa only [E, chartCellDisplacement_siteCell] using he
  have H := (printedPreparedSampledBranch_replica_summable D a j s hZ hD w z
    children n start α (fun i => (black i).1) (fun i => (white i).1) (fun i => (retained i).1)
    fast slow fOff sOff phase' (fun p x => hphase p _)).1.comp_injective hE
  have hs : Summable (fun v : (∀ i, P i) × (Fin r → Position) => ‖row v.1 v.2‖) := by
    apply H.congr
    rintro ⟨p, x⟩
    have hf (i k : Fin m) :
        ((chartTwoStartUnitCandidate D).pair h).value (loc p x (black i)) (loc p x (white k)) =
          packetAt (fast i k) (fOff p i k + chartCellDisplacement (x (black i).1) -
            chartCellDisplacement (x (white k).1)) := by
      rw [chartSampledFast_eq_packet D hJ h hz _ _ (ha i) (hb k)]
      congr 1
      change chartCellSite (color (black i)) (offset p (black i) + x (black i).1) -
        chartCellSite (color (white k)) (offset p (white k) + x (white k).1) =
        fOff p i k + chartCellDisplacement (x (black i).1) - chartCellDisplacement (x (white k).1)
      simp only [chartCellSite_add, fOff]
      abel
    have ht (i : Fin (d + 1)) :
        (preparedParentCellProbe D q).jetValue i (loc p x (retained i)).1 (loc p x (retained i)).2 =
          packetAt (slow i) (sOff p i + chartCellDisplacement (x (retained i).1)) := by
      rw [chartSampledSlow_eq_packet_of_le D hJ hjl q]
      exact congrArg (packetAt (slow i)) (chartCellDisplacement_add_here _ _)
    have hm : (Matrix.of fun i k => ((chartTwoStartUnitCandidate D).pair h).value
        (loc p x (black i)) (loc p x (white k))) =
        Matrix.of fun i k => packetAt (fast i k)
          (fOff p i k + chartCellDisplacement (x (black i).1) - chartCellDisplacement (x (white k).1)) :=
      Matrix.ext hf
    simp only [E, Function.comp_apply, row, ht, hm, f, phase', chartCellDisplacement_siteCell]
  exact ⟨hs, (Summable.tsum_comm (f := row) hs.of_norm).symm⟩

/-- At fixed valences and a fixed retained selection, the actual
sampled chart covariance and outgoing packets have a jointly
summable signed series over samples, original points and parent
anchors. Each inherited coset is still separate here. The bound
allows the exact Fermi characters produced by unpinning. -/
theorem printedPreparedSampledBranch_chart_summable {r m d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (start : Fin r → Position) (α : ∀ i, Fin (n i + 1) → Fin 4)
    (black white : Fin m → Σ i, Fin (n i + 1))
    (retained : Fin (d + 1) → Σ i, Fin (n i + 1))
    (ha : ∀ i, (α (black i).1 (black i).2).val % 2 = 0)
    (hb : ∀ i, (α (white i).1 (white i).2).val % 2 = 1)
    (q : Probe (j + 2) (d + 1)) :
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i) ×
      (Position × (Fin (n i) → Position))
    ∀ (phase : (∀ i, P i) → (Fin r → Position) → ℂ), (∀ p x, ‖phase p x‖ ≤ 1) →
      let f (p : ∀ i, P i) := ∏ i,
        printedPreparedChildCoefficientRow D a j s w z (children i) (n i) (start i) (α i) (p i)
      let loc (p : ∀ i, P i) (x : Fin r → Position) (b : Σ i, Fin (n i + 1)) :=
        ((α b.1 b.2, JetMultiIndex.zero),
          Fin.cons (α := fun _ => Position) 0 (p b.1).2.2 b.2 + x b.1)
      let row (p : ∀ i, P i) (x : Fin r → Position) :=
        (f p * phase p x) *
          gaussianReplicaConnectedMoment (fun i => (black i).1) (fun i => (white i).1)
            (Matrix.of fun i k => ((chartTwoStartUnitCandidate D).pair h).value
              (loc p x (black i)) (loc p x (white k))) *
          ∏ i, (preparedParentCellProbe D q).jetValue i (loc p x (retained i)).1 (loc p x (retained i)).2
      Summable (fun v : (∀ i, P i) × (Fin r → Position) => ‖row v.1 v.2‖) ∧
        (∑' p, ∑' x, row p x) = ∑' x, ∑' p, row p x :=
  printedPreparedSampledBranch_chart_summable_of_packet_le D a s hZ hD w z h hz children n start α
    black white retained ha hb (Nat.le_succ _) q

end TiltedIsing.Impl.Reference.GMT17Printed
