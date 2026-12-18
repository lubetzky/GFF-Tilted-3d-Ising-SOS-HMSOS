-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryPrintedAnchors
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import Mathlib.Tactic

/-! # Reassemble the external charge test on the printed fresh binary fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The ordered printed row evaluated with the common cell packets at
their real inverse coordinates at each physical anchor. -/
@[expose] noncomputable def printedPreparedFreshBinaryCellAnchor
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (w : Fin 2 → ℝ) (x : Fin 2 → Position)
    {l d : ℕ} (q : Probe l (2 * (d + 1))) (t : Position) : ℂ :=
  let F (b : PlaneSlot (fun _ : Fin 2 => 1)) := preparedParentPhysicalCharge b.2 (x b.1)
  ((w 0 : ℂ) / 4 * ((w 1 : ℂ) / 4)) / 2 *
    ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 2 => 1),
      let A : PlaneWickDatum 2 d := ⟨fun _ => 1, e, fun _ => (0, 0)⟩
      let fast := planeInternalSlots A
      if fast.isEmpty then 0 else
        (planeExternalSign A *
          planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst fast F) *
          ∏ i, preparedParentRestoredCellFieldTest D q t i (F (e i))

/-- Sum the printed external Majorana choices before evaluating the
product of the common cell packets. The ordered fast complement and
both normalized onsite weights stay on the original row. -/
theorem printedPreparedFreshBinaryAnchor_chargeSum_eq
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (w : Fin 2 → ℝ) (x : Fin 2 → Position)
    {l d : ℕ} (hl : 1 ≤ l) (q : Probe l (2 * (d + 1))) (t : Position) :
    (∑ γ : Fin (2 * (d + 1)) → Fin 4,
      printedPreparedFreshBinaryAnchor j z w x (preparedParentChargeProbe q γ) t) =
      printedPreparedFreshBinaryCellAnchor D j z w x q t := by
  unfold printedPreparedFreshBinaryAnchor printedPreparedFreshBinaryCellAnchor
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with he
  · simp
  · rw [← Finset.mul_sum]
    exact congrArg (_ * ·) (preparedParent_orderedAnchor_chargeSum D hl q _ t)

/-- At the two-fresh-child tag the complete printed fibre uses a single
common cell probe. The colour sum may be moved inside the relative
placements and their restored physical anchors by D4 and the ordered
anchor majorant, respectively. -/
theorem printedPreparedFreshBinaryFibre_eq_cellAnchors
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let τ : ShellTree (j + 1) := .inr ⟨0, fun _ => .inl ()⟩
    let here := s (Fin.last (j + 1))
    preparedParentSampledForestFibre D a j s d q (.inr τ) =
      ∑' p : τ.Positions (j + 1), ∑' t : Position,
        printedPreparedFreshBinaryCellAnchor D (j + 1) here.2 (fun _ => here.1)
          (Fin.cases 0 (fun i => (p.2 i).1)) q t := by
  intro τ here
  let x (p : τ.Positions (j + 1)) : Fin 2 → Position := Fin.cases 0 (fun i => (p.2 i).1)
  let h := preparedParentCellFiniteHistory s
  let row (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions (j + 1)) (t : Position) :=
    printedPreparedFreshBinaryAnchor (j + 1) here.2 (fun _ => here.1)
      (x p) (preparedParentChargeProbe q γ) t
  have hp (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions (j + 1)) :
      HasSum (row γ p) (torusPairing (preparedParentChargeProbe q γ)
        (τ.sampledForestSymbol D a j s p d γ)) := by
    change HasSum (row γ p) (torusPairing (preparedParentChargeProbe q γ)
      (preparedParentSampledForestSymbol D h
        (Fin.cases (localWord here.1 0) (fun i => localWord here.1 (0 + (p.2 i).1))) γ))
    have hword : Fin.cases (localWord here.1 0)
        (fun i => localWord here.1 (0 + (p.2 i).1)) = fun i => localWord here.1 (x p i) := by
      funext i
      exact Fin.cases rfl (fun i => by simp [x]) i
    rw [hword]
    exact printedPreparedFreshBinaryAnchor_hasSum D (j + 1) (by omega)
      h here.2 hz rfl (fun _ => here.1) (x p) (preparedParentChargeProbe q γ)
  have hs (γ : Fin (2 * (d + 1)) → Fin 4) : Summable (fun p => ∑' t, row γ p t) :=
    (τ.hasSum_sampledForestSymbol D a j d s hZ hD hz
      (preparedParentChargeProbe q γ)).summable.congr (fun p => (hp γ p).tsum_eq.symm)
  calc
    _ = ∑ γ, ∑' p, ∑' t, row γ p t :=
      printedPreparedFreshBinaryFibre_eq_anchorSums D a j s hz d q
    _ = ∑' p, ∑ γ, ∑' t, row γ p t :=
      (Summable.tsum_finsetSum (s := Finset.univ) fun γ _ => hs γ).symm
    _ = ∑' p, ∑' t, ∑ γ, row γ p t := by
      apply tsum_congr
      intro p
      exact (Summable.tsum_finsetSum (s := Finset.univ) fun γ _ => (hp γ p).summable).symm
    _ = _ := by
      refine tsum_congr fun p => tsum_congr fun t => ?_
      exact printedPreparedFreshBinaryAnchor_chargeSum_eq D (j + 1) here.2
        (fun _ => here.1) (x p) (by omega) q t

end TiltedIsing.Impl.Reference.GMT17Printed
