-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketSupport
import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # The two physical starts at each fresh branching vertex -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

/-- Reflect a positive-shell packet about the origin. -/
@[expose] noncomputable def reflectedPacket {j : ℕ} (hj : 1 ≤ j) (p : Packet j) : Packet j :=
  ⟨p.density ∘ Neg.neg, p.smooth.comp contDiff_neg, fun q hq => by
    have h := p.supported (show -q ∈ Function.support p.density from hq)
    rcases j with _ | j
    · omega
    · change GMT17NativeShell.cutoff (j + 1) (-q) ≠ 0 at h
      change GMT17NativeShell.cutoff (j + 1) q ≠ 0
      simpa only [GMT17NativeShell.cutoff, momentumNorm, Prod.fst_neg, Prod.snd_neg,
        neg_sq] using h⟩

/-- Reflection reverses the displacement in the packet test. -/
theorem reflectedPacket_at {j : ℕ} (hj : 1 ≤ j) (p : Packet j) (x : Position) :
    packetAt (reflectedPacket hj p) x = packetAt p (-x) := by
  unfold packetAt
  congr 1
  let f (q : Momentum) := positionCharacter (-q) (-x) * p.density q
  have H := (Measure.measurePreserving_neg (volume : Measure Momentum)).integral_comp
    measurableEmbedding_neg f
  change (∫ q : Momentum, f (-q)) = ∫ q : Momentum, f q at H
  have h (q : Momentum) :
      positionCharacter (-q) x * (reflectedPacket hj p).density q = f (-q) := by
    dsimp only [f, reflectedPacket, Function.comp_apply]
    rw [neg_neg]
    congr 1
    unfold positionCharacter
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg, neg_mul]
  simp_rw [h]
  exact H

/-- A directed positive-shell Majorana line is a packet on the incoming
allowed modes, at the displacement between its two original sites. -/
@[expose] noncomputable def printedPreparedFastPacket (j : ℕ) (hj : 1 ≤ j)
    (z : ℂ) (hz : ‖z‖ < 1) (γ : Fin 4) : Packet j :=
  ⟨covarianceLift j z γ, covarianceLift_contDiff j hz γ, fun q hq => by
    intro hzero
    change cutoffLift j q = 0 at hzero
    have hnext : cutoffLift (j + 1) q = 0 := by
      rcases j with _ | j
      · omega
      · have h := cutoff_mul_next (j + 1) q
        change GMT17NativeShell.cutoff (j + 1) q = 0 at hzero
        change GMT17NativeShell.cutoff (j + 1 + 1) q = 0
        rw [hzero, zero_mul] at h
        exact h.symm
    exact hq (by simp [covarianceLift, shellLift, hzero, hnext])⟩

/-- The packet representation of a same-flavour directed entry uses
the producing shell and keeps its incoming scalar ratio. -/
theorem printedPreparedFastPacket_at (j : ℕ) (hj : 1 ≤ j)
    (z : ℂ) (hz : ‖z‖ < 1) (γ : Fin 4) (x y : Position) :
    packetAt (printedPreparedFastPacket j hj z hz γ) (x - y) =
      planeCovariance j z (x, γ) (y, γ) := by
  simp [packetAt, printedPreparedFastPacket, planeCovariance, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

private theorem crossedPacketBlock_summable {j : ℕ} (fwd bwd a₀ a₁ b₀ b₁ : Packet j)
    (u₀ u₁ v₀ v₁ : Position) :
    Summable (fun xy : Position × Position =>
      packetAt fwd (xy.1 - xy.2) * packetAt bwd (xy.2 - xy.1) *
      packetAt a₀ (u₀ + xy.1) * packetAt a₁ (u₁ + xy.1) *
      packetAt b₀ (v₀ + xy.2) * packetAt b₁ (v₁ + xy.2)) := by
  let M (p : Packet j) := ∑' t : Position, ‖packetAt p t‖
  have hM (p : Packet j) (x : Position) : ‖packetAt p x‖ ≤ M p :=
    (packetAt_summable_norm p).le_tsum x (fun _ _ => norm_nonneg _)
  let U (x : Position) := ‖packetAt a₀ (u₀ + x)‖
  let V (y : Position) := ‖packetAt b₀ (v₀ + y)‖
  have hU : Summable U := (packetAt_summable_norm a₀).comp_injective (Equiv.addLeft u₀).injective
  have hV : Summable V := (packetAt_summable_norm b₀).comp_injective (Equiv.addLeft v₀).injective
  let C := M fwd * M bwd * M a₁ * M b₁
  have hs := (hU.mul_of_nonneg hV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right C
  apply Summable.of_norm
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun xy => ?_
  simp only [norm_mul]
  calc
    _ = (U xy.1 * V xy.2) *
        (‖packetAt fwd (xy.1 - xy.2)‖ * ‖packetAt bwd (xy.2 - xy.1)‖ *
          ‖packetAt a₁ (u₁ + xy.1)‖ * ‖packetAt b₁ (v₁ + xy.2)‖) := by
      dsimp only [U, V]
      ring
    _ ≤ (U xy.1 * V xy.2) * C := by
      dsimp only [C, U, V]
      gcongr <;> exact hM _ _

private theorem twoAnchors_tsum_eq_four_of_rows {F : Position × Position → ℂ}
    (hF : Summable F) {c : Position → Position} (hc : Function.Injective c)
    (hleft : ∀ y, (∑' x, F (x, y)) = 2 * ∑' t, F (c t, y))
    (hright : ∀ x, (∑' y, F (x, y)) = 2 * ∑' t, F (x, c t)) :
    (∑' xy, F xy) = 4 * ∑' xy : Position × Position, F (c xy.1, c xy.2) := by
  have hSwap := hF.comp_injective (Equiv.prodComm Position Position).injective
  have hHalf : Summable (fun xy : Position × Position => F (c xy.2, xy.1)) :=
    hSwap.comp_injective ((Function.injective_id (α := Position)).prodMap hc)
  have hLeft : Summable (fun xy : Position × Position => F (c xy.1, xy.2)) :=
    hHalf.comp_injective (Equiv.prodComm Position Position).injective
  have hBoth : Summable (fun xy : Position × Position => F (c xy.1, c xy.2)) :=
    hLeft.comp_injective ((Function.injective_id (α := Position)).prodMap hc)
  calc
    (∑' xy, F xy) = (∑' y, ∑' x, F (x, y)) :=
      ((Equiv.prodComm Position Position).tsum_eq F).symm.trans
        (hSwap.tsum_prod' hSwap.prod_factor)
    _ = 2 * ∑' y, ∑' t, F (c t, y) := by simp only [hleft, tsum_mul_left]
    _ = 2 * ∑' t, ∑' y, F (c t, y) := by
      congr 1
      rw [← hHalf.tsum_prod' hHalf.prod_factor, ← hLeft.tsum_prod' hLeft.prod_factor]
      exact (Equiv.prodComm Position Position).tsum_eq (fun xy => F (c xy.1, xy.2))
    _ = 4 * ∑' xy : Position × Position, F (c xy.1, c xy.2) := by
      simp only [hright, tsum_mul_left, ← mul_assoc, show (2 : ℂ) * 2 = 4 by norm_num]
      rw [hBoth.tsum_prod' hBoth.prod_factor]

/-- Each cross line contributes one packet at each vertex, including
when its direction requires reflecting the packet. In every positive
output degree there is a retained packet at each vertex. The four
incidences at each vertex exclude the odd checkerboard character. -/
theorem printedPreparedFreshBinary_packetAnchors_tsum_eq_four_even
    {j m r : ℕ} (hj : 1 ≤ j) (hdegree : m + (r + 1) = 4)
    (line : Fin m → Packet j) (a b : Fin (r + 1) → Packet j)
    (u v : Fin (r + 1) → Position) :
    let F (xy : Position × Position) :=
      (∏ i, packetAt (line i) (xy.1 - xy.2)) *
        (∏ i, packetAt (a i) (u i + xy.1)) *
        (∏ i, packetAt (b i) (v i + xy.2))
    Summable (fun xy => ‖F xy‖) ∧
      (∑' xy, F xy) = 4 * ∑' xy : Position × Position,
        F (chartCellDisplacement xy.1, chartCellDisplacement xy.2) := by
  intro F
  let M (p : Packet j) := ∑' t : Position, ‖packetAt p t‖
  have hM (p : Packet j) (x : Position) : ‖packetAt p x‖ ≤ M p :=
    (packetAt_summable_norm p).le_tsum x (fun _ _ => norm_nonneg _)
  let U (x : Position) := ‖packetAt (a 0) (u 0 + x)‖
  let V (y : Position) := ‖packetAt (b 0) (v 0 + y)‖
  have hU : Summable U :=
    (packetAt_summable_norm (a 0)).comp_injective (Equiv.addLeft (u 0)).injective
  have hV : Summable V :=
    (packetAt_summable_norm (b 0)).comp_injective (Equiv.addLeft (v 0)).injective
  let C := (∏ i, M (line i)) * (∏ i : Fin r, M (a i.succ)) * (∏ i : Fin r, M (b i.succ))
  have hFV : Summable (fun xy => ‖F xy‖) := by
    have hs := (hU.mul_of_nonneg hV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right C
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun xy => ?_
    change ‖F xy‖ ≤ (U xy.1 * V xy.2) * C
    simp only [F, norm_mul, norm_prod, Fin.prod_univ_succ]
    calc
      _ = (U xy.1 * V xy.2) * ((∏ i, ‖packetAt (line i) (xy.1 - xy.2)‖) *
          (∏ i : Fin r, ‖packetAt (a i.succ) (u i.succ + xy.1)‖) *
          (∏ i : Fin r, ‖packetAt (b i.succ) (v i.succ + xy.2)‖)) := by
        dsimp only [U, V]
        ring
      _ ≤ _ := by
        dsimp only [C]
        gcongr <;> exact hM _ _
  refine ⟨hFV, twoAnchors_tsum_eq_four_of_rows hFV.of_norm ?_ ?_ ?_⟩
  · intro a b hab
    have hx := congrArg Prod.fst hab
    have hy := congrArg Prod.snd hab
    change a.1 + a.2 = b.1 + b.2 at hx
    change a.1 - a.2 = b.1 - b.2 at hy
    exact Prod.ext (by omega) (by omega)
  · intro y
    let Q : Probe j (m + (r + 1)) := ⟨fun _ => 0, Fin.append line a⟩
    let s : Fin (m + (r + 1)) → Position := Fin.append (fun _ => -y) u
    let B := ∏ i, packetAt (b i) (v i + y)
    have H := printedPrepared_packet_anchors_eq_two_even_of_le_four hj hdegree.le Q s
    have he (x : Position) : (∏ i, packetAt (Q.packet i) (s i + x)) * B = F (x, y) := by
      rw [Fin.prod_univ_add]
      simp only [Q, s, Fin.append_left, Fin.append_right, F, B]
      simp only [sub_eq_add_neg, add_comm]
    dsimp only at H
    simp_rw [← he]
    rw [tsum_mul_right, tsum_mul_right, ← mul_assoc]
    exact congrArg (· * B) H
  · intro x
    let Q : Probe j (m + (r + 1)) := ⟨fun _ => 0, Fin.append (fun i => reflectedPacket hj (line i)) b⟩
    let s : Fin (m + (r + 1)) → Position := Fin.append (fun _ => -x) v
    let A := ∏ i, packetAt (a i) (u i + x)
    have H := printedPrepared_packet_anchors_eq_two_even_of_le_four hj hdegree.le Q s
    have he (y : Position) : (∏ i, packetAt (Q.packet i) (s i + y)) * A = F (x, y) := by
      rw [Fin.prod_univ_add]
      have hxy : -(-x + y) = x - y := by abel
      simp only [Q, s, Fin.append_left, Fin.append_right, reflectedPacket_at, F, A, hxy]
      ring
    dsimp only at H
    simp_rw [← he]
    rw [tsum_mul_right, tsum_mul_right, ← mul_assoc]
    exact congrArg (· * A) H

/-- Two crossed fast lines and two retained slots at each vertex admit
the even-anchor reduction independently at the two vertices. Both
lines and all retained packets use the same incoming support bound. -/
theorem printedPreparedFreshBinary_crossedAnchors_tsum_eq_four_even
    {j : ℕ} (hj : 1 ≤ j) (fwd bwd a₀ a₁ b₀ b₁ : Packet j)
    (u₀ u₁ v₀ v₁ : Position) :
    let F (xy : Position × Position) :=
      packetAt fwd (xy.1 - xy.2) * packetAt bwd (xy.2 - xy.1) *
      packetAt a₀ (u₀ + xy.1) * packetAt a₁ (u₁ + xy.1) *
      packetAt b₀ (v₀ + xy.2) * packetAt b₁ (v₁ + xy.2)
    (∑' xy, F xy) = 4 * ∑' xy : Position × Position,
      F (chartCellDisplacement xy.1, chartCellDisplacement xy.2) := by
  intro F
  have hF : Summable F := crossedPacketBlock_summable fwd bwd a₀ a₁ b₀ b₁ u₀ u₁ v₀ v₁
  let c := chartCellDisplacement
  have hc : Function.Injective c := by
    intro a b h
    change chartCellDisplacement a = chartCellDisplacement b at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change a.1 + a.2 = b.1 + b.2 at hx
    change a.1 - a.2 = b.1 - b.2 at hy
    exact Prod.ext (by omega) (by omega)
  have hleft (y : Position) : (∑' x, F (x, y)) = 2 * ∑' t, F (c t, y) := by
    let Q : Probe j 4 := ⟨fun _ => 0, ![fwd, reflectedPacket hj bwd, a₀, a₁]⟩
    let a : Fin 4 → Position := ![-y, -y, u₀, u₁]
    have H := printedPrepared_packet_anchors_eq_two_even_of_le_four hj (by decide) Q a
    have he (x : Position) :
        (∏ i, packetAt (Q.packet i) (a i + x)) * (packetAt b₀ (v₀ + y) * packetAt b₁ (v₁ + y)) =
          F (x, y) := by
      simp [Q, a, F, Fin.prod_univ_four, reflectedPacket_at,
        neg_add_rev, sub_eq_add_neg, add_comm, mul_assoc]
    have h := congrArg (· * (packetAt b₀ (v₀ + y) * packetAt b₁ (v₁ + y))) H
    dsimp only at h
    rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_right] at h
    simpa only [he] using h
  have hright (x : Position) : (∑' y, F (x, y)) = 2 * ∑' t, F (x, c t) := by
    let Q : Probe j 4 := ⟨fun _ => 0, ![reflectedPacket hj fwd, bwd, b₀, b₁]⟩
    let b : Fin 4 → Position := ![-x, -x, v₀, v₁]
    have H := printedPrepared_packet_anchors_eq_two_even_of_le_four hj (by decide) Q b
    have he (y : Position) :
        (∏ i, packetAt (Q.packet i) (b i + y)) * (packetAt a₀ (u₀ + x) * packetAt a₁ (u₁ + x)) =
          F (x, y) := by
      simp [Q, b, F, Fin.prod_univ_four, reflectedPacket_at, neg_add_rev, sub_eq_add_neg,
        add_comm, mul_comm, mul_left_comm, mul_assoc]
    have h := congrArg (· * (packetAt a₀ (u₀ + x) * packetAt a₁ (u₁ + x))) H
    dsimp only at h
    rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_right] at h
    simpa only [he] using h
  exact twoAnchors_tsum_eq_four_of_rows hF hc hleft hright

end TiltedIsing.Impl.Reference.GMT17Printed
