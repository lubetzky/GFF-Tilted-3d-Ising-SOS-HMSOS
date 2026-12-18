-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledJoinBirth
public import TiltedIsing.Impl.RG.DensityWardSampledJointPrice
import TiltedIsing.Impl.RG.DensityWardSampledTerminalPrice
public import TiltedIsing.Impl.RG.DensityTransferAreaJoinRate
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset Metric
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow TwoRun PlaneContract
open scoped ENNReal Topology

set_option maxRecDepth 1024 in
/-- Each signed calibrated Ward column has the quarter-rate price at
all sufficiently large periods, with a constant uniform in the transfer
and local-birth depth. -/
theorem selectedWardSampledColumn_quarterRate
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d > 0, ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖rho i w g‖ ≤ 1 →
    let D := packet7C3SelectedChart P i
    ∃ C ≥ (0 : ℝ), ∀ (birth : Option ℕ) j, birth.getD 0 ≤ j →
      ∀ n : ℝ → ℤ × ℤ, ∀ᶠ L : ℝ in atTop,
      let E := Alg (irDim (packet7InitialRadius D) L)
      let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n))
      let Y (m : ℤ × ℤ) (t : ℕ) := (A m t).2.1
      let pair (t : ℕ) : ((ℤ × ℤ) → E × E) →ₗ[ℂ] ((ℤ × ℤ) → E × E) :=
        LinearMap.pi fun m => (nativeReceivingPairStep D g L t (Y m t)).comp (LinearMap.proj m)
      let probe (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
        (LinearMap.fst ℂ E E)).comp (LinearMap.proj (0 : ℤ × ℤ))
      let unit (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E))
      let R := trimSourceTransfer pair probe unit
      let start (m : ℤ × ℤ) : E × E := match birth with
        | none => ((A m 0).1, (A m 0).2.2) - nativeFiniteDensity D g w L 0 • unit 0 m
        | some t => unit t m
      ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (Y (n L) j)
        (sourceRemainderEvolution R (birth.getD 0) j start (n L)))‖ ≤
          C * decay (1/4)^(j-birth.getD 0) := by
  obtain ⟨dT, CT, hdT, hCT, hTerm⟩ := selectedWardSampledTerminal_quarterRate support hsupport hPrinted P hs hDisc
  obtain ⟨dJ, κ, ρ, CJ, hdJ, _, _, _, hJoin⟩ :=
    selectedWardSampledEarlierJoinBirth_and_trackPrice support hsupport hPrinted P hs hDisc
  obtain ⟨dU, hdU, hJoint⟩ := selectedWardSampledJointSeed_terminal_quarterRate support hsupport hPrinted P hs
  let q := decay (1/4)
  let α : ℝ := 9/16
  have hq : 0 < q := decay_pos _
  have hα : 0 ≤ α := by norm_num [α]
  have hαq : α < q := by
    have hq4 : q^4 = (1/2 : ℝ) := by
      rw [show q = decay (1/4) from rfl, decay_pow,
        show -(1/4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    by_contra! hh
    have hp := pow_le_pow_left₀ hq.le hh 4
    rw [hq4] at hp
    norm_num [α] at hp
  let Cj := CJ.toReal / 2
  have hCj : 0 ≤ Cj := by positivity
  have hDen : 0 < q * (1-α/q) := mul_pos hq (sub_pos.mpr ((div_lt_one hq).mpr hαq))
  refine ⟨min dT (min dJ dU), lt_min hdT (lt_min hdJ hdU), ?_⟩
  intro i w g hg hRho D
  obtain ⟨CU, hCU, hSeed⟩ := hJoint i w g (ball_subset_ball ((min_le_right ..).trans (min_le_right ..)) hg)
  refine ⟨CT + CU + Cj / (q * (1-α/q)),
    add_nonneg (add_nonneg hCT hCU) (div_nonneg hCj hDen.le), ?_⟩
  intro birth j hb n
  let k := birth.getD 0
  let E L := Alg (irDim (packet7InitialRadius D) L)
  let a (m u : ℤ × ℤ) := if u = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
  let A (L : ℝ) (m : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a m) (a (-m))
  let Y (L : ℝ) (m : ℤ × ℤ) (t : ℕ) := (A L m t).2.1
  let X L : (ℤ × ℤ) → E L := match birth with
    | none => (fun m => (A L m 0).1) - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0
    | some t => nativeSourceUnitAtTransfer D g w L t
  let H L (m : ℤ × ℤ) : E L := match birth with
    | none => (A L m 0).2.2
    | some _ => 0
  let first L t := sourceRemainderEvolution (nativeReceivingRemainderByTransfer D g w L) k t (X L) (n L)
  let firstAt L t : (ℤ × ℤ) → E L := match birth with
    | none => sourceRemainderEvolution (nativeReceivingRemainderByTransfer D g w L) 0 t
        ((fun m => (A L m 0).1) - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0)
    | some u => sourceRemainderEvolution (nativeReceivingRemainderByTransfer D g w L) u t
        (nativeSourceUnitAtTransfer D g w L u)
  have hFirst L t : first L t = firstAt L t (n L) := by cases birth <;> rfl
  have hTj := hTerm i w g (ball_subset_ball (min_le_left ..) hg) hRho j
  have hJg := hJoin i w g (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg) hRho
  have hPrice := nativeReceivingMixed_areaTransferEvolution_eventually_le_of_join_bounds
    D g w hb n Y X H (s := α) (A := CT) (B := CU) (C := Cj) hα hαq hCj
  have hPrice' := hPrice
    (hTj.mono fun L hL => by
      change ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (Y L (n L) j)
        (first L j, 0))‖ ≤ _
      rw [hFirst]
      exact hL birth hb (n L))
    ((hSeed j).mono fun L hL => by
      cases birth with
      | none => exact hL (n L)
      | some t =>
        simpa only [H, map_zero, Prod.mk_zero_zero, norm_zero] using mul_nonneg hCU (pow_nonneg hq.le (j-k)))
    (fun t ht => by
      obtain ⟨htk, htj⟩ := mem_Ico.mp ht
      let lag := j-(t+1)
      have hStop : t+1+lag = j := Nat.add_sub_of_le (Nat.succ_le_of_lt htj)
      filter_upwards [hJg t lag, eventually_gt_atTop (0 : ℝ)] with L hJL hL
      let T := nativeReceivingTransfer D g L
      let joinAt := (nativeReceivingPairStep D g L t (Y L (n L) t) (firstAt L t (n L), 0)).2
      have hAt := (hJL hL birth htk (n L)).2
      change ‖earlierJoinTerminalRead D g L (t+1+lag) (Y L (n L) (t+1+lag))
        (sourceRemainderEvolution T (t+1) (t+1+lag) joinAt)‖ ≤ Cj * (α^lag * q^(t-k)) at hAt
      rw [hStop, earlierJoinTerminalRead_apply] at hAt
      let pair (u : ℕ) : ((ℤ × ℤ) → E L × E L) →ₗ[ℂ] ((ℤ × ℤ) → E L × E L) :=
        LinearMap.pi fun m => (nativeReceivingPairStep D g L u (Y L m u)).comp (LinearMap.proj m)
      let probe (u : ℕ) : ((ℤ × ℤ) → E L × E L) →ₗ[ℂ] ℂ := ((nativeOutgoingProbe D g w L u).comp
        (LinearMap.fst ℂ (E L) (E L))).comp (LinearMap.proj (0 : ℤ × ℤ))
      let unit (u : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L u m, (0 : E L))
      let R := trimSourceTransfer pair probe unit
      let F := (sourceRemainderEvolution R k t (fun m => (X L m, 0)) (n L)).1
      have hF : F = first L t :=
        congrFun (nativeReceivingMixed_first_eq_remainderByTransfer D g w L (Y L) (X L) k t) (n L)
      change ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (Y L (n L) j)
        (0, sourceRemainderEvolution T (t+1) j
          (nativeReceivingPairStep D g L t (Y L (n L) t) (F, 0)).2))‖ ≤ _
      rw [hF, hFirst]
      exact hAt)
  refine hPrice'.mono fun L hL => ?_
  intro EL aL AL YL pair probe unit R start
  have hStart : start = fun m => (X L m, H L m) := by
    funext m
    cases birth <;> simp [start, X, H, unit, AL, A, aL, a]
  rw [hStart]
  exact hL

end TiltedIsing.Impl.Reference.Packet7R1
