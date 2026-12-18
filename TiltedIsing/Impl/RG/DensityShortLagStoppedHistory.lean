-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPhysicalShortLagHistory
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import all TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open scoped Topology

private theorem shortLag_referenceQuarticReal
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hCap : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose) :
    Packet8AtomicEventuallyOn P fun A J =>
      ∀ j, (packet7C3Quartic A.trajectory.native (J.inverse A.trajectory.quarticLimit) j).im = 0 := by
  let S := P.hRun.selection
  let hR0 := (packet7C3SelectedR0WithIncrementRate_of_proposition10
    P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2
  obtain ⟨_, _, _, hSelect, _⟩ := hR0.choose_spec.2.2 P.weights S.s S.b S.P hCap
  obtain ⟨r, _, _, hr, _, _, hReal⟩ := hSelect
  filter_upwards [stoppedDensityChartAndCoupling P hQuartic hr] with β₀ hChart
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi, hg⟩ := hChart hbase β hβ hb x y hx
  obtain ⟨_, _, _, _, _, hRealAt, _⟩ := hReal i
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse T.quarticLimit
  intro j
  change (packet7C3Quartic T.native g j).im = 0
  rw [hi]
  exact (hRealAt g hg).2.1 j

private theorem shortLag_complexMark_of_real
    (D : AdaptedInfraredCutoffData) {ρ σ : ℝ} (J : Packet8StoppedReferenceAt D ρ σ)
    (hρ : 0 < ρ) (g : ℝ) (hg : |g| < ρ) (q z : ℕ → ℝ)
    (hQ : ∀ n, (packet7C3Quartic D g n).im = 0) (n : ℕ) (price : ℝ) :
    let R := packet7C3ReferenceDensityHistory D J.inverse ρ hρ J.field_pos
    |q n - R.quartic g n| +
      |z (n + 1) - ((R.field g (n + 2)).val / (R.field g (n + 1)).val - 1)| ≤ price →
    ‖packet7C3Quartic D g n - (q n : ℂ)‖ +
      ‖nativeStepRatio D g (n + 1) - (z (n + 1) : ℂ)‖ ≤ price := by
  intro R hMark
  rw [packet8_nativeOrdinaryMark_complex_of_real D g q z hQ
    (fun t => ⟨J.field_pos g hg t, J.field_real g hg t⟩)]
  have hQuot := packet7C3ReferenceDensityHistory_field_succ_div_sub_one D J.inverse hρ
    J.field_pos hg (J.field_real g hg) (n + 1)
  change (R.field g (n + 2)).val / (R.field g (n + 1)).val - 1 = _ at hQuot
  have hQuartic : R.quartic g n = (packet7C3Quartic D g n).re := by
    simp only [R, packet7C3ReferenceDensityHistory, ite_eq_left hg]
  rwa [hQuot, hQuartic] at hMark

/-- The retained real history mark prices the complex Item 5 histories
on the same stopped trajectory, with its original one-eighth decay rate. -/
theorem packet8_shortLagHistoryDifference_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hCap : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose) :
    ∃ H > (0 : ℝ), Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      (∀ j, 0 < j → ‖nativeStepRatio T.native g j - (T.normalization.z j : ℂ)‖ ≤
        H * P.nativeScale β ⟨(x, y), hx⟩ * decay (1/8)^j) ∧
      ∀ (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) hfin,
        let X := routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
          (routeBOrientedTaylorRun (movingNativeChart T.outer) b g c V hfin)
        let Y := packet8NativeRunYPhysical T
        ∀ j, ‖(X.history j).1 - (Y.history j).1‖ +
          ‖(X.history j).2 - (Y.history j).2‖ + ‖X.outgoing j - Y.outgoing j‖ ≤
          H * P.nativeScale β ⟨(x, y), hx⟩ * decay (1/8)^j := by
  obtain ⟨L, hL, hMarkAt⟩ := hMark
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βflow, hFlowAt⟩ := along_stopped P.hRun hAlong
  let H := 3 * B + L + L / decay (1/8)
  have hH : 0 < H := by dsimp [H]; positivity [decay_pos (1/8 : ℝ)]
  refine ⟨H, hH, ?_⟩
  filter_upwards [eventually_ge_atTop βflow, hMarkAt,
    shortLag_referenceQuarticReal P hPrinted hQuartic hCap,
    stoppedDensityChartAndCoupling P hQuartic (packet8_stoppedReference_of_packet5On P).radius_pos]
      with β₀ hβf hMark hReal hSmall
  intro hbase β hβ hb x y hx T g
  obtain ⟨hT, hFlow⟩ := hFlowAt β₀ hβf β hβ hb x y hx
  obtain ⟨⟨κ, η, O, _, _, hO, hd, hHistory, _⟩, _, hRatio, _⟩ := hFlow
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let d := P.nativeScale β ⟨(x, y), hx⟩
  have hd₀ : 0 ≤ d := O.dBeta_pos.le.trans hd
  obtain ⟨_, _, hg⟩ := hSmall hbase β hβ hb x y hx
  have hQ := hReal hbase β hβ hb x y hx
  have hSigned (n : ℕ) :=
    shortLag_complexMark_of_real T.native J
      (packet8_stoppedReference_of_packet5On P).radius_pos g hg T.history.lambda T.normalization.z hQ n
      ((L * d) * (2 : ℝ) ^ (-(n : ℝ) / 8)) (hMark hbase β hβ hb x y hx n)
  constructor
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hp := (le_add_of_nonneg_left (norm_nonneg
      (packet7C3Quartic T.native g n - (T.history.lambda n : ℂ)))).trans (hSigned n)
    rw [show (2 : ℝ) ^ (-(n : ℝ) / 8) = decay (1/8)^n by
      rw [decay_pow]
      congr 1
      ring] at hp
    have hCoeff : L / decay (1/8) ≤ H := by dsimp [H]; linarith only [hB, hL]
    refine hp.trans ?_
    calc
      _ = (L / decay (1/8)) * d * decay (1/8)^(n+1) := by
        rw [pow_succ]
        calc
          _ = ((L / decay (1/8)) * decay (1/8)) * d * decay (1/8)^n := by
            rw [div_mul_cancel₀ _ (decay_pos _).ne']
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hd₀)
        (pow_nonneg (decay_pos _).le _)
  intro b c V hfin X Y j
  have hPrices := p8YPhysical_historyDifference_of_orientedMark T hT O hB.le
    (mul_nonneg hL.le hd₀) hO hd hHistory
    (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hRatio n).trans (by norm_num))
    b g c V hfin hSigned j
  exact hPrices.trans_eq (by dsimp only [H]; ring)

end TiltedIsing.Impl.RG.Weak51
