-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityCouplingOn
public import TiltedIsing.Impl.RG.DensityReferenceMemory
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # The reference amplitude at the stopped coupling -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge Metric Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology

/-- The reference density estimates are on the fixed stopped reference,
including the canonical signed birth columns at the same coupling. -/
@[expose] def Packet8AtomicReferenceDensityEstimatesOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (K : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
    let R := packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
    let g := R.coupling A.trajectory.quarticLimit
    let d := P.nativeScale β ⟨(x, y), hx⟩
    (∀ ω, R.rawDensity g 0 ω ≠ 0) ∧
    (∃ b : Fin 2 → ℂ, (∀ ω, b ω ≠ 0 ∧ ‖b ω - 1‖ ≤ K * d) ∧
      ∀ j ω, ‖R.density g j ω - b ω‖ ≤ K * d * (2 : ℝ) ^ (-(j : ℝ) / 2)) ∧
    ∀ ω,
      (∀ j, R.density g (j+1) ω = nativeCarry A.trajectory.native j g * R.density g j ω +
        ∑ t ∈ range (j+1), packet8ReferenceMemory A.trajectory.native g ω j t * R.density g t ω) ∧
      ∀ j t, t ≤ j →
        ‖packet8ReferenceMemory A.trajectory.native g ω j t‖ ≤ K * d * decay (3 / 4) ^ (j-t))

/-- Transfer the closed C.3 multiplier estimate and the signed memory to
the stopped reference. The stopped inverse still selects the coupling. -/
theorem packet8_atomicReferenceDensityEstimatesOn_of_closedMultiplier
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMemCap : P.hRun.selection.s.val ≤
      (packet8_referenceMemory_of_proposition10 P.hRun.support.val P.hRun.support.property hPrinted).choose)
    {r : ℝ} {rho : _ → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho)
    (hClosed : ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) :
    ∃ K : ℝ, 0 < K ∧ Packet8AtomicReferenceDensityEstimatesOn P K := by
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let V := packet8_stoppedReference_of_packet5On P
  let D := packet7C3SelectedChart P.hRun.selection.P
  obtain ⟨G, hG, hCoupling⟩ := packet8_atomicDensityCouplingAndQuarticOn_of_quarticOn P hQuartic
  obtain ⟨rM, M, hrM, hM, hMemory⟩ :=
    (packet8_referenceMemory_of_proposition10 P.hRun.support.val P.hRun.support.property
      hPrinted).choose_spec.2 P.hRun.selection.P hMemCap
  have hHalf := hR1.real_halfRate
  obtain ⟨hr, A, hA, hAmp⟩ := hHalf
  let K := max (A * G) (max ((1 + A * r) * (A * G)) (M * G))
  have hK : 0 < K := (mul_pos hA hG).trans_le (le_max_left ..)
  have hK₁ : A * G ≤ K := le_max_left ..
  have hK₂ : (1 + A * r) * (A * G) ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hK₃ : M * G ≤ K := (le_max_right ..).trans (le_max_right ..)
  let rCommon := min r (min rM V.ρ)
  have hrCommon : 0 < rCommon := lt_min hr (lt_min hrM V.radius_pos)
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hCold : ∀ᶠ β : ℝ in atTop, G * coefficientRgMovingScale B q β < rCommon :=
    (tendsto_order.1 (by simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero B q hq).const_mul G)).2 _ hrCommon
  obtain ⟨cut, hColdAt⟩ := eventually_atTop.mp (hScale.and hCold)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hCoupling, eventually_ge_atTop (max P.hRun.cutoff cut)] with β₀ hCouple hCut
  intro hbase β hβ hb x y hx
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    F hF Q β₀ hβ hb hx).trajectory
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let g := J.inverse T.quarticLimit
  let d := P.nativeScale β ⟨(x, y), hx⟩
  have hg : |g| ≤ G * d := (hCouple hbase β hβ hb x y hx).1
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hg) hG
  have hCold₁ := hColdAt β (((le_max_right ..).trans hCut).trans ((le_max_right ..).trans hβ))
  have hCommon := (hg.trans (mul_le_mul_of_nonneg_left (hCold₁.1 ⟨(x, y), hx⟩) hG.le)).trans_lt
    hCold₁.2
  have hgR : |g| < r := hCommon.trans_le (min_le_left ..)
  have hgM : |g| < rM := hCommon.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgV : |g| < V.ρ := hCommon.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hgC : (g : ℂ) ∈ ball 0 r := by simpa [mem_ball_zero_iff] using hgR
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl ((le_max_left ..).trans hCut)).trans hβ
  obtain ⟨i, hi⟩ := stopped_native_chart P.hRun β hβRun hb x y hx
  have hChart : T.native = D i := by
    have hSame := (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβRun hb hx).symm
    exact (congrArg Packet8NativeTrajectoryAt.native hSame).trans hi
  have hReadChart (E : AdaptedInfraredCutoffData) (hE : E = D i)
      (field : ∀ u, |u| < V.ρ → ∀ j, 0 < (packet7C3Field E u j).re)
      (hReal : ∀ j, (packet7C3Field E g j).im = 0) :
      let R := packet7C3ReferenceDensityHistory E J.inverse V.ρ V.radius_pos field
      (∀ ω, R.rawDensity g 0 ω ≠ 0) ∧
      (∃ b : Fin 2 → ℂ, (∀ ω, b ω ≠ 0 ∧ ‖b ω - 1‖ ≤ K * d) ∧
        ∀ j ω, ‖R.density g j ω - b ω‖ ≤ K * d * (2 : ℝ) ^ (-(j : ℝ) / 2)) ∧
      ∀ ω,
        (∀ j, R.density g (j+1) ω = nativeCarry E j g * R.density g j ω +
          ∑ t ∈ range (j+1), packet8ReferenceMemory E g ω j t * R.density g t ω) ∧
        ∀ j t, t ≤ j →
          ‖packet8ReferenceMemory E g ω j t‖ ≤ K * d * decay (3 / 4) ^ (j-t) := by
    subst E
    let R := packet7C3ReferenceDensityHistory (D i) J.inverse V.ρ V.radius_pos field
    have hDensity j ω := packet7C3ReferenceDensityHistory_density (D i) J.inverse V.radius_pos field
      hgV hReal j ω
    refine ⟨fun ω => packet8_referenceRawDensity_zero_ne_zero_of_halfRate hR1.real_halfRate i
      J.inverse V.radius_pos field hgR hgV ω, ?_, ?_⟩
    · have hRead (ω : Fin 2) :
          ∃ b : ℂ, (b ≠ 0 ∧ ‖b - 1‖ ≤ K * d) ∧
            ∀ j, ‖R.density g j ω - b‖ ≤ K * d * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)
        obtain ⟨_, _, _, _, b, hb, hb₁, e, hErr⟩ := (hAmp i w).2 g hgR
        have hρ : (rho i w g).re = 1 := by simp [hClosed i w hgC]
        have hACold : A * |g| ≤ (A * G) * d :=
          (mul_le_mul_of_nonneg_left hg hA.le).trans_eq (by ring)
        have hB : ‖b‖ ≤ 1 + A * r := by
          have h := norm_add_le (b - 1) (1 : ℂ)
          rw [sub_add_cancel, norm_one] at h
          have h' := mul_le_mul_of_nonneg_left hgR.le hA.le
          linarith
        refine ⟨b, ⟨hb, hb₁.trans (hACold.trans (mul_le_mul_of_nonneg_right hK₁ hd))⟩, fun j => ?_⟩
        rw [hDensity j ω]
        change ‖packet7C3Density (D i) g j w - b‖ ≤ _
        rw [(hErr j).1]
        simp only [hρ, Complex.ofReal_one, one_pow, mul_one, mul_add, add_sub_cancel_left, norm_mul]
        have h₁ := mul_le_mul hB (hErr j).2 (norm_nonneg _) (by positivity)
        refine h₁.trans ?_
        have h₂ := (mul_le_mul_of_nonneg_left hACold (by positivity : 0 ≤ 1 + A * r)).trans
          (show (1 + A * r) * ((A * G) * d) ≤ K * d from
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK₂ hd))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      choose b hb hq using hRead
      exact ⟨b, hb, fun j ω => hq ω j⟩
    · intro ω
      obtain ⟨hRec, hLag⟩ := hMemory i ω g hgM
      refine ⟨fun j => ?_, fun j t ht => ?_⟩
      · simpa only [hDensity] using hRec j
      · exact (hLag j t ht).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hg hM.le).trans
            (show M * (G * d) ≤ K * d by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK₃ hd))
          (pow_nonneg (decay_pos _).le _))
  exact hReadChart T.native hChart J.field_pos (J.field_real _ hgV)

end TiltedIsing.Impl.RG.Weak51
