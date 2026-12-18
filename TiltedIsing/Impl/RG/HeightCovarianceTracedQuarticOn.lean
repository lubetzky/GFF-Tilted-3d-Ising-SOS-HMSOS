-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceTracedStoppedTrajectoryOn
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # Quartic coordinates of the reference on the stopped trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Set TiltedIsing.Impl.Reference
open scoped Topology

/-- Restrict the analytic inverse to the interval where its native
field is positive and real. The chart family is indexed at the base cutoff,
so the radii also work at every subsequent cutoff. -/
theorem packet8_traced_referenceFields_of_packet7On
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F)
    (βbase : ℝ)
    (hReference :
      let I := {β : ℝ //
        (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P βbase).threshold ≤ β ∧
        β ∈ (F.D.slice β).betaRange} × F.K
      let D (i : I) := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
        F hF P βbase i.1.property.1 i.1.property.2 i.2.property).trajectory.native
      Packet7C3NativeCouplingSelection D ∧
        ∃ rF : ℝ, 0 < rF ∧ ∀ i g, |g| < rF → ∀ j,
          0 < (packet7C3Field (D i) g j).re ∧ (packet7C3Field (D i) g j).im = 0) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ 0 < σ ∧
      ∀ (β₀ : ℝ), βbase ≤ β₀ → ∀ (β : ℝ)
        (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P β₀).threshold ≤ β)
        (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
          F hF P β₀ hβ hb hx
        ∃ forward inverse : ℝ → ℝ,
          AnalyticOnNhd ℝ forward (Ioo (-ρ) ρ) ∧
          InjOn forward (Ioo (-ρ) ρ) ∧
          AnalyticOnNhd ℝ inverse (Ioo (-σ) σ) ∧
          (∀ g, |g| < ρ →
            Tendsto (packet7C3Quartic A.trajectory.native g) atTop (𝓝 (forward g : ℂ))) ∧
          (∀ ell, |ell| < σ → |inverse ell| < ρ ∧ forward (inverse ell) = ell) ∧
          (∀ g, |g| < ρ → ∀ j, 0 < (packet7C3Field A.trajectory.native g j).re) ∧
          ∀ g, |g| < ρ → ∀ j, (packet7C3Field A.trajectory.native g j).im = 0 := by
  obtain ⟨⟨rQ, sQ, C, hrQ, hsQ, hC, hQ⟩, rF, hrF, hField⟩ := hReference
  let ρ := min rQ rF
  let σ := min sQ (rF / C)
  refine ⟨ρ, σ, lt_min hrQ hrF, lt_min hsQ (div_pos hrF hC), ?_⟩
  intro β₀ hbase β hβ hb x y hx
  have hβbase :
      (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P βbase).threshold ≤ β :=
    (max_le_max le_rfl hbase).trans hβ
  let i : {t : ℝ //
      (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P βbase).threshold ≤ t ∧
      t ∈ (F.D.slice t).betaRange} × F.K := ⟨⟨β, hβbase, hb⟩, ⟨(x, y), hx⟩⟩
  obtain ⟨f, inv, hf, hinv, hinj, hquartic, hspec⟩ := hQ i
  have hρQ : Ioo (-ρ) ρ ⊆ Ioo (-rQ) rQ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hσQ : Ioo (-σ) σ ⊆ Ioo (-sQ) sQ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨f, inv, hf.mono hρQ, hinj.mono hρQ, hinv.mono hσQ, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact (hquartic g (hg.trans_le (min_le_left _ _))).2.2
  · intro ell hell
    obtain ⟨hinQ, hbound, hEq, _⟩ := hspec ell (hell.trans_le (min_le_left _ _))
    have hinF : |inv ell| < rF := hbound.trans_lt <| by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp (hell.trans_le (min_le_right _ _))
    exact ⟨lt_min hinQ hinF, hEq⟩
  · intro g hg j
    exact (hField i g (hg.trans_le (min_le_right _ _)) j).1
  · intro g hg j
    exact (hField i g (hg.trans_le (min_le_right _ _)) j).2

/-- Enter the prescribed inverse interval by raising the temperature
cutoff using the cold quartic estimate of the stopped producer. -/
theorem packet8_traced_quarticSmall_of_coldBoundOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F)
    {σ B q L : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hL : 0 ≤ L) (βbase : ℝ)
    (hScale : ∀ β, P.threshold ≤ β → ∀ ξ : F.K,
      P.nativeScale β ξ ≤ coefficientRgMovingScale B q β)
    (hQuarticBound : ∀ (β : ℝ)
      (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P βbase).threshold ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
        F hF P βbase hβ hb hx
      |(P.trajectory β A.stopped hb x y hx A.point.val A.point.property).val.quarticLimit| ≤
        L * P.nativeScale β ⟨(x, y), hx⟩) :
    ∃ βmin : ℝ, βbase ≤ βmin ∧
      ∀ (β₀ : ℝ), βmin ≤ β₀ → ∀ (β : ℝ)
        (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P β₀).threshold ≤ β)
        (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
          F hF P β₀ hβ hb hx
        |A.trajectory.quarticLimit| < σ := by
  have hDecay : Tendsto (fun β => L * coefficientRgMovingScale B q β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero B q hq).const_mul L
  obtain ⟨b, hsmall⟩ := eventually_atTop.mp ((tendsto_order.1 hDecay).2 σ hσ)
  refine ⟨max βbase b, le_max_left _ _, ?_⟩
  intro β₀ h₀ β hβ hb x y hx
  have hβbase :
      (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P βbase).threshold ≤ β :=
    (max_le_max le_rfl ((le_max_left _ _).trans h₀)).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P β₀ hβ hb hx
  change |A.trajectory.quarticLimit| < σ
  calc
    |A.trajectory.quarticLimit| ≤ L * P.nativeScale β ⟨(x, y), hx⟩ :=
      hQuarticBound β hβbase hb x y hx
    _ ≤ L * coefficientRgMovingScale B q β := mul_le_mul_of_nonneg_left
      (hScale β A.stopped ⟨(x, y), hx⟩) hL
    _ < σ := hsmall β (((le_max_right _ _).trans h₀).trans ((le_max_right _ _).trans hβ))

end TiltedIsing.Impl.RG.Weak51
