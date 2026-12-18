-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityCouplingOn
public import TiltedIsing.Impl.RG.RouteBUniformItem5SelectedCost

/-! # Bounds from the density record on the stopped reference -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Dimers Lozenge TiltedIsing.Impl.Transfer
open scoped Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The selected normalized density bounds the source rows used by the
restored reference on its common real coupling interval. -/
theorem routeBSelected_sourceDensityBound_of_referenceDensityAt
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d C ρ σ : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d}
    {A : Packet8NativeSelectedMemberAt ν T} {J : Packet8StoppedReferenceAt T.native ρ σ}
    (hρ : 0 < ρ)
    (D : Packet8NativeSelectedDensityAt A
      (packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos) C)
    (hg : |J.inverse T.quarticLimit| < ρ) :
    ∃ M ≥ 0, ∀ j l t, ‖D.c l t * packet7C3Density T.native (J.inverse T.quarticLimit) j
      (packet7C3Chirality (referenceLatticeOrientedFlavor T.native t))‖ ≤ M := by
  let R := packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos
  let g := J.inverse T.quarticLimit
  let M₁ := ∑ l : Fin 3, ∑ t : Fin 2, ‖D.c l t‖
  let M₂ := |C*d| + ∑ t : Fin 2, ‖D.b t‖
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM₂ : 0 ≤ M₂ := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨M₁*M₂, mul_nonneg hM₁ hM₂, ?_⟩
  intro j l t
  rw [← packet7C3ReferenceDensityHistory_density T.native J.inverse hρ J.field_pos hg
    (J.field_real g hg) j t, norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) hM₁
  · exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l))
  · have hq : ‖R.density g j t - D.b t‖ ≤ C*d*(2 : ℝ)^(-(j : ℝ)/2) := D.q_close j t
    have hpow : (2 : ℝ)^(-(j : ℝ)/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hq' : ‖R.density g j t - D.b t‖ ≤ |C*d| :=
      hq.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_eq (mul_one _)))
    calc
      ‖R.density g j t‖ = ‖(R.density g j t - D.b t) + D.b t‖ := by rw [sub_add_cancel]
      _ ≤ ‖R.density g j t - D.b t‖ + ‖D.b t‖ := norm_add_le _ _
      _ ≤ M₂ := add_le_add hq' (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ t))

/-- The selected physical quartic enters any fixed positive reference
coupling radius after a common cold cutoff. -/
theorem routeBSelected_coupling_eventually_lt_of_quarticOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) {r : ℝ} (hr : 0 < r) :
    Packet8AtomicEventuallyOn P (fun A J => ‖J.inverse A.trajectory.quarticLimit‖ < r) := by
  obtain ⟨C, hC, hCoupling⟩ := packet8_atomicDensityCouplingAndQuarticOn_of_quarticOn P hQuartic
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hLimit : Tendsto (fun β : ℝ => C * coefficientRgMovingScale B q β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero B q hq).const_mul C
  obtain ⟨βcut, hCut⟩ := eventually_atTop.mp (hScale.and (hLimit.eventually_lt_const hr))
  filter_upwards [hCoupling, eventually_ge_atTop βcut] with β₀ hAt hβcut
  intro hbase β hβ hb x y hx
  have hc := hAt hbase β hβ hb x y hx
  have hβcut' : βcut ≤ β := hβcut.trans (le_max_right _ _ |>.trans hβ)
  obtain ⟨hS, hSmall⟩ := hCut β hβcut'
  exact ((by simpa only [packet7C3ReferenceDensityHistory, Real.norm_eq_abs] using hc.1 :
    _ ≤ C * P.nativeScale β ⟨(x, y), hx⟩).trans
      (mul_le_mul_of_nonneg_left (hS ⟨(x, y), hx⟩) hC.le)).trans_lt hSmall

/-- At every sufficiently cold point the literal traced chart is a
member of the stopped producer's compact chart family. -/
theorem routeBSelected_outer_mem_compact_on_stoppedTrace
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      ∃ i : P.weights.weights × DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b,
        movingNativeChart A.trajectory.outer = movingNativeChart (P.hRun.selection.P.O i.1 i.2)) := by
  filter_upwards [eventually_ge_atTop P.hRun.cutoff] with β₀ hCutAt
  intro hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutAt).trans hβ
  let Aref := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q
    P.hRun.cutoff hβG hb hx
  have hSame : A.trajectory = Aref.trajectory :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).symm
  let chart := Q.pressureChart β Aref.stopped hb x y hx
  let w : Q.weights.weights :=
    ⟨chart.data.weights Aref.point.val Aref.point.property, chart.weights_mem Aref.point.val Aref.point.property⟩
  obtain ⟨hStart, sites, hd, hRun⟩ := P.hRun.run_eq β hβG hb x y hx
  let T := P188.run P.hRun.selection β hStart ⟨(x, y), hx⟩ w sites
  have hRun' : Aref.trajectory = (hd ▸ T) :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβG hb hx).trans hRun
  have hOuter (d : ℝ) (e : coefficientRgMovingScale P.hRun.selection.B.val P.hRun.selection.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx w.val d).outer = T.outer := by
    cases e
    rfl
  have hO : A.trajectory.outer = T.outer :=
    (congrArg Packet8NativeTrajectoryAt.outer (hSame.trans hRun')).trans (hOuter _ hd)
  exact ⟨(w, T.parameter), congrArg movingNativeChart hO⟩

end TiltedIsing.Impl.RG.Weak51
