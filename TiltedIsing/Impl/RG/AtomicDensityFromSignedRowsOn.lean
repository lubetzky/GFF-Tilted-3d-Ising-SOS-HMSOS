-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityCouplingOn
public import TiltedIsing.Impl.RG.StoppedReferenceAmplitudeOn
public import TiltedIsing.Impl.RG.DensitySignedMemory
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # The density statement from the signed recursion on the stopped reference -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Finset
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

/-- The physical residual after subtracting the actual signed reference
memory and carry at the selected coupling. -/
@[expose] noncomputable def packet8DensityDefect {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d) (g : ℝ) (r : Fin 3) (ω : Fin 2)
    (j : ℕ) : ℂ :=
  T.density (j+1) r ω - (nativeCarry T.native j g * T.density j r ω +
    ∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * T.density t r ω)

/-- The signed one-source defect and the physical initial calibration at
the selected coupling, above a family cutoff. -/
@[expose] def Packet8AtomicPhysicalDensityDefectOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (K : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P (fun {β x y} {hb hx} A J =>
      let T := A.trajectory
      let d := P.nativeScale β ⟨(x, y), hx⟩
      let g := J.inverse T.quarticLimit
      ∀ r ω,
        (∀ j, ‖packet8DensityDefect T g r ω j‖ ≤ K * d * decay (1 / 16) ^ j) ∧
        let p := T.native.shell.p ω
        let pHeight := packet8ModeMomentum (WithLp.toLp 2 ![p.1, p.2])
        let displacement := honeycombNeighborCoord (0, 0) r
        ‖T.density 0 r ω - (coefficientRgLiquidEdgeWeight
          ((P.pressureChart β A.stopped hb x y hx).data.weights A.point.val A.point.property) r : ℂ) *
          Complex.exp (Complex.I * (heightTestAngle pHeight displacement : ℂ))‖ ≤ K * d)

/-- Assemble the stopped density statement once the reference estimates and the
signed residual bound have been supplied at its selected coupling. The
initial physical bound uses the bare phase in the same height coordinates. -/
theorem packet8_atomicDensityOn_of_signedRows
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) {Kref Kphys : ℝ}
    (hKref : 0 < Kref)
    (hReference : Packet8AtomicReferenceDensityEstimatesOn P Kref)
    (hPhysical : Packet8AtomicPhysicalDensityDefectOn P Kphys) :
    ∃ C : ℝ, 0 < C ∧ Packet8AtomicDensityOn P C := by
  obtain ⟨G, hG, hCoupling⟩ := packet8_atomicDensityCouplingAndQuarticOn_of_quarticOn P hQuartic
  let K := max Kref Kphys
  have hK : 0 < K := hKref.trans_le (le_max_left ..)
  let S := 4 * K / (1 - decay (3 / 4))
  let D := 1 - decay (1 / 2) / decay (1 / 32)
  let H := 2 * (2 * K) / (1 - decay (1 / 32))
  let C := max (max G K) (max (H + K) (H * 2))
  have hS : 0 < S := div_pos (by positivity)
    (sub_pos.mpr (decay_lt_one (by norm_num)))
  have hD : 0 < D := by
    unfold D
    rw [decay_div]
    exact sub_pos.mpr (decay_lt_one (by norm_num))
  have hGK : G ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hKC : K ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hCal : H + K ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hTail : H * 2 ≤ C := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  let δ := min ((1 / 4) / K) (D / (2 * S))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hCold : ∀ᶠ β : ℝ in atTop, coefficientRgMovingScale B q β < δ :=
    (firstBulkRate_tendsto_zero B q hq).eventually (gt_mem_nhds hδ)
  obtain ⟨cut, hAt⟩ := eventually_atTop.mp (hScale.and hCold)
  refine ⟨C, hG.trans_le hGK, ?_⟩
  unfold Packet8AtomicReferenceDensityEstimatesOn at hReference
  unfold Packet8AtomicPhysicalDensityDefectOn at hPhysical
  filter_upwards [hCoupling, hReference, hPhysical, eventually_ge_atTop cut]
    with β₀ hCpl hRef hPhys hCut
  intro hbase β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let T := A.trajectory
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let R := packet7C3ReferenceDensityHistory T.native J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  let g := R.coupling T.quarticLimit
  let d := P.nativeScale β ⟨(x, y), hx⟩
  obtain ⟨hg, hQuarticMatch⟩ := hCpl hbase β hβ hb x y hx
  obtain ⟨hInit, ⟨b, hbAmp, hClose⟩, hRows⟩ := hRef hbase β hβ hb x y hx
  have hPhysicalAt := hPhys hbase β hβ hb x y hx
  have hg' : |g| ≤ G * d := hg
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hg') hG
  have hRefK : Kref * d ≤ K * d := mul_le_mul_of_nonneg_right (le_max_left ..) hd
  have hPhysK : Kphys * d ≤ K * d := mul_le_mul_of_nonneg_right (le_max_right ..) hd
  have hSmall := hAt β (hCut.trans ((le_max_right ..).trans hβ))
  have hdδ : d ≤ δ := (hSmall.1 ⟨(x, y), hx⟩).trans hSmall.2.le
  have hKsmall : K * d ≤ 1 / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hdδ.trans (min_le_left ..))
  have hSsmall : S * d / D ≤ 1 / 2 := by
    apply (div_le_iff₀ hD).mpr
    have h := (le_div_iff₀ (show 0 < 2 * S by positivity)).mp (hdδ.trans (min_le_right ..))
    linarith
  have hTransfer (r : Fin 3) (ω : Fin 2) :
      ∃ c : ℂ, ‖c - (coefficientRgLiquidEdgeWeight
          ((P.pressureChart β A.stopped hb x y hx).data.weights A.point.val A.point.property) r : ℂ) *
        Complex.exp (Complex.I * (heightTestAngle
          (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
          (honeycombNeighborCoord (0, 0) r) : ℂ))‖ ≤ (H+K) * d ∧
        ∀ j, ‖T.density j r ω - c * R.density g j ω‖ ≤
          (H*2) * d * (2 : ℝ) ^ (-(j : ℝ) / 32) := by
    have hqBound := packet8_referenceDensity_norm_bounds_of_halfRate ((hbAmp ω).2.trans hRefK)
      (fun j => (hClose j ω).trans (mul_le_mul_of_nonneg_right hRefK (by positivity))) hKsmall
    have hq₀ j : R.density g j ω ≠ 0 := by
      intro hz
      have hLower := (hqBound j).1
      rw [hz, norm_zero] at hLower
      norm_num at hLower
    have hZero := packet8_initialDensityRatio_bound R (hInit ω) ((hPhysicalAt r ω).2.trans hPhysK)
    have hRec j : T.density (j+1) r ω =
        nativeCarry T.native j g * T.density j r ω +
          (∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * T.density t r ω) +
          packet8DensityDefect T g r ω j := by
      unfold packet8DensityDefect
      ring
    have hRatio := packet8_densityRatio_bound_of_signedMemory
      (u := fun j => T.density j r ω) (q := fun j => R.density g j ω)
      (a := fun j => nativeCarry T.native j g) (m := packet8ReferenceMemory T.native g ω)
      (e := packet8DensityDefect T g r ω) (E := K) (B := K) (d := d)
      hK.le hK.le hd hqBound (hRows ω).1 hRec
      (fun j t ht => ((hRows ω).2 j t ht).trans
        (mul_le_mul_of_nonneg_right hRefK (pow_nonneg (decay_pos _).le _)))
      (fun j => ((hPhysicalAt r ω).1 j).trans
        (mul_le_mul_of_nonneg_right hPhysK (pow_nonneg (decay_pos _).le _)))
    have hConst : 2 * (2 * K) * 2 / (1 - decay (1 / 32)) = H * 2 := by
      dsimp only [H]
      ring
    simpa only [hConst] using (packet8_densityTransfer_of_ratioRecursion
      (u := fun j => T.density j r ω) (q := fun j => R.density g j ω)
      (A := 2 * K) (B := S) (E := K) (M := 2)
      (by positivity : 0 ≤ 2 * K) hS.le hd
      hq₀ (fun j => (hqBound j).2) hZero hSsmall hRatio)
  choose c hc using hTransfer
  exact ⟨⟨hg'.trans (mul_le_mul_of_nonneg_right hGK hd), hQuarticMatch, hInit, b, c,
    fun ω => (hbAmp ω).1, fun ω => (hbAmp ω).2.trans (hRefK.trans (mul_le_mul_of_nonneg_right hKC hd)),
    fun j ω => (hClose j ω).trans (mul_le_mul_of_nonneg_right
      (hRefK.trans (mul_le_mul_of_nonneg_right hKC hd)) (by positivity)),
    fun j r ω => ((hc r ω).2 j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hTail hd) (by positivity)),
    fun r ω => (hc r ω).1.trans (mul_le_mul_of_nonneg_right hCal hd)⟩⟩

end TiltedIsing.Impl.RG.Weak51
