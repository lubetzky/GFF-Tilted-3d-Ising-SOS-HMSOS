-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCountedShortLagOn
public import TiltedIsing.Impl.Dimers.Input3Holds
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnTerminalCappedMatchedReferenceComponentsNear
public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.RG.WardSelectedTerminalFromRemergeCaps

import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge Packet3 Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Brouwer
open scoped Topology

local notation "X" => SourceRGRawSourceSpace

/-- Counted flow and signed primitive comparison on a fixed stopped
selection, with the common constants chosen before the chart point. -/
@[expose] def Packet8CountedShortLagRowsOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
      ∃ κ ρ B Q E : ℝ, 1 ≤ Q ∧
      (P188.Along P.hRun.selection fun d T => ∀ r : Fin 3,
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow)
        (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X) (state free : ℕ → X),
        O.FlowIsCausal ∧ O.initialInteraction = T.compensated ∧
        T.history = O.flow.history ∧ O.dBeta = d ∧
        CoefficientRgPhysicalSourceFlowInputsAt T.native O.toProduction
          (T.sourceField (E := {(0, r)})) (fun _ => 1) κ ρ B Q (19 / 32) S state free ∧
        CoefficientRgPhysicalSourceReadoutInputs T.native O.normalizedShells O.prescribedHistory
          O.initialInteraction T.sourceField (F := {(0, r)}) (fun _ => 1) ∧
        ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
          ∀ u v, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u v =
            (packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k e (u, v) (a, b)) ∧
      (Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ (r : Fin 3) j k, k ≤ j → 4 * (j - k) < j →
        ∀ (ω : Fin 2) (b : Fin 2 × Fin 2),
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor T.native ω)
        let path := ∑ t ∈ Finset.range (j+1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
        ∀ᶠ L : ℝ in atTop,
          ‖(packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k (0, r) (ω, ω) b -
            (if b = (ω, ω) then nativeBirthColumn T.native g w L j k else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-k)))

private theorem shortLagRows_of_countedRows
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hRows : Packet8CountedShortLagRowsOn P) :
    ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn P K C θ E := by
  obtain ⟨κ, ρ, B, Q, E, hQ, hFlow, hComparison⟩ := hRows
  refine ⟨B, Q, 19 / 32, E, hQ, by norm_num, ?_, ?_⟩
  · rw [Real.lt_rpow_iff_log_lt (by norm_num) (by norm_num)]
    have hPow : (19 / 32 : ℝ)^4 < 2⁻¹ ^ 3 := by norm_num
    have hLog := Real.strictMonoOn_log (by norm_num [Set.mem_Ioi] : (19 / 32 : ℝ)^4 ∈ Set.Ioi 0)
      (by norm_num [Set.mem_Ioi] : ((2 : ℝ)⁻¹)^3 ∈ Set.Ioi 0) hPow
    rw [Real.log_pow, Real.log_pow, Real.log_inv] at hLog
    linarith
  · exact packet8_atomicPhysicalShortLagOn_of_countedFlow_and_primitiveComparison
      P hFlow hComparison

/-- The counted row package supplies the exact canonical ShortLag row binder. -/
theorem packet8_shortLagLeaf_rows_of_countedRows
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (hCountedRows : ∀ F (hF : Admissible F), Packet8CountedShortLagRowsOn (I F hF)) →
    ∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E := by
  intro hBulk hL ε hε hsmall hSelected I hCountedRows F hF
  exact shortLagRows_of_countedRows (I F hF) (hCountedRows F hF)

end TiltedIsing.Impl.RG.Weak51
