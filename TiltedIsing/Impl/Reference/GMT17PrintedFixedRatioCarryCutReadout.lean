-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarrySuffixFibre
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import Mathlib.Tactic

/-! # Signed fixed-ratio readout of a negative inherited carry -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem carrySlope_le_magnitude (v : JetLocalCoefficients) (w a : Fin 2) :
    ‖v.slope w a‖ ≤ (v.magnitude : ℝ) := by
  exact_mod_cast (Finset.le_sup (s := Finset.univ)
    (f := fun wa : Fin 2 × Fin 2 => ‖v.slope wa.1 wa.2‖₊)
    (Finset.mem_univ (w, a))).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The signed difference between adjacent inherited-carry cuts at fixed
ratios, read on their normally summable fast terminal contractions.
The slope costs one activity and the raw quartic costs two, with the
same radius at birth and the same three-quarter memory. -/
theorem printedFixedRatioCarryCut_fastReadout_sub_le (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ j n : ℕ,
        let k := j + 2
        let l := k + n
        let s := infraredScale D l / 2
        let g := printedFixedRatioReceivingPair D w z l
        let R := printedFixedRatioCarryCutSides D a w z j l
        let C := (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout s
        let P := (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout s
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * (radius k * memory (3 / 4) l k)) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * (radius k * memory (3 / 4) l k) := by
  obtain ⟨ε₁, hε₁, HF⟩ := printedFixedRatioCarryCut_suffix_and_terminalFibres D
  obtain ⟨ε₂, A, Q, hε₂, hA, hQ, HM⟩ := printedFixedRatioCarryCut_suffixReadouts D
  refine ⟨min ε₁ ε₂, A, Q, lt_min hε₁ hε₂, hA, hQ, ?_⟩
  intro η hη hηε a w z ha hw hz j n k l s g R C P
  obtain ⟨_, ⟨F⟩, κ, b, hκ, hb, hC, hP, hN⟩ :=
    HF η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz j n
  obtain ⟨hS, hQ₀⟩ := HM η hη (hηε.trans (min_le_right _ _)) a w z ha hw hz j n
  let M := printedPreparedMixedMarkSuffix D k (printedFixedRatioCarryCutSides D a w z j)
    (printedFixedRatioReceivingPair D w z) (fun l => 1 + (z (l + 1) : ℂ))
    (printedFixedRatioCarryCutSeed D a w z j) n
  let N := printedFixedRatioTerminalMarks g R.2.1 R.2.2 M.2
  let g₁ := A * η * (radius k * memory (3 / 4) l k)
  let g₂ := Q * η ^ 2 * (radius k * memory (3 / 4) l k)
  have hRadius : 0 ≤ radius k := by unfold radius; positivity
  have hMemory : 0 ≤ memory (3 / 4) l k := by unfold memory; positivity
  have hG₁ : 0 ≤ g₁ := by dsimp only [g₁]; positivity
  have hG₂ : 0 ≤ g₂ := by dsimp only [g₂]; positivity
  have hNS : (∑' i, ENNReal.ofReal (((N i).localReadout s).magnitude : ℝ)) ≤ ENNReal.ofReal g₁ := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact hS
  have hNQ : (∑' i, ‖((N i).localReadout s).quartic‖ₑ) ≤ ENNReal.ofReal g₂ := by
    simp_rw [← ofReal_norm]
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact hQ₀
  let Y : JetKernelTreeNormParameters :=
    ⟨κ, b, s, zero_lt_one.trans_le hb, half_pos (div_pos D.dStar.property (by positivity))⟩
  have ht : infraredScale D (l + 1) = s := infraredScale_succ D l
  change (∑' i, (printedFixedRatioTerminalFast g R.2.1 i).normAt κ b (infraredScale D (l + 1))) < ⊤ at hC
  change (∑' i, (printedFixedRatioTerminalFast g R.2.2 i).normAt κ b (infraredScale D (l + 1))) < ⊤ at hP
  change ∀ i, (N i).FiniteAt κ b (infraredScale D (l + 1)) at hN
  rw [ht] at hC hP hN
  constructor
  · intro ω i
    let S : JetFlowLocalVector →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
      (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
    let φ : JetFlowLocalVector →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) i).comp ((ContinuousLinearMap.proj (R := ℂ) ω).comp S)
    have hMark : (∑' j, ‖φ (jetFlowLocalEncode ((N j).localReadout s))‖ₑ) ≤ ENNReal.ofReal g₁ :=
      (ENNReal.tsum_le_tsum (fun j => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (carrySlope_le_magnitude ((N j).localReadout s) ω i))).trans hNS
    exact (F.readout_sub_le_of_norms Y hκ hb hC hP hN φ g₁ hG₁ hMark).2
  · let φ : JetFlowLocalVector →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
    exact (F.readout_sub_le_of_norms Y hκ hb hC hP hN φ g₂ hG₂ hNQ).2

end TiltedIsing.Impl.Reference.GMT17Printed
