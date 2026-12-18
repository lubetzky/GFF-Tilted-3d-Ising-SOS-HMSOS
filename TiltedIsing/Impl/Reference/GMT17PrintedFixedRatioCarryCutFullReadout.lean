-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSlow
import Mathlib.Tactic

/-! # Signed inherited-carry comparison for the full raw shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Both slow and fast entries of the untrimmed fixed-ratio cut output. -/
@[expose] noncomputable def printedFixedRatioCarryCutRawReadout
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (cut d : ℕ) : JetLocalCoefficients :=
  let S := (printedFixedRatioCenteredCarrySchedule D a w z).mixed (printedFixedRatioSchedule D a w z) cut
  let U := S.input (fun k => 1 + (z k : ℂ)) d
  let O := U.contract (S.pair (d + 1))
  (JetKernel.tsum O.term).localReadout (infraredScale D (d + 2))

/-- The full raw fixed-ratio difference from changing every inherited
carry subtraction after shell one. All-slow terms cancel with the same
fresh quartic, so the fast marked estimate bounds the actual full
readout with constants chosen before the auxiliary receiver datum. -/
theorem printedFixedRatioInheritedCarry_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ d : ℕ,
        let P := printedFixedRatioCarryCutRawReadout D a w z 2 d
        let C := printedFixedRatioCarryCutRawReadout D a w z (d + 2) d
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 0) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 0 := by
  obtain ⟨ε₁, A, Q, hε₁, hA, hQ, HF⟩ := printedFixedRatioCarryCut_fastReadout_comparison_uniform E
  obtain ⟨ε₂, hε₂, HS⟩ := printedFixedRatioCarryCut_fullReadout_eq_add_fast E
  refine ⟨min ε₁ ε₂, A, Q, lt_min hε₁ hε₂, hA, hQ, ?_⟩
  intro D η hη hηε a w z ha hw hz d P C
  let P' := printedFixedRatioCarryCutRawReadout E a w z 2 d
  let C' := printedFixedRatioCarryCutRawReadout E a w z (d + 2) d
  let F (cut : ℕ) := printedFixedRatioCarryCutFastReadout E a w z cut d
  let B := ((printedFixedRatioSchedule E a w z).fresh (d + 1)).localReadout (infraredScale E (d + 2))
  have hSplit (cut : ℕ) : jetFlowLocalEncode (printedFixedRatioCarryCutRawReadout E a w z cut d) =
      jetFlowLocalEncode B + jetFlowLocalEncode (F cut) :=
    HS η hη (hηε.trans (min_le_right _ _)) a w z ha hw hz cut d
  have hD (cut : ℕ) :
      let A := printedFixedRatioCarryCutRawReadout D a w z cut d
      let B := printedFixedRatioCarryCutRawReadout E a w z cut d
      (A.slope, A.quartic) = (B.slope, B.quartic) :=
    printedFixedRatioCarryCut_readout_eq D E a w z cut d
  have hp := hD 2
  have hc := hD (d + 2)
  have hF := HF E η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz d
  have hSlope (cut : ℕ) (ω i : Fin 2) :
      (printedFixedRatioCarryCutRawReadout E a w z cut d).slope ω i =
        B.slope ω i + (F cut).slope ω i :=
    congrArg (fun v : JetFlowLocalVector => v.2.1 ω i) (hSplit cut)
  have hQuartic (cut : ℕ) :
      (printedFixedRatioCarryCutRawReadout E a w z cut d).quartic = B.quartic + (F cut).quartic :=
    congrArg (fun v : JetFlowLocalVector => v.2.2) (hSplit cut)
  have hps : P.slope = P'.slope := congrArg Prod.fst hp
  have hcs : C.slope = C'.slope := congrArg Prod.fst hc
  have hpq : P.quartic = P'.quartic := congrArg Prod.snd hp
  have hcq : C.quartic = C'.quartic := congrArg Prod.snd hc
  constructor
  · intro ω i
    rw [hps, hcs, show P'.slope ω i = _ from hSlope 2 ω i,
      show C'.slope ω i = _ from hSlope (d + 2) ω i, add_sub_add_left_eq_sub]
    exact hF.1 ω i
  · rw [hpq, hcq, show P'.quartic = _ from hQuartic 2,
      show C'.quartic = _ from hQuartic (d + 2), add_sub_add_left_eq_sub]
    exact hF.2

/-- The full untrimmed output of a fixed-ratio schedule. -/
@[expose] noncomputable def PrintedFixedRatioSchedule.rawReadout (S : PrintedFixedRatioSchedule)
    (D : InfraredShellData) (ζ : ℕ → ℂ) (d : ℕ) : JetLocalCoefficients :=
  (JetKernel.tsum ((S.input ζ d).contract (S.pair (d + 1))).term).localReadout (infraredScale D (d + 2))

/-- The uniform inherited-carry estimate on the full raw outputs of the
pure printed and centered-subtraction schedules. -/
theorem printedFixedRatioInheritedCarry_rawReadout_endpoints_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ d : ℕ,
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let P := (printedFixedRatioSchedule D a w z).rawReadout D ζ d
        let C := (printedFixedRatioCenteredCarrySchedule D a w z).rawReadout D ζ d
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 0) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioInheritedCarry_rawReadout_comparison_uniform E
  refine ⟨ε, A, Q, hε, hA, hQ, ?_⟩
  intro D η hη hηε a w z ha hw hz d ζ P C
  have H' := H D η hη hηε a w z ha hw hz d
  let P₀ := printedFixedRatioSchedule D a w z
  let C₀ := printedFixedRatioCenteredCarrySchedule D a w z
  let T := C₀.mixed P₀ 2
  let S := C₀.mixed P₀ (d + 2)
  obtain ⟨⟨hT, hgT⟩, ⟨hS, hgS⟩⟩ := printedFixedRatioCarryCut_input_pair_endpoints D a w z d
  have hP : printedFixedRatioCarryCutRawReadout D a w z 2 d = P := by
    change T.rawReadout D ζ d = P₀.rawReadout D ζ d
    rw [PrintedFixedRatioSchedule.rawReadout, PrintedFixedRatioSchedule.rawReadout,
      show T.input ζ d = P₀.input ζ d from hT, show T.pair (d + 1) = P₀.pair (d + 1) from hgT]
  have hC : printedFixedRatioCarryCutRawReadout D a w z (d + 2) d = C := by
    change S.rawReadout D ζ d = C₀.rawReadout D ζ d
    rw [PrintedFixedRatioSchedule.rawReadout, PrintedFixedRatioSchedule.rawReadout,
      show S.input ζ d = C₀.input ζ d from hS, show S.pair (d + 1) = C₀.pair (d + 1) from hgS]
  dsimp only at H'
  rw [hP, hC] at H'
  exact H'

end TiltedIsing.Impl.Reference.GMT17Printed
