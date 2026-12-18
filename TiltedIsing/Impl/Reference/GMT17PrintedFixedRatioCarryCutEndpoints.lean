-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutComparison
import Mathlib.Tactic

/-! # The printed and centered endpoints of the inherited carry telescope -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem inherit_congr_active (C P : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ)
    (d : ℕ) (hSeed : C.seed = P.seed)
    (hF : ∀ l ≤ d, C.fresh l = P.fresh l) (hG : ∀ l ≤ d, C.pair l = P.pair l)
    (hK : ∀ l ≤ d + 1, 2 ≤ l → C.prepare l = P.prepare l) :
    C.inherit ζ d = P.inherit ζ d := by
  induction d with
  | zero => exact hSeed
  | succ d ih =>
    let step (R : KernelRoots chartCellFermi) (B : JetKernel chartCellFermi)
        (g : JetKernelOneStepPairingData chartCellFermi)
        (prep : JetKernel chartCellFermi → JetKernel chartCellFermi) : KernelRoots chartCellFermi :=
      let U := R.insert B
      let O := U.contract g
      ⟨R.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (R.term i).normalize (ζ (d + 2)))
          (fun i => prep ((O.term (.inr i)).normalize (ζ (d + 2)))),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    change step (C.inherit ζ d) (C.fresh (d + 1)) (C.pair (d + 1)) (C.prepare (d + 2)) =
      step (P.inherit ζ d) (P.fresh (d + 1)) (P.pair (d + 1)) (P.prepare (d + 2))
    rw [ih (fun l hl => hF l (by omega)) (fun l hl => hG l (by omega))
      (fun l hl => hK l (by omega)), hF _ le_rfl, hG _ le_rfl, hK _ le_rfl (by omega)]

/-- Read the fast terminal contraction of a fixed-ratio schedule in its
incoming field units. -/
@[expose] noncomputable def PrintedFixedRatioSchedule.fastReadout (S : PrintedFixedRatioSchedule)
    (D : InfraredShellData) (ζ : ℕ → ℂ) (d : ℕ) : JetLocalCoefficients :=
  (JetKernel.tsum (printedFixedRatioTerminalFast (S.pair (d + 1)) (S.input ζ d).term)).localReadout
    (infraredScale D (d + 2))

/-- The first observed negative-carry cut has the pure printed input.
The last has the input with centered inherited quartic subtraction
throughout. The two endpoints share their fresh quartics and lines. -/
theorem printedFixedRatioCarryCut_input_pair_endpoints (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (d : ℕ) :
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let P := printedFixedRatioSchedule D a w z
    let C := printedFixedRatioCenteredCarrySchedule D a w z
    let T := C.mixed P 2
    let S := C.mixed P (d + 2)
    (T.input ζ d = P.input ζ d ∧ T.pair (d + 1) = P.pair (d + 1)) ∧
      (S.input ζ d = C.input ζ d ∧ S.pair (d + 1) = C.pair (d + 1)) := by
  intro ζ P C T S
  have hFresh (cut l : ℕ) : (C.mixed P cut).fresh l = P.fresh l := by
    simp only [C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self]
  have hPair (cut l : ℕ) : (C.mixed P cut).pair l = P.pair l := by
    simp only [C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self]
  have hT : T.inherit ζ d = P.inherit ζ d :=
    inherit_congr_active T P ζ d rfl (fun l _ => hFresh 2 l) (fun l _ => hPair 2 l)
      (fun l _ hl => ite_eq_right (Nat.not_lt_of_ge hl))
  have hS : S.input ζ d = C.input ζ d := (C.mixed_endpoints P ζ d).2
  have hgS : S.pair (d + 1) = C.pair (d + 1) := ite_eq_left (Nat.lt_succ_self _)
  refine ⟨⟨?_, hPair 2 _⟩, ⟨hS, hgS⟩⟩
  rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hT, hFresh 2 (d + 1)]

/-- Readout at the two pure preparations of the inherited-carry telescope. -/
theorem printedFixedRatioCarryCutFastReadout_endpoints (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (d : ℕ) :
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let P := printedFixedRatioSchedule D a w z
    let C := printedFixedRatioCenteredCarrySchedule D a w z
    printedFixedRatioCarryCutFastReadout D a w z 2 d = P.fastReadout D ζ d ∧
      printedFixedRatioCarryCutFastReadout D a w z (d + 2) d = C.fastReadout D ζ d := by
  intro ζ P C
  let T := C.mixed P 2
  let S := C.mixed P (d + 2)
  obtain ⟨⟨hT, hgT⟩, ⟨hS, hgS⟩⟩ := printedFixedRatioCarryCut_input_pair_endpoints D a w z d
  change T.input ζ d = P.input ζ d at hT
  change S.input ζ d = C.input ζ d at hS
  change T.pair (d + 1) = P.pair (d + 1) at hgT
  change S.pair (d + 1) = C.pair (d + 1) at hgS
  constructor
  · change T.fastReadout D ζ d = P.fastReadout D ζ d
    rw [PrintedFixedRatioSchedule.fastReadout, PrintedFixedRatioSchedule.fastReadout, hT, hgT]
  · change S.fastReadout D ζ d = C.fastReadout D ζ d
    rw [PrintedFixedRatioSchedule.fastReadout, PrintedFixedRatioSchedule.fastReadout, hS, hgS]

/-- Fixed-ratio slope and raw-quartic comparison of the two pure
inherited-carry preparations, uniformly over the auxiliary data. -/
theorem printedFixedRatioInheritedCarry_fastReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ d : ℕ,
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let P := (printedFixedRatioSchedule D a w z).fastReadout D ζ d
        let C := (printedFixedRatioCenteredCarrySchedule D a w z).fastReadout D ζ d
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 0) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioCarryCut_fastReadout_comparison_uniform E
  refine ⟨ε, A, Q, hε, hA, hQ, ?_⟩
  intro D η hη hηε a w z ha hw hz d ζ P C
  have H' := H D η hη hηε a w z ha hw hz d
  obtain ⟨hP, hC⟩ := printedFixedRatioCarryCutFastReadout_endpoints D a w z d
  dsimp only at H'
  rw [hP, hC] at H'
  exact H'

end TiltedIsing.Impl.Reference.GMT17Printed
