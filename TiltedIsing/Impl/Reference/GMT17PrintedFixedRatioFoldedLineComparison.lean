-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSigned
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineTerminalBirth
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineScale
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSum
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutReadout
import Mathlib.Tactic

/-! # Fixed-ratio comparison of the full folded line readouts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem lineFibre_localReadout_sub_le {I J : Type}
    {C P : I → JetKernel chartCellFermi} {N : J → JetKernel chartCellFermi}
    (F : PrintedFixedRatioSignedFibre C P N) {κ b s A B : ℝ}
    (hκ : 0 < κ) (hb : 1 ≤ b) (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : (∑' i, (C i).normAt κ b s) < ⊤) (hP : (∑' i, (P i).normAt κ b s) < ⊤)
    (hN : ∀ i, (N i).FiniteAt κ b s)
    (hS : (∑' i, ENNReal.ofReal (((N i).localReadout s).magnitude : ℝ)) ≤ ENNReal.ofReal A)
    (hQ : (∑' i, ENNReal.ofReal ‖((N i).localReadout s).quartic‖) ≤ ENNReal.ofReal B) :
    let x := (JetKernel.tsum C).localReadout s
    let y := (JetKernel.tsum P).localReadout s
    (∀ ω i, ‖y.slope ω i - x.slope ω i‖ ≤ A) ∧ ‖y.quartic - x.quartic‖ ≤ B := by
  intro x y
  let t : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
  constructor
  · intro ω i
    let S : JetFlowLocalVector →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
      (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
    let φ : JetFlowLocalVector →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) i).comp ((ContinuousLinearMap.proj (R := ℂ) ω).comp S)
    have hMark : (∑' j, ‖φ (jetFlowLocalEncode ((N j).localReadout s))‖ₑ) ≤ ENNReal.ofReal A :=
      (ENNReal.tsum_le_tsum (fun j => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (carrySlope_le_magnitude ((N j).localReadout s) ω i))).trans hS
    exact (F.readout_sub_le_of_norms t hκ hb hC hP hN φ A hA hMark).2
  · let φ : JetFlowLocalVector →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
    simp_rw [ofReal_norm] at hQ
    exact (F.readout_sub_le_of_norms t hκ hb hC hP hN φ B hB hQ).2

private theorem foldedLine_fastReadout_sub_le (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ fresh j d : ℕ, j ≤ d →
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let S (cut : ℕ) := (printedFixedRatioFoldedLineCut D a w z fresh cut).fastReadout D ζ d
        let m := radius (j + 1) ^ 2 * memory (3 / 4) (d + 1) (j + 1)
        (∀ ω i, ‖(S (j + 2)).slope ω i - (S (j + 1)).slope ω i‖ ≤ A * η * m) ∧
          ‖(S (j + 2)).quartic - (S (j + 1)).quartic‖ ≤ Q * η ^ 2 * m := by
  obtain ⟨ε₀, hε₀, HF⟩ := printedFixedRatioFoldedLineCut_terminalBirthFibre D
  obtain ⟨ε₁, hε₁, HS⟩ := printedFixedRatioFoldedLineCut_terminalFibre D
  obtain ⟨p, hp, HP⟩ := printedFixedRatioFoldedLineCut_birthMass D
  obtain ⟨bP, _, HP⟩ := HP p hp le_rfl
  obtain ⟨A₀, Q₀, ε₂, hA₀, hQ₀, hε₂, HP⟩ := HP bP le_rfl
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioFoldedLineCut_suffixMass D
  obtain ⟨bQ, _, HQ⟩ := HQ q hq le_rfl
  obtain ⟨_, _, A₁, Q₁, ε₃, _, _, hA₁, hQ₁, hε₃, HQ⟩ := HQ bQ le_rfl
  let A := max A₀ A₁
  let Q := max Q₀ Q₁
  refine ⟨min (min ε₀ ε₁) (min ε₂ ε₃), A, Q, lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃),
    hA₀.trans_le (le_max_left _ _), hQ₀.trans_le (le_max_left _ _), ?_⟩
  intro η hη hε a w z ha hw hz fresh j d hj ζ S m
  have hm : 0 ≤ m := by dsimp only [m, memory]; positivity
  have enlarge {a' q' : ℝ} (ha' : a' ≤ A) (hq' : q' ≤ Q) :
      (∀ ω i, ‖(S (j + 2)).slope ω i - (S (j + 1)).slope ω i‖ ≤ a' * η * m) ∧
        ‖(S (j + 2)).quartic - (S (j + 1)).quartic‖ ≤ q' * η ^ 2 * m →
      (∀ ω i, ‖(S (j + 2)).slope ω i - (S (j + 1)).slope ω i‖ ≤ A * η * m) ∧
        ‖(S (j + 2)).quartic - (S (j + 1)).quartic‖ ≤ Q * η ^ 2 * m := by
    rintro ⟨hs, hq⟩
    exact ⟨fun ω i => (hs ω i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' hη) hm),
      hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' (sq_nonneg η)) hm)⟩
  rcases lt_or_eq_of_le hj with hlt | rfl
  · apply enlarge (le_max_right A₀ A₁) (le_max_right Q₀ Q₁)
    let n := d - (j + 1)
    have hl : j + 2 + n = d + 1 := by dsimp only [n]; omega
    obtain ⟨F, κ, b, hκ, hb, hC, hP, hN⟩ :=
      HS η hη ((hε.trans (min_le_left _ _)).trans (min_le_right _ _)) a w z ha hw hz fresh j n
    let Raw (l : ℕ) :=
      let R := printedFixedRatioFoldedLineCut_sides D a w z fresh j l
      let g := printedFixedRatioReceivingPair D w z l
      let t := infraredScale D l / 2
      let X := (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t
      let Y := (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t
      (∀ ω i, ‖Y.slope ω i - X.slope ω i‖ ≤ A₁ * η * m) ∧
        ‖Y.quartic - X.quartic‖ ≤ Q₁ * η ^ 2 * m
    have ht : infraredScale D (j + 2 + n + 1) = infraredScale D (j + 2 + n) / 2 :=
      infraredScale_succ D _
    rw [ht] at hC hP
    let l := j + 2 + n
    let R := printedFixedRatioFoldedLineCut_sides D a w z fresh j l
    let N := printedFixedRatioTerminalMarks (printedFixedRatioReceivingPair D w z l)
      R.2.1 R.2.2 (printedFixedRatioFoldedLineCut_descendants D a w z fresh j n).2
    have hN' (i : _) : (N i).FiniteAt κ b (infraredScale D l / 2) :=
      (congrArg (fun t => (N i).FiniteAt κ b t) ht).mp (hN i)
    -- Keep the dependent families at their own observation index until the readout.
    have e (c : ℝ) : c * (radius (j + 1) ^ 2 * memory (3 / 4) (j + 2 + n) (j + 1)) = c * m :=
      by rw [hl]
    obtain ⟨_, _, hs, hq⟩ :=
      HQ η hη ((hε.trans (min_le_right _ _)).trans (min_le_right _ _)) a w z ha hw hz fresh j n
    rw [e (A₁ * η)] at hs
    rw [e (Q₁ * η ^ 2)] at hq
    obtain ⟨f⟩ := F
    have h : Raw (j + 2 + n) :=
      lineFibre_localReadout_sub_le (s := infraredScale D (j + 2 + n) / 2) f hκ hb (half_pos (div_pos D.dStar.property (by positivity)))
        (by positivity) (by positivity) hC hP hN' hs hq
    have h' : Raw (d + 1) := hl ▸ h
    obtain ⟨hX, hY⟩ := printedFixedRatioFoldedLineCut_sides_fastReadout D a w z fresh j d hlt
    dsimp only [Raw] at h'
    dsimp only at hX hY
    rw [hX, hY] at h'
    exact h'
  · apply enlarge (le_max_left A₀ A₁) (le_max_left Q₀ Q₁)
    obtain ⟨hX, hY, ⟨f⟩, κ, b, hκ, hb, hC, hP, hN⟩ :=
      HF η hη ((hε.trans (min_le_left _ _)).trans (min_le_left _ _)) a w z ha hw hz fresh j
    have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
    obtain ⟨_, _, _, _, hs, hq⟩ :=
      HP η hη ((hε.trans (min_le_right _ _)).trans (min_le_left _ _)) a w z ha hw hz fresh j 1 hOne
    have hm₀ : m = radius (j + 1) ^ 2 := by simp [m, memory]
    rw [hm₀]
    have h :=
      lineFibre_localReadout_sub_le (s := infraredScale D (j + 2)) f hκ hb (div_pos D.dStar.property (by positivity))
        (by positivity) (by positivity) hC hP hN hs hq
    dsimp only at h hX hY
    rw [hX, hY] at h
    exact h

/-- An adjacent line replacement, observed before the outgoing divisor,
keeps the squared birth radius and three-quarter memory in the scalar
and raw-quartic readouts of the full mixed trees. -/
theorem printedFixedRatioFoldedLineCut_rawReadout_sub_le (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ fresh j d : ℕ, j ≤ d →
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let S (cut : ℕ) := (printedFixedRatioFoldedLineCut D a w z fresh cut).rawReadout D ζ d
        let m := radius (j + 1) ^ 2 * memory (3 / 4) (d + 1) (j + 1)
        (∀ ω i, ‖(S (j + 2)).slope ω i - (S (j + 1)).slope ω i‖ ≤ A * η * m) ∧
          ‖(S (j + 2)).quartic - (S (j + 1)).quartic‖ ≤ Q * η ^ 2 * m := by
  obtain ⟨ε₀, A, Q, hε₀, hA, hQ, H⟩ := foldedLine_fastReadout_sub_le D
  obtain ⟨ε₁, hε₁, HS⟩ := printedFixedRatioFoldedLineCut_rawReadout_split D
  refine ⟨min ε₀ ε₁, A, Q, lt_min hε₀ hε₁, hA, hQ, ?_⟩
  intro η hη hε a w z ha hw hz fresh j d hj ζ S m
  let T (cut : ℕ) := printedFixedRatioFoldedLineCut D a w z fresh cut
  let B := ((T (j + 1)).fresh (d + 1)).localReadout (infraredScale D (d + 2))
  let F (cut : ℕ) := (T cut).fastReadout D ζ d
  have split (cut : ℕ) :
      jetFlowLocalEncode (S cut) = jetFlowLocalEncode B + jetFlowLocalEncode (F cut) :=
    HS η hη (hε.trans (min_le_right _ _)) a w z ha hw hz fresh cut d
  obtain ⟨hS, hQ⟩ := H η hη (hε.trans (min_le_left _ _)) a w z ha hw hz fresh j d hj
  constructor
  · intro ω i
    have eqSlope (cut : ℕ) : (S cut).slope ω i = B.slope ω i + (F cut).slope ω i :=
      congrArg (fun x : JetFlowLocalVector => x.2.1 ω i) (split cut)
    rw [eqSlope, eqSlope, add_sub_add_left_eq_sub]
    exact hS ω i
  · have eqQuartic (cut : ℕ) : (S cut).quartic = B.quartic + (F cut).quartic :=
      congrArg (fun x : JetFlowLocalVector => x.2.2) (split cut)
    rw [eqQuartic, eqQuartic, add_sub_add_left_eq_sub]
    exact hQ

end TiltedIsing.Impl.Reference.GMT17Printed
