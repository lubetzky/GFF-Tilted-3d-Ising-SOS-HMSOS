-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshBirthFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshSuffix
import Mathlib.Tactic

/-! # Signed fresh-carry descendants on the two actual schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The terminal fast contractions on the actual two cuts differ by
the signed fresh-carry descendants. Finiteness is required on the
actual families at each shell through observation. -/
theorem printedFixedRatioFreshCut_terminalFibre_of_finiteAt (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (a : ℝ) (w z : ℕ → ℝ) (j n : ℕ) {κ b c₁ cΓ : ℝ},
      0 < κ → κ ≤ cap → 0 < b →
      let C := printedFixedRatioFreshCut D a w z (j + 2)
      let P := printedFixedRatioFreshCut D a w z (j + 1)
      let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
      let R := printedFixedRatioFreshCutSides D a w z j
      let M := printedFixedRatioFreshCutDescendants D a w z j
      let g := printedFixedRatioReceivingPair D w z
      (∀ l, ‖ζ l - 1‖ ≤ 1 / 96) →
      (∀ u : ℂ, ‖u - 1‖ ≤ 1 / 96 →
        (2 * ‖u‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) →
      (∀ d ≤ n, let l := j + 1 + d
        Nonempty (JetKernelTreeShellControl (g l) κ (infraredScale D l) c₁ cΓ) ∧
        (∀ i, ((R l).2.1 i).FiniteAt κ b (infraredScale D l) ∧
          ((R l).2.2 i).FiniteAt κ b (infraredScale D l)) ∧
        (∀ i, ((M d).2 i).FiniteAt κ b (infraredScale D l))) →
      let l := j + 1 + n
      Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast (g l) (R l).2.1)
        (printedFixedRatioTerminalFast (g l) (R l).2.2)
        (printedFixedRatioTerminalMarks (g l) (R l).2.1 (R l).2.2 (M n).2)) := by
  obtain ⟨p, hp, HP⟩ := printedFixedRatioFreshCutSeed_fibre_of_finiteAt
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioSchedule.inherit_fibreSum_succ_of_finiteAt
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro a w z j n κ b c₁ cΓ hκ hk hb C P ζ R M g hζ hres H
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  let Q (l : ℕ) : JetKernelTreeNormParameters :=
    ⟨κ, b, infraredScale D l, hb, div_pos D.dStar.property (by positivity)⟩
  have hFresh (d : ℕ) (hd : j + 2 ≤ d + 1) : C.fresh (d + 1) = P.fresh (d + 1) := by
    have h' : j + 1 ≤ d + 1 := by omega
    simp only [C, P, printedFixedRatioFreshCut,
      ite_eq_right (Nat.not_lt_of_ge hd), ite_eq_right (Nat.not_lt_of_ge h')]
  have hFibre (d : ℕ) (hd : d + 1 ≤ n) :
      Nonempty (PrintedFixedRatioSignedFibre (C.inherit ζ (j + 1 + d)).term
        ((P.inherit ζ (j + 1 + d)).term ∘ Equiv.cast (C.inherit_index_eq P rfl ζ (j + 1 + d)))
        (M (d + 1)).2) := by
    induction d with
    | zero =>
      obtain ⟨⟨S⟩, hSide, _⟩ := H 0 (by omega)
      exact HP D a w z j (Q (j + 1)) rfl hκ (hk.trans (min_le_left _ _)) S (hζ _) (hres _ (hζ _)) hSide
    | succ d ih =>
      let t := j + 1 + d
      have hl : j + 1 + (d + 1) = t + 1 := by dsimp only [t]; omega
      obtain ⟨⟨S⟩, hSide, hMark⟩ := H (d + 1) (by omega)
      rw [hl] at S hSide hMark
      have h := HQ D C P rfl ζ t (Q (t + 1)) rfl hκ (hk.trans (min_le_right _ _)) S
        (hζ _) (hres _ (hζ _)) (hFresh t (by dsimp only [t]; omega))
        rfl rfl rfl rfl (M (d + 1)) hSide hMark (ih (by omega))
      let nextAt (l : ℕ) : Σ I : Type, I → JetKernel chartCellFermi :=
        let A := R l
        let F := M (d + 1)
        let prep := printedPreparedReceivingRepresentative D (l + 1)
        ⟨F.1 ⊕ (JetKernelOneStepCanonicalSelfIndex × F.1) ⊕ SingleMarkBranchIx A.1 F.1,
          Sum.elim (fun m => (F.2 m).normalize (ζ (l + 1)))
            (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf (g l) p.1 (F.2 p.2)).normalize (ζ (l + 1))))
              (fun p => prep (preparedParentMixedBranchTerm (g l) A.2.1 A.2.2 F.2 (ζ (l + 1)) p)))⟩
      have hNext : M (d + 1 + 1) = nextAt (t + 1) := by
        have hL : j + 2 + d = t + 1 := by dsimp only [t]; omega
        refine (show M (d + 1 + 1) = nextAt (j + 2 + d) from ?_).trans (congrArg nextAt hL)
        change (⟨_, _⟩ : Σ I : Type, I → JetKernel chartCellFermi) = ⟨_, _⟩
        congr 1
        funext i
        rcases i with i | (p | p) <;> rfl
      rw [hl]
      change Nonempty (PrintedFixedRatioSignedFibre _ _ (M (d + 1 + 1)).2)
      rw [hNext]
      exact h
  obtain ⟨⟨S⟩, hSide, hM⟩ := H n le_rfl
  cases n with
  | zero =>
    let Y := JetKernelFiniteInputSpace chartCellFermi (jetKernelHalfNormParameters (Q (j + 1)))
    let A : Y →+ JetKernel chartCellFermi := ⟨⟨fun v => v.val, rfl⟩, fun _ _ => rfl⟩
    exact printedFixedRatioFast_fibre_of_pointwise_difference (Q (j + 1)) hκ.le S 1 hOne (hres 1 hOne)
      (R (j + 1)).2.1 (R (j + 1)).2.2 (M 0).2 hSide
      (printedFixedRatioFreshCutMark_eq_sub D a w z j) id A (fun _ => rfl)
  | succ d =>
    let t := j + 1 + d
    have hl : j + 1 + (d + 1) = t + 1 := by dsimp only [t]; omega
    rw [hl] at S hSide hM ⊢
    obtain ⟨F⟩ := hFibre d le_rfl
    exact C.terminalFibre_of_finiteAt P rfl ζ t (Q (t + 1)) hκ.le S (hres 1 hOne)
      (hFresh t (by dsimp only [t]; omega)) (M (d + 1)) F hSide hM

end TiltedIsing.Impl.Reference.GMT17Printed
