-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionBirth
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedMemory
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
import Mathlib.Tactic

/-! # Signed projection descendants on the actual ordered suffix -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The aligned inputs to the two adjacent projection cuts. -/
@[expose] noncomputable def printedFixedRatioFoldedProjectionCut_sides
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j l : ℕ) :
    Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi) :=
  let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
  let T := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 3)
  S.sides T rfl (fun k => 1 + (z k : ℂ)) l

/-- Propagate the projection mark with the actual left and right
families. Every later receiver uses the shared sine preparation. -/
@[expose] noncomputable def printedFixedRatioFoldedProjectionCut_descendants
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j n : ℕ) :
    Σ J : Type, J → JetKernel chartCellFermi :=
  let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
  printedPreparedMixedMarkSuffix D (j + 2)
    (printedFixedRatioFoldedProjectionCut_sides D a w z carry fresh line j)
    S.pair (fun l => 1 + (z (l + 1) : ℂ))
    (printedFixedRatioFoldedProjectionCut_seed D a w z carry fresh line j) n

/-- The signed terminal projection marks group to the difference of
the actual cuts, retaining every original addressed fast contraction. -/
theorem printedFixedRatioFoldedProjectionCut_terminalFibre_of_finiteAt (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j n : ℕ) {κ b c₁ cΓ : ℝ},
      0 < κ → κ ≤ cap → 0 < b →
      let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
      let T := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 3)
      let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
      let R := printedFixedRatioFoldedProjectionCut_sides D a w z carry fresh line j
      let M := printedFixedRatioFoldedProjectionCut_descendants D a w z carry fresh line j
      let g := S.pair
      (∀ k, ‖ζ k - 1‖ ≤ 1 / 96) →
      (∀ u : ℂ, ‖u - 1‖ ≤ 1 / 96 →
        (2 * ‖u‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) →
      (∀ d ≤ n, let l := j + 2 + d
        Nonempty (JetKernelTreeShellControl (g l) κ (infraredScale D l) c₁ cΓ) ∧
        (∀ i, ((R l).2.1 i).FiniteAt κ b (infraredScale D l) ∧
          ((R l).2.2 i).FiniteAt κ b (infraredScale D l)) ∧
        (∀ i, ((M d).2 i).FiniteAt κ b (infraredScale D l))) →
      let l := j + 2 + n
      Nonempty (PrintedFixedRatioSignedFibre (printedFixedRatioTerminalFast (g l) (R l).2.1)
        (printedFixedRatioTerminalFast (g l) (R l).2.2)
        (printedFixedRatioTerminalMarks (g l) (R l).2.1 (R l).2.2 (M n).2)) := by
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioSchedule.inherit_fibreSum_succ_of_finiteAt
  refine ⟨q, hq, ?_⟩
  intro a w z carry fresh line j n κ b c₁ cΓ hκ hk hb S T ζ R M g hζ hres H
  have hIx : S.seed.Ix = T.seed.Ix := rfl
  let Q (l : ℕ) : JetKernelTreeNormParameters :=
    ⟨κ, b, infraredScale D l, hb, div_pos D.dStar.property (by positivity)⟩
  have hFibre (d : ℕ) (hd : d ≤ n) :
      Nonempty (PrintedFixedRatioSignedFibre (S.inherit ζ (j + 1 + d)).term
        ((T.inherit ζ (j + 1 + d)).term ∘ Equiv.cast (S.inherit_index_eq T hIx ζ (j + 1 + d)))
        (M d).2) := by
    induction d with
    | zero => exact printedFixedRatioFoldedProjectionCut_seedFibre D a w z carry fresh line j
    | succ d ih =>
      let t := j + 1 + d
      have hl : j + 2 + d = t + 1 := by dsimp only [t]; omega
      obtain ⟨⟨G⟩, hSide, hMark⟩ := H d (by omega)
      rw [hl] at G hSide hMark
      have hP (cut : ℕ) (hc : cut ≤ t + 2) :
          (printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut).prepare (t + 2) =
            printedPreparedReceivingRepresentative D (t + 2) := by
        funext K
        exact ite_eq_right (Nat.not_lt_of_ge hc)
      have h := HQ D S T hIx ζ t (Q (t + 1)) rfl hκ hk G (hζ _) (hres _ (hζ _)) rfl rfl rfl
        (hP (j + 2) (by dsimp only [t]; omega)) (hP (j + 3) (by dsimp only [t]; omega))
        (M d) hSide hMark (ih (by omega))
      let nextAt (l : ℕ) : Σ I : Type, I → JetKernel chartCellFermi :=
        let A := R l
        let F := M d
        let prep := printedPreparedReceivingRepresentative D (l + 1)
        ⟨F.1 ⊕ (JetKernelOneStepCanonicalSelfIndex × F.1) ⊕ SingleMarkBranchIx A.1 F.1,
          Sum.elim (fun m => (F.2 m).normalize (ζ (l + 1)))
            (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf (g l) p.1 (F.2 p.2)).normalize (ζ (l + 1))))
              (fun p => prep (preparedParentMixedBranchTerm (g l) A.2.1 A.2.2 F.2 (ζ (l + 1)) p)))⟩
      have hNext : M (d + 1) = nextAt (t + 1) := by
        refine (show M (d + 1) = nextAt (j + 2 + d) from ?_).trans (congrArg nextAt hl)
        change (⟨_, _⟩ : Σ I : Type, I → JetKernel chartCellFermi) = ⟨_, _⟩
        congr 1
        funext i
        rcases i with i | (p | p) <;> rfl
      change Nonempty (PrintedFixedRatioSignedFibre _ _ (M (d + 1)).2)
      rw [hNext]
      exact h
  let t := j + 1 + n
  have hl : j + 2 + n = t + 1 := by dsimp only [t]; omega
  obtain ⟨⟨G⟩, hSide, hMark⟩ := H n le_rfl
  obtain ⟨F⟩ := hFibre n le_rfl
  rw [hl] at G hSide hMark ⊢
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  exact S.terminalFibre_of_finiteAt T hIx ζ t (Q (t + 1)) hκ.le G
    (hres 1 hOne) rfl (M n) F hSide hMark

end TiltedIsing.Impl.Reference.GMT17Printed
