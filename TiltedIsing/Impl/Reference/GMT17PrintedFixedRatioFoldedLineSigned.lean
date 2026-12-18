-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineFiniteness
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSuffixFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import Mathlib.Tactic

/-! # Signed terminal line marks with absolute kernel majorants -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- At every observation strictly after the line birth, the signed
terminal fibre relates the actual adjacent cuts. The two ordinary sums
and each marked kernel have finite norm at one common reserve. -/
theorem printedFixedRatioFoldedLineCut_terminalFibre (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (fresh j n : ℕ),
        let l := j + 2 + n
        let R := printedFixedRatioFoldedLineCut_sides D a w z fresh j l
        let M := printedFixedRatioFoldedLineCut_descendants D a w z fresh j n
        let g := printedFixedRatioReceivingPair D w z l
        let C := printedFixedRatioTerminalFast g R.2.1
        let P := printedFixedRatioTerminalFast g R.2.2
        let N := printedFixedRatioTerminalMarks g R.2.1 R.2.2 M.2
        Nonempty (PrintedFixedRatioSignedFibre C P N) ∧
          ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
            (∑' i, (C i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
            (∑' i, (P i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
            ∀ i, (N i).FiniteAt κ b (infraredScale D (l + 1)) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFoldedLineCut_finiteData D
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioFoldedLineCut_suffixMass D
  obtain ⟨v, hv, HF⟩ := printedFixedRatioFoldedLineCut_terminalFibre_of_finiteAt D
  let κ := min p (min q v)
  have hκ : 0 < κ := lt_min hp (lt_min hq hv)
  have hk := (min_le_right p (min q v))
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (min_le_left _ _)
  obtain ⟨bQ, _, HQ⟩ := HQ κ hκ (hk.trans (min_le_left _ _))
  let b := max bP bQ
  have hb : 1 ≤ b := hbP.trans (le_max_left _ _)
  have hbPos : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨A, ε₁, hA, hε₁, hRes, HP⟩ := HP b (le_max_left _ _)
  obtain ⟨B, _, _, _, ε₂, hB, _, _, _, hε₂, HQ⟩ := HQ b (le_max_right _ _)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro η hη hε a w z ha hw hz fresh j n l R M g C P N
  let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
  let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let U := S.input ζ j
  let sides := printedFixedRatioFoldedLineCut_sides D a w z fresh j
  let marks := printedFixedRatioFoldedLineCut_descendants D a w z fresh j
  let line := printedFixedRatioReceivingPair D w z
  have hGuard (k : ℕ) : ‖ζ k - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz k
  obtain ⟨hSmall, HP⟩ := HP η hη (hε.trans (min_le_left _ _)) a w z ha hw hz
  have hMass := HQ η hη (hε.trans (min_le_right _ _)) a w z ha hw hz fresh j
  have hBirth (i : PrintedFastIx U.Ix) :
      (printedFixedRatioLineRaw U (S.pair (j + 1)) (ζ (j + 2)) i).FiniteAt κ b
          (infraredScale D (j + 2)) ∧
      (printedFixedRatioLineRaw U (T.pair (j + 1)) (ζ (j + 2)) i).FiniteAt κ b
          (infraredScale D (j + 2)) := by
    have hS := (HP fresh (j + 1) j).2.2.2 (ζ (j + 2)) (hGuard _)
    have hT := (HP fresh (j + 2) j).2.2.2 (ζ (j + 2)) (hGuard _)
    have hU : U = T.input ζ j := (printedFixedRatioFoldedLineCut_birth D a w z fresh j).1
    let Normalized (V : KernelRoots chartCellFermi) :=
      (∑' i, (printedFixedRatioLineRaw V (T.pair (j + 1)) (ζ (j + 2)) i).normAt κ b
        (infraredScale D (j + 2))) < ⊤
    have hNT : Normalized (T.input ζ j) := hT
    have hNU : Normalized U := hU ▸ hNT
    exact ⟨(ENNReal.le_tsum i).trans_lt hS, (ENNReal.le_tsum i).trans_lt hNU⟩
  have hSide (d : ℕ) :
      let t := j + 2 + d
      let s := infraredScale D t
      let X := sides t
      Nonempty (JetKernelTreeShellControl (line t) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        ((∑' i, wickJoinedNormAt (X.2.1 i) κ b s) +
          (∑' i, wickJoinedNormAt (X.2.2 i) κ b s)) ≤ ENNReal.ofReal (2 * A * η) := by
    intro t s X
    let d' := j + 1 + d
    have ht : d' + 1 = t := by dsimp only [d', t]; omega
    have ht' : j + 2 ≤ d' + 1 := by dsimp only [d']; omega
    have hPair : T.pair (d' + 1) = line (d' + 1) :=
      printedFixedRatioFoldedLineCut_pair_eq_of_le D a w z fresh (j + 2) _ ht'
    obtain ⟨_, hG, hP, _⟩ := HP fresh (j + 2) d'
    change Nonempty (JetKernelTreeShellControl (T.pair (d' + 1))
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (d' + 1)) c₁ cΓ) at hG
    rw [hPair, ht] at hG
    refine ⟨hG, ?_⟩
    change ((∑' i, wickJoinedNormAt ((S.sides T rfl ζ t).2.1 i) κ b s) +
      (∑' i, wickJoinedNormAt ((S.sides T rfl ζ t).2.2 i) κ b s)) ≤ _
    have hIx : S.seed.Ix = T.seed.Ix := rfl
    rw [schedule_sides_mass (S := S) (T := T) hIx ζ t κ b s, ← ht, Nat.succ_sub_one]
    have hAdd := add_le_add (HP fresh (j + 1) d').2.2.1 hP
    rw [← ENNReal.ofReal_add (mul_nonneg hA.le hη) (mul_nonneg hA.le hη),
      show A * η + A * η = 2 * A * η by ring] at hAdd
    simpa only [s, ← ht] using hAdd
  have hRate : κ ≤ κ * Real.sqrt (Real.sqrt 2) := le_mul_of_one_le_right hκ.le
    (Real.le_sqrt_of_sq_le (by simpa only [one_pow] using (Real.le_sqrt_of_sq_le (by norm_num) : 1 ≤ Real.sqrt 2)))
  have hNext (d : ℕ) :
      let t := j + 2 + d
      let s := infraredScale D t
      let X := sides t
      Nonempty (JetKernelTreeShellControl (line t) κ s c₁ cΓ) ∧
        (∀ i, (X.2.1 i).FiniteAt κ b s ∧ (X.2.2 i).FiniteAt κ b s) ∧
        ∀ i, ((marks d).2 i).FiniteAt κ b s := by
    intro t s X
    obtain ⟨⟨G⟩, hX⟩ := hSide d
    have hX' := hX.trans_lt ENNReal.ofReal_lt_top
    have hM' := (hMass d).1.trans_lt ENNReal.ofReal_lt_top
    let finite (I : Type) (K : I → JetKernel chartCellFermi)
        (hK : (∑' i, wickJoinedNormAt (K i) κ b s) < ⊤) (i : I) : (K i).FiniteAt κ b s :=
      ((wickNormAt_le_joinedNormAt (K i) κ b s hκ.le G.scale_pos.le).trans
        (ENNReal.le_tsum (f := fun i => wickJoinedNormAt (K i) κ b s) i)).trans_lt hK
    exact ⟨⟨G.lowerRate hκ.le hRate⟩,
      fun i => ⟨finite _ X.2.1 (le_self_add.trans_lt hX') i,
        finite _ X.2.2 (le_add_self.trans_lt hX') i⟩,
      finite _ (marks d).2 hM'⟩
  have hF := HF a w z fresh j n hκ (hk.trans (min_le_right _ _)) hbPos
    hGuard hRes hBirth (fun d _ => hNext d)
  obtain ⟨⟨G⟩, hSideN⟩ := hSide n
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hResOne := hRes 1 hOne
  rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at hResOne
  let m := radius (j + 1) ^ 2 * memory (3 / 4) l (j + 1)
  have hm : 0 ≤ m := by dsimp only [m, memory]; positivity
  have hNorm := printedFixedRatioTerminal_norm_finiteness_of_joined D l G hκ.le hbPos hResOne
    R.2.1 R.2.2 M.2 (by positivity : 0 ≤ 2 * A * η) (mul_nonneg (mul_nonneg hB.le hη) hm)
    hSmall hSideN (hMass n).1
  exact ⟨hF, κ, b, hκ, hb, hNorm⟩

end TiltedIsing.Impl.Reference.GMT17Printed
