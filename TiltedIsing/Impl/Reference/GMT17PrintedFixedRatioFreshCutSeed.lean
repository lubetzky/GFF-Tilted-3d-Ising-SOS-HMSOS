-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCut
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshBirth
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import Mathlib.Tactic

/-! # Birth of the fresh carry on the mixed fixed-ratio schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The aligned sibling kernels for the cut that changes the fresh
quartic at shell `j+1`. -/
@[expose] noncomputable def printedFixedRatioFreshCutSides
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j l : ℕ) :
    Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi) :=
  let C := printedFixedRatioFreshCut D a w z (j + 2)
  let P := printedFixedRatioFreshCut D a w z (j + 1)
  C.sides P rfl (fun k => 1 + (z k : ℂ)) l

/-- The single fresh insertion on the original input addresses. -/
@[expose] noncomputable def printedFixedRatioFreshCutMark
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    (printedFixedRatioFreshCutSides D a w z j (j + 1)).1 → JetKernel chartCellFermi := by
  classical
  exact preparedParentSingleCarryMark D (j + 1) (.inl ()) (w (j + 1))

/-- The mark is born by the signed unary or ordered branching
contraction at shell `j+1`, followed by its receiving preparation.
The all-slow fresh quartic does not enter the inherited family. -/
@[expose] noncomputable def printedFixedRatioFreshCutSeed
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    Σ J : Type, J → JetKernel chartCellFermi :=
  let R := printedFixedRatioFreshCutSides D a w z j (j + 1)
  let M := printedFixedRatioFreshCutMark D a w z j
  let g := printedFixedRatioReceivingPair D w z (j + 1)
  let ζ : ℂ := 1 + (z (j + 2) : ℂ)
  ⟨(JetKernelOneStepCanonicalSelfIndex × R.1) ⊕ SingleMarkBranchIx R.1 R.1,
    fun i => printedPreparedReceivingRepresentative D (j + 2)
      (Sum.elim (fun a => (JetKernel.oneStepCanonicalSelf g a.1 (M a.2)).normalize ζ)
        (preparedParentMixedBranchTerm g R.2.1 R.2.2 M ζ) i)⟩

/-- The two ordinary inputs on an aligned occurrence index have
the sum of the two input masses. -/
theorem printedFixedRatioFreshCutSides_joinedMass_le
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j d : ℕ) (κ b x : ℝ)
    (H : ∀ cut,
      let S := printedFixedRatioFreshCut D a w z cut
      let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
      (∑' i, wickJoinedNormAt ((S.input ζ d).term i) κ b (infraredScale D (d + 1))) ≤ ENNReal.ofReal x)
    (hx : 0 ≤ x) :
    let R := printedFixedRatioFreshCutSides D a w z j (d + 1)
    ((∑' i, wickJoinedNormAt (R.2.1 i) κ b (infraredScale D (d + 1))) +
      (∑' i, wickJoinedNormAt (R.2.2 i) κ b (infraredScale D (d + 1)))) ≤ ENNReal.ofReal (2 * x) := by
  let C := printedFixedRatioFreshCut D a w z (j + 2)
  let P := printedFixedRatioFreshCut D a w z (j + 1)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  rw [show 2 * x = x + x by ring, ENNReal.ofReal_add hx hx]
  exact (schedule_sides_mass (S := C) (T := P) rfl ζ (d + 1) κ b _).trans_le
    (add_le_add (by simpa only [Nat.succ_sub_one] using H (j + 2))
      (by simpa only [Nat.succ_sub_one] using H (j + 1)))

/-- At the cut's actual input, the mark has one power of the birth
radius, with all of its mass in degree four. -/
theorem printedFixedRatioFreshCutMark_joinedMass :
    ∃ cap A : ℝ, 0 < cap ∧ 0 < A ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) {κ b η : ℝ},
        0 ≤ κ → κ ≤ cap → 1 ≤ b → |w (j + 1)| ≤ η →
        let M := printedFixedRatioFreshCutMark D a w z j
        let s := infraredScale D (j + 1)
        (∑' i, wickJoinedNormAt (M i) κ b s) ≤ ENNReal.ofReal (A * b ^ 4 * η * radius (j + 1)) ∧
          (∑' i, wickJoinedNormAt (chartHigherDegree (M i)) κ b s) ≤ 0 := by
  obtain ⟨A, cap, hA, hcap, H⟩ := preparedParentCarryKernel_receiving_bound
  refine ⟨cap, A, hcap, hA, ?_⟩
  intro D a w z j κ b η hκ hk hb hw M s
  classical
  let l := j + 1
  let R := printedFixedRatioFreshCutSides D a w z j l
  let i₀ : R.1 := .inl ()
  have hw' : ‖(w l : ℂ)‖ ≤ η := by simpa only [l, Complex.norm_real, Real.norm_eq_abs] using hw
  have hR : 0 < radius l := innerDefect_radius_pos l
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hK : (preparedParentCarryKernel (chartCellSamplingRadius D l) (w l)).normAt κ b s ≤
      ENNReal.ofReal (A * b ^ 4 * η * radius l) := by
    have h := H D l l (Nat.succ_pos _) le_rfl b (w l)
    rw [div_self hR.ne', mul_one] at h
    refine (JetKernel.normAt_le_of_spatialWeight_le _ hs hk).trans
      (h.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by positivity)) hR.le
  simpa only [ENNReal.ofReal_zero] using
    freshCarry_joinedMark_le D l R.1 i₀ (w l) M
      (by
        dsimp only [M, printedFixedRatioFreshCutMark, preparedParentSingleCarryMark, i₀]
        split
        · rfl
        · rename_i h
          exact (h rfl).elim)
      (fun i hi => by
        change i ≠ (Sum.inl () : R.1) at hi
        change (if i = (Sum.inl () : R.1) then _ else _) = _
        exact if_neg hi) hK

/-- The fast receiving seed on the actual mixed cuts. The unary term
uses the one marked quartic and contributes only to the full mass.
The high-degree mass has the extra ordinary activity from branching. -/
theorem printedFixedRatioFreshCutSeed_joinedMass_of_sides (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ B : ℝ, 0 < B ∧
      ∀ (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) {b c₁ cΓ x m : ℝ},
        let l := j + 1
        let s := infraredScale D l
        let t := infraredScale D (l + 1)
        let ζ : ℂ := 1 + (z (l + 1) : ℂ)
        let R := printedFixedRatioFreshCutSides D a w z j l
        let M := printedFixedRatioFreshCutMark D a w z j
        let seed := printedFixedRatioFreshCutSeed D a w z j
        let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
        JetKernelTreeShellControl (printedFixedRatioReceivingPair D w z l)
          (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        1 ≤ b → ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
        ((∑' i, wickJoinedNormAt (R.2.1 i) κ b s) + (∑' i, wickJoinedNormAt (R.2.2 i) κ b s)) ≤
          ENNReal.ofReal x →
        (∑' i, wickJoinedNormAt (M i) κ b s) ≤ ENNReal.ofReal m →
        (∑' i, wickJoinedNormAt (chartHigherDegree (M i)) κ b s) ≤ 0 →
        (∀ i, (seed.2 i).IsIrrelevant) ∧
          (∑' i, wickJoinedNormAt (seed.2 i) κ b t) ≤
            ENNReal.ofReal (B * ((L + 2 * (c₁ / cΓ) * x) * m)) ∧
          (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b t) ≤
            ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
  obtain ⟨cap, hcap, HP⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨B, hB, HP⟩ := HP κ hκ hk
  refine ⟨B, hB, ?_⟩
  intro a w z j b c₁ cΓ x m l s t ζ R M seed L G hb hz hres hx hm hsmall hSide hM hHigh
  have hne : ζ ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hL : 0 ≤ L := by
    have H := jetKernelOneStep_le_self_constant 0
    norm_num at H
    dsimp only [L]
    positivity
  have hLam : 0 ≤ c₁ / cΓ := div_nonneg G.line_pos.le G.gram_pos.le
  let g := printedFixedRatioReceivingPair D w z l
  let fast : seed.1 → JetKernel chartCellFermi :=
    Sum.elim (fun a => (JetKernel.oneStepCanonicalSelf g a.1 (M a.2)).normalize ζ)
      (preparedParentMixedBranchTerm g R.2.1 R.2.2 M ζ)
  have hfast : (∑' i, (wickJoinedReweight (fast i) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal ((L + 2 * (c₁ / cΓ) * x) * m) := by
    change (∑' i : (JetKernelOneStepCanonicalSelfIndex × R.1) ⊕ SingleMarkBranchIx R.1 R.1, _) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    refine (add_le_add
      (mixedMark_self_joinedPretrim_le G hκ.le (zero_lt_one.trans_le hb) ζ hz hres M hM)
      (preparedParentMixedBranch_joinedPretrim_le G hκ.le (zero_lt_one.trans_le hb)
        ζ hne hres R.2.1 R.2.2 M hx hm hsmall hSide hM)).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hL hm)
      (by positivity : 0 ≤ 2 * (c₁ / cΓ) * x * m)]
    congr 1
    ring
  obtain ⟨hI, hmass⟩ := mixedMark_fast_receiving_le D l hB.le fast
    (fun K hN => ⟨(HP b hb l K hN).1, (HP b hb l K hN).2.1⟩) hfast
  have hhigh := printedPreparedMixedMark_high_receivingStep D l G hκ.le hb ζ hz hres R.2.1 R.2.2 M
    hx hm (le_refl 0) hsmall hSide hM (le_trans hHigh (by rw [ENNReal.ofReal_zero]))
  change (∑' i : R.1 ⊕ seed.1, wickJoinedNormAt
    (chartHigherDegree (Sum.elim (fun i => (M i).normalize ζ)
      (fun i => printedPreparedReceivingRepresentative D (l + 1) (fast i)) i)) κ b t) ≤ _ at hhigh
  rw [mul_zero, zero_add, ENNReal.summable.tsum_sum ENNReal.summable] at hhigh
  exact ⟨hI, hmass, le_add_self.trans hhigh⟩

end TiltedIsing.Impl.Reference.GMT17Printed
