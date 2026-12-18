-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSharedReserve
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedMemory
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import Mathlib.Tactic

/-! # Signed inherited carry seeds at the common receiving reserve -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual shell-`k` pairing of the printed receiving history. -/
@[expose] noncomputable def printedFixedRatioReceivingPair
    (D : InfraredShellData) (w z : ℕ → ℝ) (k : ℕ) :
    JetKernelOneStepPairingData chartCellFermi :=
  (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory
    (fun i : Fin (k + 1) => (w i, z i)))

/-- The ordered contraction input at the positive shell `j+1`. -/
@[expose] noncomputable def printedFixedRatioInput
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) : KernelRoots chartCellFermi :=
  (printedPreparedReceivingRoots D a w z j).insert
    (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))

/-- Each inherited carry is born on the actual fast address of the previous
shell and uses that address's normalized collapsed quartic. -/
@[expose] noncomputable def printedFixedRatioInheritedSeed
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    Σ I : Type, I → JetKernel chartCellFermi :=
  let U := printedFixedRatioInput D a w z j
  let O := U.contract (printedFixedRatioReceivingPair D w z (j + 1))
  ⟨PrintedFastIx U.Ix, fun i =>
    preparedParentInheritedQuarticMark D (j + 2) ((O.term (.inr i)).normalize (1 + (z (j + 2) : ℂ)))⟩

/-- The signed seed is the change from the centered quartic subtraction
with the printed quadratic correction to the complete printed preparation.
Both preparations use exactly the same fast child. -/
theorem printedFixedRatioInheritedSeed_add
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    let U := printedFixedRatioInput D a w z j
    let O := U.contract (printedFixedRatioReceivingPair D w z (j + 1))
    let R := printedPreparedReceivingRoots D a w z (j + 1)
    let M := printedFixedRatioInheritedSeed D a w z j
    ∀ i : PrintedFastIx U.Ix,
      let K := (O.term (.inr i)).normalize (1 + (z (j + 2) : ℂ))
      R.term (.inr i) = (((chartTwoStartUnitCandidate D).rem (j + 2) K).add
        (printedPreparedQuadraticCorrection D (j + 2) K)).add (M.2 i) := by
  intro U O R M i K
  change printedPreparedReceivingRepresentative D (j + 2) K = _
  unfold printedPreparedReceivingRepresentative
  apply JetKernel.ext_value
  funext n α x
  have hM : M.2 i = preparedParentInheritedQuarticMark D (j + 2) K := rfl
  simp only [JetKernel.add, hM]
  ac_rfl

/-- At any common receiving reserve, a negative inherited carry has joined
mass proportional to the radius at its own birth, with zero mass above
degree four. Both budgets refer to the actual normalized fast addresses. -/
theorem printedFixedRatioInheritedSeed_bound
    (D : InfraredShellData) :
    ∃ cap A : ℝ, 0 < cap ∧ 0 < A ∧
      ∀ {κ b c₁ cΓ x : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b → 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
      ∀ (a : ℝ) (w z : ℕ → ℝ) (j : ℕ),
        let l := j + 1
        let g := printedFixedRatioReceivingPair D w z l
        let s := infraredScale D l
        let R := printedFixedRatioInput D a w z j
        let ζ : ℂ := 1 + (z (j + 2) : ℂ)
        JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        |z (j + 2)| ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x →
        let M := printedFixedRatioInheritedSeed D a w z j
        let t := infraredScale D (j + 2)
        let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
        (∀ i, (M.2 i).IsIrrelevant) ∧
          (∑' i, wickJoinedNormAt (M.2 i) κ b t) ≤ ENNReal.ofReal ((A * (L + 2)) * x * radius (j + 2)) ∧
          (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b t) = 0 := by
  obtain ⟨cap, A, hcap, hA, H⟩ := inheritedQuarticMark_joinedMass_of_rawMass
  refine ⟨cap, A, hcap, hA, ?_⟩
  intro κ b c₁ cΓ x hκ hk hb hx hsmall a w z j l g s R ζ S hz hreserve hR M t L
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz
  have hne : ζ ≠ 0 := by
    intro he
    rw [he] at hζ
    norm_num at hζ
  let O := R.contract g
  let K (i : PrintedFastIx R.Ix) := (O.term (.inr i)).normalize ζ
  have hK : (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal ((L + 2) * x) :=
    normalizedFast_receivingNorm_le D l R g S hκ.le (zero_lt_one.trans_le hb)
      ζ hne hζ hreserve hx hsmall hR
  refine ⟨fun i => @JetKernel.trim_isIrrelevant chartCellSampler _ _ D (j + 2), ?_, ?_⟩
  · have h := H hκ.le hk D (j + 2) (by omega) b hb K (hK.trans_lt ENNReal.ofReal_lt_top)
    refine h.trans ((mul_le_mul_right hK _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by unfold radius; positivity)]
    congr 1
    ring
  · have hzero (i : M.1) : chartHigherDegree (M.2 i) = JetKernel.zero chartCellFermi := by
      apply JetKernel.ext_value
      funext n α x
      change PrintedFastIx R.Ix at i
      change (if 4 < n then (preparedParentInheritedQuarticMark D (j + 2) (K i)).value n α x else 0) = 0
      by_cases hn : 4 < n
      · rw [ite_eq_left hn, inheritedQuarticMark_zero_of_four_lt D (j + 2) (K i) n hn α x]
      · exact ite_eq_right hn
    simp only [hzero]
    simp [wickJoinedNormAt, JetKernel.zero]

end TiltedIsing.Impl.Reference.GMT17Printed
