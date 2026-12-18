-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSchedule
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSharedReserve
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # Ordinary receiving mass when the inherited carry is switched by shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Select the printed or centered quartic subtraction after the same
raw contraction, while keeping the printed quadratic correction. -/
@[expose] noncomputable def printedFixedRatioCarryMaskPrepare
    (D : InfraredShellData) (keep : ℕ → Bool) (l : ℕ) (K : JetKernel chartCellFermi) :
    JetKernel chartCellFermi :=
  if keep l then printedPreparedReceivingRepresentative D l K
    else ((chartTwoStartUnitCandidate D).rem l K).add (printedPreparedQuadraticCorrection D l K)

/-- Switch the inherited carry only after shell one. The shell-one seed,
the incoming lines and the prescribed fresh quartics are the actual
printed families throughout. -/
@[expose] noncomputable def printedFixedRatioCarryMaskRoots
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (keep : ℕ → Bool) :
    ℕ → KernelRoots chartCellFermi :=
  printedPreparedInheritedRoots D w z (printedPreparedShellOneSeed D a (z 1))
    (printedFixedRatioCarryMaskPrepare D keep)

private noncomputable def carryMaskCorrect
    (D : InfraredShellData) (keep : ℕ → Bool) (l : ℕ) (K : JetKernel chartCellFermi) :
    JetKernel chartCellFermi :=
  if keep l then printedPreparedQuadraticCorrection D l K
    else (printedPreparedQuadraticCorrection D l K).add ((preparedParentInheritedQuarticMark D l K).smul (-1))

private theorem carryMaskPrepare_eq
    (D : InfraredShellData) (keep : ℕ → Bool) (l : ℕ) (K : JetKernel chartCellFermi) :
    (((chartTwoStartUnitCandidate D).rem l K).add (preparedParentInheritedQuarticMark D l K)).add
        (carryMaskCorrect D keep l K) = printedFixedRatioCarryMaskPrepare D keep l K := by
  by_cases hk : keep l = true
  · simp [carryMaskCorrect, printedFixedRatioCarryMaskPrepare, hk, printedPreparedReceivingRepresentative]
  · simp [carryMaskCorrect, printedFixedRatioCarryMaskPrepare, hk]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.add, JetKernel.smul]
    ring

private theorem carryMaskCorrect_irrelevant
    (D : InfraredShellData) (keep : ℕ → Bool) (l : ℕ) (K : JetKernel chartCellFermi) :
    (carryMaskCorrect D keep l K).IsIrrelevant := by
  unfold carryMaskCorrect
  split
  · exact printedPreparedQuadraticCorrection_irrelevant D l K
  · let M := preparedParentInheritedQuarticMark D l K
    have hM : M.IsIrrelevant := @JetKernel.trim_isIrrelevant chartCellSampler _ _ D l
    have hneg : (M.smul (-1)).IsIrrelevant := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha x
        simp only [JetKernel.smul, hM.1 a ha x, mul_zero]
      · intro a ha x
        simp only [JetKernel.smul, hM.2.1 a ha x, mul_zero]
      · intro a ha x
        simp only [JetKernel.smul, hM.2.2 a ha x, mul_zero]
    exact (printedPreparedQuadraticCorrection_irrelevant D l K).add hneg

/-- Both sides of an inherited-carry replacement have a common
ordinary norm at every receiver. One choice of rate, degree reserve,
smallness and mass constant serves every shell mask. -/
theorem printedFixedRatioCarryMaskRoots_joinedMass (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ (keep : ℕ → Bool) (j : ℕ),
        let l := j + 1
        let R := printedFixedRatioCarryMaskRoots D a w z keep j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤ ENNReal.ofReal (C * η) ∧
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair
            (preparedParentCellFiniteHistory (fun i : Fin (j + 1 + 1) => (w i, z i))))
          (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ) := by
  let A := chartTwoStartUnitCandidate D
  obtain ⟨p, hp, Htrim⟩ := A.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt rfl
  obtain ⟨q, Cq, hq, hCq, HQ⟩ := preparedParentInheritedQuarticRem_joinedMass_of_rawMass
  obtain ⟨v, hv, Hquad⟩ := printedPreparedReceivingQuadratic D
  obtain ⟨u, bSeed, hu, _, Hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨Cf, f, hCf, hf, HF⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, g, hc₁, hcΓ, hg, HG⟩ := printedPreparedPositiveShellControl D
  let cap := min p (min q (min v (min u (min f g))))
  refine ⟨cap, c₁, cΓ, lt_min hp (lt_min hq (lt_min hv (lt_min hu (lt_min hf hg)))), hc₁, hcΓ, ?_⟩
  intro κ hκ hcap
  have hp' : κ ≤ p := hcap.trans (min_le_left _ _)
  have hq' : κ ≤ q := (hcap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hTail : κ ≤ min v (min u (min f g)) :=
    hcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv' : κ ≤ v := hTail.trans (min_le_left _ _)
  have h₀ : κ ≤ min u (min f g) := hTail.trans (min_le_right _ _)
  obtain ⟨Ct, hCt, HT⟩ := Htrim κ hκ hp'
  obtain ⟨Cc, hCc, HC⟩ := Hquad κ hκ hv'
  let T := Ct + Cq + Cc
  have hT : 0 < T := by dsimp only [T]; positivity
  obtain ⟨bMin, hbMin, Hmass⟩ := preparedReceivingMass_at_reserve D hκ hT hCf.le hc₁ hcΓ
  let b₀ := max bMin bSeed
  refine ⟨b₀, hbMin.trans (le_max_left _ _), ?_⟩
  intro b hb₀
  have hbMin' := (le_max_left bMin bSeed).trans hb₀
  have hb : 1 ≤ b := hbMin.trans hbMin'
  obtain ⟨X, r, hX, hr, Hseed⟩ :=
    Hseed κ b hκ (h₀.trans (min_le_left _ _)) ((le_max_right _ _).trans hb₀)
  obtain ⟨C, ε, hC, hε, hε₉₆, H⟩ := Hmass b hbMin' X hX.le
  refine ⟨C, min ε (r / 2), hC, lt_min hε (half_pos hr),
    (min_le_left _ _).trans hε₉₆, ?_⟩
  intro η hη hηε a w z ha hw hz keep j l R P
  have har : |a| < r := (ha.trans (hηε.trans (min_le_right _ _))).trans_lt (half_lt_self hr)
  obtain ⟨_, hI, hSeed⟩ := Hseed a (z 1) har (hz 1)
  have hseed := hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hX.le))
  have hFresh := printedFresh_joinedMass D hCf.le (zero_lt_one.trans_le hb) hη
    (fun l hl => HF D l hl κ b (h₀.trans ((min_le_right _ _).trans (min_le_left _ _))) (w l)) hw
  have hShell := HG κ hκ.le (h₀.trans ((min_le_right _ _).trans (min_le_right _ _))) w z hz
  have hPrep (j : ℕ) (K : JetKernel chartCellFermi)
      (hN : (wickJoinedReweight K κ (infraredScale D j)).pretrimNorm κ b (infraredScale D j) < ⊤) :
      wickJoinedNormAt (((A.rem (j + 1) K).add (preparedParentInheritedQuarticMark D (j + 1) K)).add
        (carryMaskCorrect D keep (j + 1) K)) κ b (infraredScale D (j + 1)) ≤
        ENNReal.ofReal T * (wickJoinedReweight K κ (infraredScale D j)).pretrimNorm κ b (infraredScale D j) := by
    let N := (wickJoinedReweight K κ (infraredScale D j)).pretrimNorm κ b (infraredScale D j)
    let t := infraredScale D (j + 1)
    have hquad := (HC b hb j K hN).2.1
    let massOK (J : JetKernel chartCellFermi) :=
      wickJoinedNormAt J κ b t ≤ ENNReal.ofReal T * N
    change massOK _
    apply (congrArg massOK (carryMaskPrepare_eq D keep (j + 1) K)).mpr
    by_cases hk : keep (j + 1) = true
    · have he : printedFixedRatioCarryMaskPrepare D keep (j + 1) K =
          printedPreparedReceivingRepresentative D (j + 1) K := by
        simp [printedFixedRatioCarryMaskPrepare, hk]
      apply (congrArg massOK he).mpr
      exact receivingPreparation_bound D hκ hb hCt.le hCq.le hCc.le (HT b hb)
        (HQ hκ.le hq' D) (fun j K hN => (HC b hb j K hN).2.1) j K hN
    · have he : printedFixedRatioCarryMaskPrepare D keep (j + 1) K =
          (A.rem (j + 1) K).add (printedPreparedQuadraticCorrection D (j + 1) K) := by
        simp only [printedFixedRatioCarryMaskPrepare, hk, Bool.false_eq_true, ↓reduceIte]
        rfl
      apply (congrArg massOK he).mpr
      have htrim : wickJoinedNormAt (A.rem (j + 1) K) κ b t ≤ ENNReal.ofReal Ct * N :=
        HT b hb j (chartCellSampler_valid D _) K hN
      exact (wickJoinedNormAt_add_le (A.rem (j + 1) K) (printedPreparedQuadraticCorrection D (j + 1) K)
        κ b t).trans ((add_le_add htrim hquad).trans (by
          change ENNReal.ofReal Ct * N + ENNReal.ofReal Cc * N ≤ ENNReal.ofReal T * N
          rw [← add_mul, ← ENNReal.ofReal_add hCt.le hCc.le]
          have hT' : Ct + Cc ≤ T := by
            change Ct + Cc ≤ Ct + Cq + Cc
            linarith only [hCq.le]
          simpa only [mul_comm N] using mul_le_mul_right (ENNReal.ofReal_le_ofReal hT') N))
  have Hord := H η hη (hηε.trans (min_le_left _ _)) w z hz (printedPreparedShellOneSeed D a (z 1))
    (carryMaskCorrect D keep) hseed hI (carryMaskCorrect_irrelevant D keep) hPrep hFresh hShell j
  let mass (prepare : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi) : Prop :=
    let R := printedPreparedInheritedRoots D w z (printedPreparedShellOneSeed D a (z 1)) prepare j
    let P := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
    (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D (j + 1))) ≤ ENNReal.ofReal (C * η)
  have he := funext (fun l => funext (carryMaskPrepare_eq D keep l))
  change mass (printedFixedRatioCarryMaskPrepare D keep) ∧ _
  exact ⟨(congrArg mass he).mp Hord.1, hShell j⟩

/-- Use the carry mask in the common ordered schedule. -/
@[expose] noncomputable def printedFixedRatioCarryMaskSchedule
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (keep : ℕ → Bool) :
    PrintedFixedRatioSchedule :=
  { printedFixedRatioSchedule D a w z with prepare := printedFixedRatioCarryMaskPrepare D keep }

/-- The schedules with an inherited-carry mask have the exact same
tree terms as the bounded recursion. -/
theorem printedFixedRatioCarryMaskSchedule_inherit_eq
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (keep : ℕ → Bool) (j : ℕ) :
    (printedFixedRatioCarryMaskSchedule D a w z keep).inherit (fun l => 1 + (z l : ℂ)) j =
      printedFixedRatioCarryMaskRoots D a w z keep j := by
  let S := printedFixedRatioCarryMaskSchedule D a w z keep
  let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
  change S.inherit ζ j = _
  induction j with
  | zero => rfl
  | succ j ih =>
    let step (R : KernelRoots chartCellFermi) : KernelRoots chartCellFermi :=
      let U := R.insert (S.fresh (j + 1))
      let O := U.contract (S.pair (j + 1))
      ⟨R.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (R.term i).normalize (ζ (j + 2)))
          (fun i => S.prepare (j + 2) ((O.term (.inr i)).normalize (ζ (j + 2)))),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    change step (S.inherit ζ j) = step (printedFixedRatioCarryMaskRoots D a w z keep j)
    rw [ih]

end TiltedIsing.Impl.Reference.GMT17Printed
