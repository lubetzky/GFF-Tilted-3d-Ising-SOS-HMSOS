-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryGap
import Mathlib.Tactic

/-! # One-shell memory propagation of an inherited sine mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- One marked child remains distinguished through all three ordinary
root channels. The local prepared inputs occur only as ordinary siblings. -/
abbrev SingleMarkStepIx (I M : Type) :=
  M ⊕ (JetKernelOneStepCanonicalSelfIndex × M) ⊕
    SingleMarkBranchIx (Unit ⊕ Unit ⊕ Unit ⊕ I) M

/-- The actual prepared carry, unary contraction or ordered branch,
with one propagated marked direction and all other inputs unchanged. -/
@[expose] noncomputable def KernelChart.sineMarkedStep
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I : Type} (K : I → JetKernel D.p) : SingleMarkStepIx R.Ix I → JetKernel D.p :=
  let ζ := 1 + KernelChart.z H
  Sum.elim (fun i => (K i).normalize ζ) (Sum.elim
    (fun i => JetKernel.oneStepColorContraction (D.pair H) 1 i.1.datum (fun _ => (K i.2).normalize ζ))
    (D.sineMarkedBranch H R K))

/-- Propagate an already inserted mark through the actual positive-shell
sine channels and fixed trim. The carry contracts by the irrelevant
rate, unary contractions pay the squared Gram reserve, and branching
pays one ordinary input activity times the marked mass. -/
theorem KernelChart.sineMarkedStep_joinedMass_of_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C Cₛ : ℝ, 0 < C ∧ 0 < Cₛ ∧ ∀ {j : ℕ} (H : Hist (j + 1))
        (R : KernelRoots D.p) {I : Type} (K : I → JetKernel D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ M b : ℝ},
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          ∀ S : SineBranchShellControl (D.oldUnitPair H) κ s c₁ cΓ M,
          1 ≤ b →
          let ζ := 1 + KernelChart.z H
          ‖ζ - 1‖ ≤ 1 / 96 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          (∀ i, (K i).IsIrrelevant) →
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
            D.sineInputActivity H R a u κ b s S.radius) ≤ ENNReal.ofReal x →
          (∑' i, wickJoinedNormAt (K i) κ b s) ≤ ENNReal.ofReal m →
          (∑' a, wickJoinedNormAt (D.rem (j + 2) (D.sineMarkedStep H R K a)) κ b t) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
              Cₛ * (Real.sqrt cΓ / b) ^ 2 + C * (c₁ / cΓ) * x) * m) := by
  obtain ⟨cap₁, hcap₁, hbranch⟩ := D.sineMarkedBranch_joinedMass_of_splitBudget hD
  obtain ⟨cap₂, hcap₂, hself⟩ := D.sineContract_self_joinedMass_of_finiteAt hD
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, fun κ hκ hcap => ?_⟩
  obtain ⟨C, hC, hbranch⟩ := hbranch κ hκ (hcap.trans (min_le_left _ _))
  obtain ⟨Cₛ, hCₛ, hself⟩ := hself κ hκ (hcap.trans (min_le_right _ _))
  refine ⟨C, Cₛ, hC, hCₛ, ?_⟩
  intro j H R I K hvalid c₁ cΓ M b s t S hb ζ hz hreserve hI hR x m hx hm hsmall hF hK
  have hζ : ζ ≠ 0 := by
    intro he
    rw [he] at hz
    norm_num at hz
  have hs : 0 < s := S.shell.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hKfin i : wickJoinedNormAt (K i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hK.trans_lt ENNReal.ofReal_lt_top)
  let B : KernelRoots D.p := ⟨I, K, fun _ => true⟩
  let F (L : JetKernel D.p) := wickJoinedNormAt (D.rem (j + 2) L) κ b t
  let a : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := Cₛ * (Real.sqrt cΓ / b) ^ 2
  let T := C * (c₁ / cΓ) * x
  have hcarry : (∑' i, F ((K i).normalize ζ)) ≤ ENNReal.ofReal a * ENNReal.ofReal m := by
    refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal a * wickJoinedNormAt (K i) κ b s) ?_).trans ?_
    · intro i
      have hi := wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hz κ b s hκ.le
        (zero_le_one.trans hb) hs
      have hf : ((K i).normalize ζ).FiniteAt κ b t := by
        rw [ht]
        exact (wickNormAt_le_joinedNormAt _ κ b (s / 2) hκ.le (by positivity)).trans_lt
          (hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hKfin i)))
      unfold F
      rw [D.sineRem_eq_of_irrelevant_finiteAt hD _ _ ((hI i).normalize ζ) hκ
        (zero_lt_one.trans_le hb) (by rw [ht]; positivity) hf, ht]
      exact hi
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hK _
  have hunary : (∑' i : JetKernelOneStepCanonicalSelfIndex × I,
      F (JetKernel.oneStepColorContraction (D.pair H) 1 i.1.datum (fun _ => (K i.2).normalize ζ))) ≤
      ENNReal.ofReal L * ENNReal.ofReal m := by
    have hu := (hself b hb (j + 1) hvalid B (D.oldUnitPair H) c₁ cΓ S.shell ζ hz hreserve hKfin).1
    have he (i : JetKernelOneStepCanonicalSelfIndex × I) :
        JetKernel.oneStepColorContraction (D.pair H) 1 i.1.datum (fun _ => (K i.2).normalize ζ) =
          ((B.contract (D.oldUnitPair H)).term (.inr (.inl i))).normalize ζ := by
      have e := B.contract_fieldUnits (D.oldUnitPair H) ζ hζ (.inr (.inl i))
      rw [D.rescale_oldUnitPair H hζ] at e
      exact e
    simp_rw [he]
    exact hu.trans (mul_le_mul_right hK _)
  have hbranch := (hbranch H R K hvalid S.shell S.displacement S.radius_nonneg rfl hb S.lines
    hζ hreserve x m hx hm hsmall hR hF hK).2
  change (∑' a, F (D.sineMarkedStep H R K a)) ≤ ENNReal.ofReal ((a + L + T) * m)
  simp only [KernelChart.sineMarkedStep, ENNReal.summable.tsum_sum ENNReal.summable, Sum.elim_inl,
    Sum.elim_inr]
  calc
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal m +
        (ENNReal.ofReal L * ENNReal.ofReal m + ENNReal.ofReal (T * m)) :=
      add_le_add hcarry (add_le_add hunary hbranch)
    _ = _ := by
      have ha : 0 ≤ a := by dsimp only [a]; positivity
      have hL : 0 ≤ L := by dsimp only [L]; positivity
      have hT : 0 ≤ T := mul_nonneg (mul_nonneg hC.le
        (div_nonneg S.shell.line_pos.le S.shell.gram_pos.le)) hx
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_add (mul_nonneg hL hm) (mul_nonneg hT hm),
        ← ENNReal.ofReal_add (mul_nonneg ha hm) (add_nonneg (mul_nonneg hL hm) (mul_nonneg hT hm))]
      congr 1
      ring

end TiltedIsing.Impl.RG.Packet3
