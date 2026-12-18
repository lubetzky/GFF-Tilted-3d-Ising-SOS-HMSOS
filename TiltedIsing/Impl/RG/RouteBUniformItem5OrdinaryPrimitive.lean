-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedAtWeights

import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryMass
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthInitial
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthPositive

/-! # All primitive ordinary marks on common input and output weights -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- Uniform ordinary mass and inherited memory for every primitive
chronological switch. At the birth the estimate uses the ordinary
mixed-cursor induction on the same weights. The later tagged bound
also accounts for a distinct tagged sibling. -/
theorem physical_ordinaryPrimitiveMemory_at_weights_of_admissible
    {c₁ cΓ Cz M : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ T : ℝ, 0 < T ∧ ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        T * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) ≤
          ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 8 →
        ∃ B ε : ℝ, 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧
        ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
        ∃ C Ctag : ℝ, 0 < C ∧ 0 < Ctag ∧
        ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ) (F : Item5Cutoff)
          (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
          0 ≤ τ → κ + 12 * τ ≤ κWide →
          (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
          0 ≤ δ → δ ≤ ε → 0 ≤ q →
          P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
          P.OrdinaryEndpointBudget κWide bWide J tags q →
          Q.OrdinaryEndpointBudget κWide bWide J tags q →
          let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
          let Mass (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (tag : Bool) :=
            let s := infraredScale D.shell n
            Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s
          (∀ cursor n, n ≤ J + 1 → ∀ tag : Bool,
            Mass ((P.toPrimitive.replaceBefore Q.toPrimitive cursor).addressRemainder n) n tag ≤
              ENNReal.ofReal (B * (if tag then q else δ))) ∧
          ∀ k j, k ≤ j → j ≤ J → ∀ tag : Bool,
            let old := P.toPrimitive.replaceBefore Q.toPrimitive k
            let new := P.toPrimitive.replaceBefore Q.toPrimitive (k + 1)
            Mass (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
              ENNReal.ofReal ((if tag then Ctag * q else C) * a k * memory (3 / 4) j k) := by
  obtain ⟨capO, hcapO, hOrd⟩ := physical_ordinaryMixedRemainder_at_weights_of_admissible h₁ hΓ hCz M
  obtain ⟨capT, hcapT, hTrim⟩ := Item5OrdinaryTrimAddress.physical_summedProbeMass_bound
  obtain ⟨capI, hcapI, hInit⟩ := physical_addressRemainderChange_ordinary_initialBirth_le_of_admissible
  obtain ⟨capP, hcapP, hPos⟩ := physical_addressRemainderChange_ordinary_positiveBirth_le_of_admissible
  refine ⟨min (min capO capT) (min capI capP), lt_min (lt_min hcapO hcapT) (lt_min hcapI hcapP), ?_⟩
  intro κ hκ hcap
  obtain ⟨TO, hTO, hOrd⟩ := hOrd κ hκ (hcap.trans ((min_le_left ..).trans (min_le_left ..)))
  obtain ⟨TT, hTT, hTrim⟩ := hTrim κ hκ (hcap.trans ((min_le_left ..).trans (min_le_right ..)))
  let T := max TO TT
  refine ⟨T, hTO.trans_le (le_max_left ..), ?_⟩
  intro b hb hdegree hUnary
  let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let carry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let g := decay - carry
  have hg : 0 < g := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have hg₁ : g ≤ 1 - carry :=
    sub_le_sub_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) _
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hUO : TO * U ≤ (1 - carry) / 8 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hU).trans
      (hUnary.trans (div_le_div_of_nonneg_right hg₁ (by norm_num)))
  have hUT : TT * U ≤ g / 8 :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) hU).trans hUnary
  obtain ⟨B, ε₀, hB, hε₀, hε₁, hOrd⟩ := hOrd b hb hdegree hUO
  let L := B + (6 * b ^ 2 + 5 * b ^ 4)
  let lam := c₁ / cΓ
  let Cb := 8 * lam * L
  have hL : 1 ≤ L := hB.trans (le_add_of_nonneg_right (by positivity))
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hCb : 0 < Cb := by unfold Cb; positivity [zero_lt_one.trans_le hL]
  let ε := min ε₀ (min (1 / (96 * (Cz + 1))) (min (1 / L) (min (1 / Cb) (g / (4 * TT * Cb)))))
  have hε : 0 < ε := by unfold ε; positivity [zero_lt_one.trans_le hL]
  have hεO : ε ≤ ε₀ := min_le_left ..
  refine ⟨B, ε, hB, hε, hεO.trans hε₁, ?_⟩
  intro AD D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  obtain ⟨CI, hCI, hInit⟩ := hInit κ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..)))
    hb h₁.le hΓ hM hdegree
  obtain ⟨CP, hCP, hPos⟩ := hPos κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
    hb h₁.le hΓ (zero_le_one.trans hB) hM hdegree AD
  let C := max CI CP
  let Ctag := max C (4 * C * TT * Cb / g)
  have hC : 0 < C := hCI.trans_le (le_max_left ..)
  have hCtag : 0 < Ctag := hC.trans_le (le_max_left ..)
  refine ⟨C, Ctag, hC, hCtag, ?_⟩
  intro P Q J F tags κWide τ bWide ρ Cend Cs δ q η aIn a
    hτ hWide hRate hbb hδ hδε hq hP hQ hPQ hTagsP hTagsQ keep Mass
  have hδ₁ := hδε.trans (hεO.trans hε₁)
  let v := L * δ
  have hδz : Cz * δ ≤ 1 / 96 := by
    have h := hδε.trans ((min_le_right ..).trans (min_le_left ..) :
      ε ≤ 1 / (96 * (Cz + 1)))
    have hp := (le_div_iff₀ (by positivity : 0 < 96 * (Cz + 1))).mp h
    nlinarith only [hp, hδ]
  have hsmall : Cz * δ ^ 2 ≤ 1 / 96 := by
    calc
      _ = (Cz * δ) * δ := by ring
      _ ≤ (1 / 96 : ℝ) * 1 := mul_le_mul hδz hδ₁ hδ (by norm_num)
      _ = _ := mul_one _
  have hzδ : Cz * δ ^ 2 ≤ δ := by
    calc
      _ = (Cz * δ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (hδz.trans (by norm_num)) hδ
      _ = _ := one_mul _
  have hv : v ≤ 1 := by
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) :
      ε ≤ 1 / L)
    change L * δ ≤ 1
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le hL)).mp h
  have hSmall : Cb * δ ≤ 1 := by
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))) : ε ≤ 1 / Cb)
    exact (mul_comm δ Cb) ▸ (le_div_iff₀ hCb).mp h
  have hv' : lam * v ≤ 1 := by
    have hp : 8 * (lam * v) ≤ 1 := by
      calc
        _ = Cb * δ := by unfold v Cb; ring
        _ ≤ 1 := hSmall
    linarith only [hp]
  have hSmall₀ : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hL) hlam.le).trans hv'
  have hBranch : TT * (Cb * δ) ≤ g / 4 := by
    have hx := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..))) : ε ≤ g / (4 * TT * Cb))
    have hp := (le_div_iff₀ (by positivity : 0 < 4 * TT * Cb)).mp hx
    linarith only [hp]
  have hgap : TT * (U + Cb * δ) ≤ g / 2 := by
    rw [mul_add]
    linarith only [hUT, hBranch, hg]
  have htag : TT * ((U + Cb * δ) * Ctag + Cb * C) ≤ g * Ctag := by
    have hquot := (div_le_iff₀ hg).mp (show 4 * C * TT * Cb / g ≤ Ctag from le_max_right ..)
    have hdiag := mul_le_mul_of_nonneg_right hgap hCtag.le
    nlinarith only [hquot, hdiag, mul_nonneg hg.le hCtag.le]
  have hBorn (cursor n : ℕ) (hn : n ≤ J + 1) (tag : Bool) :
      Mass ((P.toPrimitive.replaceBefore Q.toPrimitive cursor).addressRemainder n) n tag ≤
        ENNReal.ofReal (B * (if tag then q else δ)) := by
    have h := hOrd AD hP hQ tags hTagsP hTagsQ hτ hWide hRate hbb hδ (hδε.trans hεO) hq cursor F n hn tag
    cases tag <;> simpa [Mass, keep] using h
  refine ⟨hBorn, ?_⟩
  intro k j hkj hj tag old new
  have hk := hkj.trans hj
  have ha := (hPQ.2.2.2 k hk).1
  have hseed (tag : Bool) :
      Mass (old.addressRemainderChange new (k + 1)) (k + 1) tag ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a k) := by
    have hprice (A : ℝ) (hA : A ≤ C) :
        ENNReal.ofReal (A * (if tag then q else 1) * a k) ≤
          ENNReal.ofReal (C * (if tag then q else 1) * a k) := by
      have hact : 0 ≤ (if tag then q else 1) := by cases tag <;> simp [hq]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hact) ha)
    cases k with
    | zero =>
      exact (hInit AD P Q J F tags hτ hWide hRate hbb hδ hδ₁ hSmall₀ hq hsmall (hValid 0)
        hP hQ hPQ hTagsQ tag).trans (hprice CI (le_max_left ..))
    | succ k =>
      have hpred (Z : Item5PrimitivePrefix D) (hZ : Z = old ∨ Z = new) (tag : Bool) :
          Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z (k + 1) F τ (keep tag)) κ b
            (infraredScale D.shell (k + 1)) (infraredScale D.shell (k + 1)) ≤
              ENNReal.ofReal (B * (if tag then q else δ)) := by
        rcases hZ with rfl | rfl
        · exact hBorn (k + 1) (k + 1) (hk.trans (Nat.le_succ _)) tag
        · exact hBorn (k + 2) (k + 1) (hk.trans (Nat.le_succ _)) tag
      exact (hPos P Q k J hk F tags hτ hRate hδ hδ₁ hq hsmall hzδ hv hv' (hValid (k + 1))
        hP hQ hPQ hTagsP hTagsQ hpred tag).trans (hprice CP (le_max_right ..))
  have hh := P.addressRemainderChange_ordinary_memory_of_birth Q hP hQ hPQ tags hTagsP
    hκ.le hτ hRate hb h₁ hΓ hδ hδ₁ hq (zero_le_one.trans hB) hC.le hCtag.le hTT.le
    hsmall hzδ hdegree hValid (fun F j A => hTrim AD b hb j F A) F k hk hSmall
    (hgap.trans (by linarith only [hg])) htag
    (by
      intro n hn Z hZ
      rcases hZ with rfl | rfl
      · exact ⟨by simpa [Mass, keep] using hBorn k n (hn.trans (Nat.le_succ _)) false,
          by simpa [Mass, keep] using hBorn k n (hn.trans (Nat.le_succ _)) true⟩
      · exact ⟨by simpa [Mass, keep] using hBorn (k + 1) n (hn.trans (Nat.le_succ _)) false,
          by simpa [Mass, keep] using hBorn (k + 1) n (hn.trans (Nat.le_succ _)) true⟩)
    (by simpa [Mass, keep] using hseed false)
    (by
      have hle := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show C ≤ Ctag from le_max_left ..) hq) ha)
      simpa [Mass, keep] using (hseed true).trans hle)
    j hkj hj
  cases tag
  · simpa [Mass, keep] using hh.1
  · simpa [Mass, keep] using hh.2

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
