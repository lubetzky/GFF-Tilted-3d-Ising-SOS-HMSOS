-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPrimitiveMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointFirstTrim

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryPrimitive
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryEndpoint

/-! # Ordinary memory for the initial endpoint and every primitive switch -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem self_differenceBudget {D : KernelChart} (P : Item5PrescribedExpansion D)
    (κ b ρ c₁ cΓ M η : ℝ) (J : ℕ) :
    P.DifferenceBudget P κ b ρ c₁ cΓ M η 0 (fun _ => 0) J := by
  refine ⟨le_rfl, ?_, ?_, fun t _ => ⟨le_rfl, by simp, by simp, ?_⟩⟩
  · simp [wickJoinedNormAt, JetKernel.add, JetKernel.smul]
  · simp [item5EndpointMass, item5Difference, jointSectorMass]
  · intro α β _
    simp

/-- The ordinary predecessor and chronological marked masses on the same
weights. An empty birth index selects the initial endpoint switch. A shell
index selects its primitive switch. Both estimates retain the activity of a
required ordinary endpoint, including at zero activity. -/
theorem physical_ordinaryChronologicalMemory_at_weights_of_admissible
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
          (∀ n, n ≤ J + 1 → ∀ tag : Bool,
            Mass (P.toPrimitive.addressRemainder n) n tag ≤
              ENNReal.ofReal (B * (if tag then q else δ))) ∧
          (∀ cursor n, n ≤ J + 1 → ∀ tag : Bool,
            Mass ((P.toPrimitive.replaceBefore Q.toPrimitive cursor).addressRemainder n) n tag ≤
              ENNReal.ofReal (B * (if tag then q else δ))) ∧
          ∀ (birth : Option ℕ) j, birth.getD 0 ≤ j → j ≤ J → ∀ tag : Bool,
            let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
            let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
            Mass (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
              ENNReal.ofReal ((if tag then Ctag * q else C) *
                birth.elim aIn a * memory (3 / 4) j (birth.getD 0)) := by
  obtain ⟨capP, hcapP, hPrimitive⟩ := physical_ordinaryPrimitiveMemory_at_weights_of_admissible
    h₁ hΓ hCz hM
  obtain ⟨capE, hcapE, hEndpoint⟩ := physical_addressRemainderChange_ordinary_initialEndpoint_le_of_admissible
  obtain ⟨capT, hcapT, hTrim⟩ := Item5OrdinaryTrimAddress.physical_summedProbeMass_bound
  refine ⟨min capP (min capE capT), lt_min hcapP (lt_min hcapE hcapT), ?_⟩
  intro κ hκ hcap
  obtain ⟨TP, hTP, hPrimitive⟩ := hPrimitive κ hκ (hcap.trans (min_le_left ..))
  obtain ⟨TT, hTT, hTrim⟩ := hTrim κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
  let T := max TP TT
  refine ⟨T, hTP.trans_le (le_max_left ..), ?_⟩
  intro b hb hdegree hUnary
  let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let gap := decay - (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hgap : 0 < gap := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  obtain ⟨B, εP, hB, hεP, hεP₁, hPrimitive⟩ :=
    hPrimitive b hb hdegree ((mul_le_mul_of_nonneg_right (le_max_left ..) hU).trans hUnary)
  obtain ⟨CE, hCE, hEndpoint⟩ := hEndpoint κ hκ
    (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hb h₁.le hΓ hM hdegree
  let lam := c₁ / cΓ
  let L := 6 * b ^ 2 + 5 * b ^ 4
  have hL : 0 ≤ L := by unfold L; positivity
  let Cb := 8 * lam * (B + L)
  have hCb : 0 < Cb := by unfold Cb lam; positivity [zero_lt_one.trans_le hB]
  have hLam : lam ≤ Cb := by
    have hBL := hB.trans (le_add_of_nonneg_right hL)
    have hn : 0 ≤ lam := (div_pos h₁ hΓ).le
    have h := mul_le_mul_of_nonneg_left hBL hn
    unfold Cb
    nlinarith only [h, hn]
  let ε := min εP (min (1 / (96 * (Cz + 1))) (min (1 / Cb) (gap / (4 * TT * Cb))))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1 := (min_le_left ..).trans hεP₁
  refine ⟨B, ε, hB, hε, hε₁, ?_⟩
  intro A D
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart A) (j + 1)
  obtain ⟨CP, CPtag, hCP, hCPtag, hPrimitive⟩ := hPrimitive A
  let C := max CP CE
  let Ctag := max (max CPtag C) (2 * TT * Cb * C / gap)
  have hC : 0 < C := hCP.trans_le (le_max_left ..)
  have hCtag : 0 < Ctag := hCPtag.trans_le ((le_max_left ..).trans (le_max_left ..))
  refine ⟨C, Ctag, hC, hCtag, ?_⟩
  intro P Q J F tags κWide τ bWide ρ Cend Cs δ q η aIn a
    hτ hWide hRate hbb hδ hδε hq hP hQ hPQ hPT hQT keep Mass
  have hδ₁ := hδε.trans hε₁
  have hδP := hδε.trans (min_le_left .. : ε ≤ εP)
  obtain ⟨hSide, hShell⟩ := hPrimitive P Q J F tags hτ hWide hRate hbb hδ hδP hq hP hQ hPQ hPT hQT
  let old := P.toPrimitive
  let new := old.replaceBefore Q.toPrimitive 0
  have hOld : old.replaceBefore old 0 = old := by
    cases old with
    | mk E g z =>
      cases E
      simp only [Item5PrimitivePrefix.replaceBefore, Nat.not_lt_zero, ite_false]
  have hLeft (n : ℕ) (hn : n ≤ J + 1) (tag : Bool) :
      Mass (old.addressRemainder n) n tag ≤ ENNReal.ofReal (B * (if tag then q else δ)) := by
    have hh := (hPrimitive P P J F tags hτ hWide hRate hbb hδ hδP hq hP hP
      (self_differenceBudget P κWide bWide ρ c₁ cΓ M η J)
      hPT hPT).1 0 n hn tag
    change Mass ((old.replaceBefore old 0).addressRemainder n) n tag ≤ _ at hh
    rwa [hOld] at hh
  refine ⟨hLeft, hSide, ?_⟩
  have hCtagC : C ≤ Ctag := (le_max_right ..).trans (le_max_left ..)
  have hCtagP : CPtag ≤ Ctag := (le_max_left ..).trans (le_max_left ..)
  have hbase := hPQ.1
  have hδz : Cz * δ ≤ 1 / 96 := by
    have h := hδε.trans ((min_le_right ..).trans (min_le_left ..) :
      ε ≤ 1 / (96 * (Cz + 1)))
    have hh := (le_div_iff₀ (by positivity : 0 < 96 * (Cz + 1))).mp h
    nlinarith only [hh, hδ]
  have hsmall : Cz * δ ^ 2 ≤ 1 / 96 := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδz hδ).trans
      ((mul_le_mul_of_nonneg_left hδ₁ (by norm_num)).trans_eq (mul_one _))
  have hzδ : Cz * δ ^ 2 ≤ δ := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hδz.trans (by norm_num : (1 / 96 : ℝ) ≤ 1)) hδ).trans_eq
      (one_mul _)
  have hCbδ : Cb * δ ≤ 1 := by
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) :
      ε ≤ 1 / Cb)
    exact (mul_comm δ Cb) ▸ (le_div_iff₀ hCb).mp h
  have hLamδ : lam * δ ≤ 1 := (mul_le_mul_of_nonneg_right hLam hδ).trans hCbδ
  have hdiag : TT * (U + Cb * δ) ≤ gap / 2 := by
    have hu := (mul_le_mul_of_nonneg_right (le_max_right TP TT) hU).trans hUnary
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) :
      ε ≤ gap / (4 * TT * Cb))
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * TT * Cb)).mp h
    rw [mul_add]
    nlinarith only [hu, hb, hgap.le]
  have hcoupled : TT * ((U + Cb * δ) * Ctag + Cb * C) ≤ gap * Ctag := by
    have hu := mul_le_mul_of_nonneg_right hdiag hCtag.le
    have hb := (div_le_iff₀ hgap).mp
      (show 2 * TT * Cb * C / gap ≤ Ctag from le_max_right ..)
    linarith only [show TT * ((U + Cb * δ) * Ctag + Cb * C) =
        (TT * (U + Cb * δ)) * Ctag + TT * Cb * C by ring, hu, hb]
  have hEndpointMemory : ∀ j ≤ J,
      Mass (P.toPrimitive.addressRemainderChange (P.toPrimitive.replaceBefore Q.toPrimitive 0)
        (j + 1)) (j + 1) false ≤ ENNReal.ofReal (C * aIn * memory (3 / 4) j 0) ∧
      Mass (P.toPrimitive.addressRemainderChange (P.toPrimitive.replaceBefore Q.toPrimitive 0)
        (j + 1)) (j + 1) true ≤ ENNReal.ofReal (Ctag * q * aIn * memory (3 / 4) j 0) := by
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    intro j
    induction j with
    | zero =>
      intro _
      have hseed := hEndpoint A P Q J F tags hτ hWide hRate hbb hδ hδ₁ hLamδ hq
        (hValid 0) hP hQ hPQ hPT hQT
      have hCe : CE ≤ C := le_max_right ..
      have hCet : CE ≤ Ctag := hCe.trans hCtagC
      refine ⟨(hseed false).trans ?_, (hseed true).trans ?_⟩
      · simpa [memory] using ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCe hbase)
      · simpa [memory] using ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCet hq) hbase)
    | succ j ih =>
      intro hj
      obtain ⟨ih₀, ih₁⟩ := ih (Nat.le_of_succ_le hj)
      let mem := memory (3 / 4) j 0
      let E := C * aIn * mem
      let ET := Ctag * q * aIn * mem
      have hm : 0 ≤ mem := by unfold mem memory; positivity
      have hE : 0 ≤ E := by unfold E; positivity
      have hET : 0 ≤ ET := by unfold ET; positivity
      have hj' := hj.trans (Nat.le_succ J)
      have hBirth (k : ℕ) (h : (none : Option ℕ) = some k) : k < j + 1 := by cases h
      let N (A : Item5RemainderSlot → Item5AddressFamily)
          (keep : List (Option ℕ) → Prop) :=
        let s := infraredScale D.shell (j + 1)
        Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
      have hp₀ : N (old.addressRemainderChange new (j + 1)) all ≤ ENNReal.ofReal E := by
        simpa only [Mass, keep, Bool.false_eq_true, false_implies] using ih₀
      have hp₁ : N (old.addressRemainderChange new (j + 1)) tagged ≤ ENNReal.ofReal ET := by
        simpa only [Mass, keep, true_implies] using ih₁
      obtain ⟨hu, hb', hut, hbt⟩ := P.ordinaryWickMarkMass_inherited_le_of_admissible Q hP hQ
        tags hPT hκ.le hτ hRate hb h₁ hΓ hδ hδ₁ hq (zero_le_one.trans hB) hE hET hsmall hzδ hdegree
        F (j + 1) (Nat.succ_pos j) hj none hBirth hCbδ
        ⟨by simpa only [Option.elim, old, Mass, keep, Bool.false_eq_true, false_implies, ite_false]
            using hLeft _ hj' false,
          by simpa only [Option.elim, Mass, keep, Bool.false_eq_true, false_implies, ite_false]
            using hSide 0 _ hj' false⟩
        ⟨by simpa only [Option.elim, old, Mass, keep, true_implies, ite_true] using hLeft _ hj' true,
          by simpa only [Option.elim, Mass, keep, true_implies, ite_true] using hSide 0 _ hj' true⟩ hp₀ hp₁
      have hh : old.history (j + 1) = new.history (j + 1) :=
        (old.inheritedCursors_current Q.toPrimitive (j + 1) none hBirth).1
      have hz : ‖(new.history (j + 1)).2‖ ≤ 1 / 96 := by
        rw [← hh]
        exact (hP.2.2.2.2.2.2 (j + 1) hj).2.1.trans hsmall
      have wickBound (keep : List (Option ℕ) → Prop) {A L R : ℝ}
          (hL : 0 ≤ L) (hR : 0 ≤ R) (hLR : TT * (L + R) ≤ gap * A)
          (hu : old.ordinaryWickMarkMass new F (j + 1) true κ b τ keep ≤ ENNReal.ofReal L)
          (hb : old.ordinaryWickMarkMass new F (j + 1) false κ b τ keep ≤ ENNReal.ofReal R) :
          ENNReal.ofReal TT *
            (old.ordinaryWickMarkMass new F (j + 1) true κ b τ keep +
              old.ordinaryWickMarkMass new F (j + 1) false κ b τ keep) ≤
            ENNReal.ofReal (gap * A) := by
        refine (mul_le_mul' le_rfl (add_le_add hu hb)).trans ?_
        rw [← ENNReal.ofReal_add hL hR, ← ENNReal.ofReal_mul hTT.le]
        exact ENNReal.ofReal_le_ofReal hLR
      have hW₀ := wickBound all (A := E) (L := U * E) (R := Cb * δ * E)
        (mul_nonneg hU hE) (by positivity)
        (by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hdiag.trans (by linarith only [hgap.le])) hE)
        hu hb'
      have hW₁ := wickBound tagged (A := ET) (L := U * ET) (R := Cb * δ * ET + Cb * q * E)
        (mul_nonneg hU hET) (by positivity)
        (by
          calc
            _ = (TT * ((U + Cb * δ) * Ctag + Cb * C)) * (q * aIn * mem) := by
              unfold E ET
              ring
            _ ≤ (gap * Ctag) * (q * aIn * mem) :=
              mul_le_mul_of_nonneg_right hcoupled (by positivity)
            _ = gap * ET := by unfold ET; ring)
        hut hbt
      have hStep := old.addressRemainderChange_ordinary_induction_of_wickMass new j F τ
      have h₀ := hStep all (hValid (j + 1)) κ b TT E hκ.le (zero_le_one.trans hb) hE hz hh
        (hTrim A b hb (j + 1) F.1) hp₀ hW₀
      have h₁ := hStep tagged (hValid (j + 1)) κ b TT ET hκ.le (zero_le_one.trans hb) hET hz hh
        (hTrim A b hb (j + 1) F.1) hp₁ hW₁
      have hmem : memory (3 / 4) (j + 1) 0 = decay * mem := by
        unfold decay mem memory
        rw [Nat.sub_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          Real.rpow_add (by norm_num), mul_comm]
      rw [hmem]
      refine ⟨?_, ?_⟩
      · simpa only [Mass, keep, Bool.false_eq_true, false_implies] using
          h₀.trans_eq (congrArg ENNReal.ofReal
            (show _ = C * aIn * (decay * mem) by unfold decay E; ring))
      · simpa only [Mass, keep, true_implies] using
          h₁.trans_eq (congrArg ENNReal.ofReal
            (show _ = Ctag * q * aIn * (decay * mem) by unfold decay ET; ring))
  intro birth j hbj hj tag
  cases birth with
  | none =>
    cases tag
    · exact (hEndpointMemory j hj).1
    · exact (hEndpointMemory j hj).2
  | some k =>
    refine (hShell k j hbj hj tag).trans (ENNReal.ofReal_le_ofReal ?_)
    have ha := (hPQ.2.2.2 k (hbj.trans hj)).1
    have hm : 0 ≤ memory (3 / 4) j k := by unfold memory; positivity
    have hcap : (if tag then CPtag * q else CP) ≤ (if tag then Ctag * q else C) := by
      cases tag
      · exact le_max_left ..
      · exact mul_le_mul_of_nonneg_right hCtagP hq
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap ha) hm

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
