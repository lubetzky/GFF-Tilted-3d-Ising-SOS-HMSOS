-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionProfileSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCountedReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRelativeSummation
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSelf
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Geometric source bound for the expanded cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- Apply the common counted reserve to the actual retained unary
and branching correction. At a fixed positive source order the
common radius power is paid once by the complete allocation. -/
theorem vacuumPlanar_expandedRetainedMass_le_of_commonCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {R X q τmax : ℝ} (hR : 0 < R) (hRσ : R / (ρm : ℝ) < 1)
    (hX : 0 ≤ X) (hq₀ : 0 ≤ q) (hq : q < 1) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    τ ≤ τmax → ratio * X / 2 ≤ q →
    (V.normAt κ ρ s).toReal + (4 * B.toReal * (s ^ 2)⁻¹) *
      ((2 * ρ * Real.sqrt s / min 1 c.val)^2 * (1 - 2 * ρ * Real.sqrt s / min 1 c.val)⁻¹) *
      ((R / (ρm : ℝ)) * (1 - R / (ρm : ℝ))⁻¹) ≤ X →
    ∀ {m : ℕ} (typ : Fin m → Fin 3),
      let self (d : ℕ) := (∑ k ∈ Finset.range (d + 1),
        physicalUVCorrectionRetainedMass O V w κ ρ (fun _ : Fin 1 => d) (fun _ => d - k) typ)
      let branch (u : Σ r : ℕ, Fin (r+2) → ℕ) :=
        ∑ e ∈ jetKernelOneStepRetainedBox u.2, physicalUVCorrectionRetainedMass O V w κ ρ u.2 e typ
      Summable self ∧ (∑' d, self d) ≤ (500*τmax^2*X) / R^m ∧
      Summable branch ∧ (∑' u, branch u) ≤ (2*X*q/(1-q)) / R^m := by
  intro s a τ ratio ha hbranch hd hτmax hqX hAX m typ self branch
  have hs : 0 < s := G.scale_pos
  have hratio : 0 ≤ ratio := div_nonneg G.line_pos.le G.gram_pos.le
  have ha₀ : 0 ≤ a := by dsimp only [a]; positivity
  have hτ₀ : 0 ≤ τ := by dsimp only [τ]; positivity
  let A (d l : ℕ) := (s^2)⁻¹ * ρ ^ (d+2) * (Real.sqrt s) ^ (d+2) *
    (if l = 0 then (V.degreeNorm κ s d).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (d+2) l / ((d+2).factorial : ℝ))
  let A' (d l : ℕ) := A d l * R^l
  have hAraw := sourceRGInitialOutgoingMajorant_of_markedBudget V hρ hs hU c ρm hρm B 1
    hR.le hd (by simpa using hRσ)
  have hA' : (∀ d l, 0 ≤ A' d l) ∧ Summable (fun u : ℕ × ℕ => A' u.1 u.2) ∧
      (∑' d, ∑' l, A' d l) ≤ X := by
    simpa only [Nat.cast_one, one_mul, A', A] using
      And.intro hAraw.1 (And.intro hAraw.2.1 (hAraw.2.2.le.trans (by simpa using hAX)))
  obtain ⟨hSelf, hSelfSum, hBranch, hBranchSum⟩ :=
    vacuumCorrection_countedMass_of_commonCaps hX hq₀ hq (hτ₀.trans hτmax)
      A' hA'.1 hA'.2.1 hA'.2.2 ha₀ hτ₀ hratio hτmax ha hbranch hqX
  have hRpow : 0 < R^m := pow_pos hR _
  have hSelfPt (f : ℕ) : self f * R^m ≤
      jetKernelOneStepCountedSelf f a τ * A' f m := by
    change _ ≤ jetKernelOneStepCountedSelf f a τ * (A f m * R^m)
    have hA : 0 ≤ A f m := by
      dsimp only [A]
      apply mul_nonneg (by positivity)
      split_ifs
      · exact ENNReal.toReal_nonneg
      · unfold sourceRGInitialMarkedChildBudget
        exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hbound (k : ℕ) (hk : k ∈ Finset.range (f+1)) :
        physicalUVCorrectionRetainedMass O V w κ ρ (fun _ : Fin 1 => f) (fun _ => f - k) typ ≤
          4 * (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) * A f m := by
      let d : Fin 1 → ℕ := fun _ => f
      let e : {e // e ∈ jetKernelOneStepRetainedBox d} := ⟨fun _ => f - k, by
        apply Fintype.mem_piFinset.mpr
        intro i
        exact Finset.mem_range.mpr (show f - k < f + 2 + 1 by omega)⟩
      have hk' : k ≤ f := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have he : f + 2 - (f - k) = k + 2 := by omega
      have hchoose : (f + 2).choose (f - k) = (f + 2).choose (k + 2) := by
        rw [← he]
        exact (Nat.choose_symm (by omega)).symm
      let T := (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => k+2)) : ℝ)
      have hT : T ≤ 1 := by
        dsimp only [T]
        exact_mod_cast jetKernelOneStep_single_assignment_count (fun _ : Fin 1 => k+2)
      have h := vacuumPlanar_correctionRetainedMass_le_of_unsignedOuterBudgets
        O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d e typ
      have hh : physicalUVCorrectionRetainedMass O V w κ ρ d e.val typ ≤
          4 * T * (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) * A f m := by
        change _ ≤ (4 * ratio^(0 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f + 2 - (f - k))) : ℝ) *
          (∏ _ : Fin 1, ((f+2).choose (f-k) : ℝ) * a ^ (f-k) * τ ^ (f+2-(f-k))) *
          ∑ v ∈ (Finset.univ : Finset (Fin 1)).piAntidiag m, ∏ i : Fin 1, A f (v i) at h
        simpa only [T, he, hchoose, piAntidiag_fin_one, Finset.sum_singleton,
          Fin.prod_univ_one, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one] using h
      refine hh.trans ?_
      have hF : 0 ≤ (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) := by
        dsimp only [a, τ]
        positivity
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 4)) hF)
        hA).trans_eq (by rw [mul_one])
    refine (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun k hk => hbound k hk) (pow_nonneg hR.le m)).trans_eq ?_
    unfold jetKernelOneStepCountedSelf
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hBranchPt (r : ℕ) (d : Fin (r+2) → ℕ) : branch ⟨r,d⟩ * R^m ≤
      jetKernelOneStepCountedBranching (fun i => d i + 2) a τ ratio *
        ∑ p ∈ (Finset.univ : Finset (Fin (r+2))).piAntidiag m,
          ∏ i, A' (d i) (p i) := by
    change _ ≤ jetKernelOneStepCountedBranching (fun i => d i + 2) a τ ratio *
      ∑ p ∈ (Finset.univ : Finset (Fin (r+2))).piAntidiag m,
        ∏ i, (A (d i) (p i) * R^(p i))
    let box := jetKernelOneStepRetainedBox d
    let C₀ := 4 * ratio ^ (r+1) / ((r+2).factorial : ℝ)
    let C (e : Fin (r+2) → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
        ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)
    let P := ∑ profile ∈ (Finset.univ : Finset (Fin (r+2))).piAntidiag m, ∏ i, A (d i) (profile i)
    have hbound : (∑ e ∈ box, physicalUVCorrectionRetainedMass O V w κ ρ d e typ) ≤
        ∑ e ∈ box, (C₀ * C e) * P := by
      apply Finset.sum_le_sum
      intro e he
      have hb := vacuumPlanar_correctionRetainedMass_le_of_unsignedOuterBudgets
        O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d ⟨e,he⟩ typ
      dsimp only [C₀, C, P]
      exact hb.trans_eq (by ring)
    have hP :
        ∑ profile ∈ (Finset.univ : Finset (Fin (r+2))).piAntidiag m,
          ∏ i, (A (d i) (profile i) * R ^ (profile i)) = P * R ^ m := by
      unfold P
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro profile hp
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hp).1]
    refine (mul_le_mul_of_nonneg_right hbound (pow_nonneg hR.le m)).trans_eq ?_
    rw [hP]
    unfold jetKernelOneStepCountedBranching
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change (C₀ * (∑ e ∈ box, C e) * P) * R ^ m =
      C₀ * (∑ e ∈ box, C e) * (P * R ^ m)
    ring
  have hSelfMajor : Summable (fun d => jetKernelOneStepCountedSelf d a τ * A' d m) :=
    hSelf.comp_injective (i := fun d : ℕ => (d,m)) (fun _ _ h => congrArg Prod.fst h)
  have hSelfWeighted := hSelfMajor.of_nonneg_of_le
    (fun d => mul_nonneg (Finset.sum_nonneg fun i _ =>
      physicalUVCorrectionRetainedMass_nonneg O V w hρ.le (fun _ : Fin 1 => d)
        (fun _ => d-i) typ) hRpow.le) hSelfPt
  let I := Σ r : ℕ, Fin (r+2) → ℕ
  let J := Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ
  let emb (u : I) : J := ⟨u.1,u.2,m⟩
  let major (u : J) :=
    jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ ratio *
      ∑ p ∈ (Finset.univ : Finset (Fin (u.1+2))).piAntidiag u.2.2,
        ∏ i, A' (u.2.1 i) (p i)
  change Summable major at hBranch
  change (∑' u, major u) ≤ _ at hBranchSum
  have hEmb : Function.Injective emb := fun _ _ h =>
    congrArg (fun u : J => (⟨u.1,u.2.1⟩ : I)) h
  have hBranchMajor : Summable (major ∘ emb) := hBranch.comp_injective hEmb
  have hBranchPt' (u : I) : branch u * R^m ≤ (major ∘ emb) u := hBranchPt u.1 u.2
  have hBranchWeighted : Summable (fun u : I => branch u * R^m) :=
    hBranchMajor.of_nonneg_of_le
      (fun u => mul_nonneg (Finset.sum_nonneg fun e _ =>
        physicalUVCorrectionRetainedMass_nonneg O V w hρ.le u.2 e typ) hRpow.le)
      hBranchPt'
  have hMajorNN (u : J) : 0 ≤ major u := by
    unfold major
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      positivity
    · exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hA'.1 _ _
  have hMajorBound : (∑' u, (major ∘ emb) u) ≤ 2*X*q/(1-q) :=
    (tsum_comp_le_tsum_of_inj hBranch hMajorNN hEmb).trans hBranchSum
  refine ⟨(summable_mul_right_iff hRpow.ne').mp hSelfWeighted, ?_,
    (summable_mul_right_iff hRpow.ne').mp hBranchWeighted, ?_⟩
  · apply (le_div_iff₀ hRpow).mpr
    rw [← tsum_mul_right]
    exact (hSelfWeighted.tsum_le_tsum hSelfPt hSelfMajor).trans
      ((tsum_comp_le_tsum_of_inj (i := fun d : ℕ => (d,m)) hSelf (fun u => by
        apply mul_nonneg
        · unfold jetKernelOneStepCountedSelf
          positivity
        · exact hA'.1 _ _) (fun _ _ h => congrArg Prod.fst h)).trans hSelfSum)
  · apply (le_div_iff₀ hRpow).mpr
    rw [← tsum_mul_right]
    exact (hBranchWeighted.tsum_le_tsum hBranchPt' hBranchMajor).trans hMajorBound

end TiltedIsing.Impl.RG.Packet3

