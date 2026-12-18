-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSchedule
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedSuffix
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import Mathlib.Tactic

/-! # Receiving mass on a fixed-ratio schedule -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Run the receiving recurrence with the same constants for every
schedule whose actual fresh, line and preparation data obey the common
bounds. The inherited index retains the fast contraction addresses. -/
theorem PrintedFixedRatioSchedule.joinedMass_of_localBounds
    (D : InfraredShellData) {κ B c₁ cΓ : ℝ}
    (hκ : 0 < κ) (hB : 0 < B) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∀ A F : ℝ, 0 ≤ A → 0 ≤ F →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (η : ℝ), 0 ≤ η → η ≤ ε →
        (∀ l, ‖ζ l - 1‖ ≤ 1 / 96) →
        (∀ i, (S.seed.term i).IsIrrelevant) →
        (∑' i, wickJoinedNormAt (S.seed.term i) κ b (infraredScale D 1)) ≤ ENNReal.ofReal (A * η) →
        (∀ l, wickJoinedNormAt (S.fresh (l + 1)) κ b (infraredScale D (l + 1)) ≤
          ENNReal.ofReal (F * η)) →
        (∀ l, Nonempty (JetKernelTreeShellControl (S.pair (l + 1))
          (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (l + 1)) c₁ cΓ)) →
        (∀ l K, (S.prepare (l + 2) K).IsIrrelevant) →
        (∀ l K,
          let N := (wickJoinedReweight K κ (infraredScale D (l + 1))).pretrimNorm κ b
            (infraredScale D (l + 1))
          N < ⊤ → wickJoinedNormAt (S.prepare (l + 2) K) κ b (infraredScale D (l + 2)) ≤
            ENNReal.ofReal B * N) →
        ∀ j,
          (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
            (∑' i, wickJoinedNormAt ((S.input ζ j).term i) κ b (infraredScale D (j + 1))) ≤
              ENNReal.ofReal (C * η) := by
  obtain ⟨b₀, X, hb₀, hX, hLamX, H⟩ := mixedMark_choose_reserves B c₁ cΓ hB h₁ hΓ
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb A F hA hF
  obtain ⟨hclose, hreserve⟩ := H b hb
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let q := jetFlowDecay
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [q, jetFlowDecay])
  have hLam : 0 < lam := div_pos h₁ hΓ
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  let M := A + (F + 1) / (1 - q)
  let C := M + F
  let ε := X / C
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg hM hF
  have hAM : A ≤ M := le_add_of_nonneg_right (by positivity)
  have hMclose : q * M + F ≤ M := by
    have h := mul_div_cancel₀ (F + 1) (sub_pos.mpr hq).ne'
    have he : (1 - q) * M = (1 - q) * A + (F + 1) := by
      dsimp only [M]
      rw [mul_add, h]
    nlinarith only [he, mul_nonneg (sub_pos.mpr hq).le hA]
  refine ⟨C, ε, hC, div_pos hX hC, ?_⟩
  intro S ζ η hη hε hz hSeedI hSeed hFresh hShell hPrepI hPrep
  have hx : C * η ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hε
  have hsmall : lam * (C * η) ≤ 1 := (mul_le_mul_of_nonneg_left hx hLam.le).trans hLamX
  have hb' : 0 < b := zero_lt_one.trans_le (hb₀.trans hb)
  have hCM (j : ℕ) (h : (∑' i, wickJoinedNormAt ((S.inherit ζ j).term i) κ b
      (infraredScale D (j + 1))) ≤ ENNReal.ofReal (M * η)) :
      (∑' i, wickJoinedNormAt ((S.input ζ j).term i) κ b (infraredScale D (j + 1))) ≤
        ENNReal.ofReal (C * η) := by
    change (∑' i : Unit ⊕ (S.inherit ζ j).Ix, _) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [PrintedFixedRatioSchedule.input, KernelRoots.insert, Sum.elim_inl, Sum.elim_inr,
      tsum_fintype, Fintype.sum_unique]
    refine (add_le_add (hFresh j) h).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C]
    ring
  have hMass (j : ℕ) :
      (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
        (∑' i, wickJoinedNormAt ((S.inherit ζ j).term i) κ b (infraredScale D (j + 1))) ≤
          ENNReal.ofReal (M * η) := by
    induction j with
    | zero =>
      exact ⟨hSeedI, hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAM hη))⟩
    | succ j ih =>
      let R := S.inherit ζ j
      let U := S.input ζ j
      let O := U.contract (S.pair (j + 1))
      let s := infraredScale D (j + 1)
      let t := infraredScale D (j + 2)
      let z := ζ (j + 2)
      have hs : 0 < s := div_pos D.dStar.property (by positivity)
      have hne : z ≠ 0 := by
        intro h
        have H := hz (j + 2)
        change ‖z - 1‖ ≤ _ at H
        norm_num [h] at H
      obtain ⟨G⟩ := hShell j
      let K (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize z
      let N (i : PrintedFastIx U.Ix) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
      let Y := L * (C * η) + 2 * lam * (C * η) ^ 2
      have hN : (∑' i, N i) ≤ ENNReal.ofReal Y :=
        joinedContract_pretrimMass U _ G hκ.le hb' z hne (hz _) (hreserve _ (hz _))
          (by positivity : 0 ≤ C * η) (hCM j ih.2) hsmall
      have hslow : (∑' i, wickJoinedNormAt ((R.term i).normalize z) κ b t) ≤
          ENNReal.ofReal (c * (M * η)) := by
        rw [show t = s / 2 from infraredScale_succ D (j + 1), ENNReal.ofReal_mul hc]
        refine (ENNReal.tsum_le_tsum (fun i => wickJoinedNormAt_irrelevant_carry_bound
          (ih.1 i) z (hz _) κ b s hκ.le hb'.le hs)).trans ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right ih.2 _
      have hfast : (∑' i, wickJoinedNormAt (S.prepare (j + 2) (K i)) κ b t) ≤ ENNReal.ofReal (B * Y) := by
        have hNfin (i : PrintedFastIx U.Ix) : N i < ⊤ :=
          (ENNReal.le_tsum i).trans_lt (hN.trans_lt ENNReal.ofReal_lt_top)
        rw [ENNReal.ofReal_mul hB.le]
        refine (ENNReal.tsum_le_tsum (fun i => hPrep j (K i) (hNfin i))).trans ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hN _
      have hnum : c * (M * η) + B * Y ≤ M * η := by
        let V := B * (L + 2 * lam * X)
        have hv : 0 ≤ V := by dsimp only [V]; positivity
        have hV : c + V ≤ q := hclose
        have hlocal : B * Y ≤ V * (C * η) := by
          have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ B * (2 * lam) * (C * η) by positivity)
          dsimp only [Y, V]
          nlinarith only [h]
        calc
          _ ≤ c * (M * η) + V * (C * η) := add_le_add_right hlocal _
          _ = ((c + V) * M + V * F) * η := by dsimp only [C]; ring
          _ ≤ (q * M + F) * η := by
            have hV1 : V ≤ 1 := by linarith only [hc, hV, hq]
            exact mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_right hV hM.le)
                (mul_le_of_le_one_left hF hV1)) hη
          _ ≤ _ := mul_le_mul_of_nonneg_right hMclose hη
      refine ⟨?_, ?_⟩
      · intro i
        change ((Sum.elim (fun i => (R.term i).normalize z) (fun i => S.prepare (j + 2) (K i))) i).IsIrrelevant
        rcases i with i | i
        · exact (ih.1 i).normalize _
        · exact hPrepI _ _
      · change (∑' i : R.Ix ⊕ PrintedFastIx U.Ix, _) ≤ _
        rw [ENNReal.summable.tsum_sum ENNReal.summable]
        refine (add_le_add hslow hfast).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by dsimp only [Y]; positivity)]
        exact ENNReal.ofReal_le_ofReal hnum
  exact fun j => ⟨(hMass j).1, hCM j (hMass j).2⟩

end TiltedIsing.Impl.Reference.GMT17Printed
