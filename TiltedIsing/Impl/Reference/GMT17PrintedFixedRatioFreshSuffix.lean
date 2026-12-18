-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutSeed
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Separate scalar and quartic costs of a fresh mark at every observation shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Along the actual cuts, use the inserted carry at its birth shell
and its prepared fast descendants at later observation shells. -/
@[expose] noncomputable def printedFixedRatioFreshCutDescendants
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    ℕ → Σ I : Type, I → JetKernel chartCellFermi
  | 0 => ⟨_, printedFixedRatioFreshCutMark D a w z j⟩
  | n + 1 => printedPreparedMixedMarkSuffix D (j + 2)
      (printedFixedRatioFreshCutSides D a w z j) (printedFixedRatioReceivingPair D w z)
      (fun l => 1 + (z (l + 1) : ℂ)) (printedFixedRatioFreshCutSeed D a w z j) n

private theorem freshCut_memory_succ (j n : ℕ) :
    memory (3 / 4) (j + 2 + n) (j + 2) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * memory (3 / 4) (j + 2 + n) (j + 1) := by
  have h : j + 2 + n - (j + 1) = n + 1 := by omega
  unfold memory
  rw [h, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- At any observation shell, the fresh-carry descendants on the
actual ordered mixed prefix have scalar cost `A * η` and raw-quartic
cost `Q * η ^ 2`, each with the birth radius and three-quarter memory.
In particular the higher-degree component needed by a quartic unary
readout costs one additional ordinary activity. -/
theorem printedFixedRatioFreshCut_suffixReadouts (D : InfraredShellData) (cap : ℝ) (hcap : 0 < cap) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε → ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) → ∀ j n : ℕ,
        let k := j + 1
        let l := k + n
        let s := infraredScale D l
        let R := printedFixedRatioFreshCutSides D a w z j l
        let M := printedFixedRatioFreshCutDescendants D a w z j n
        let N := printedFixedRatioTerminalMarks (printedFixedRatioReceivingPair D w z l) R.2.1 R.2.2 M.2
        (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) ≤
          ENNReal.ofReal (A * η * (radius k * memory (3 / 4) l k)) ∧
        (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) ≤
          ENNReal.ofReal (Q * η ^ 2 * (radius k * memory (3 / 4) l k)) ∧
        ∃ κ b c₁ cΓ x m : ℝ, 0 < κ ∧ κ ≤ cap ∧ 1 ≤ b ∧ 0 ≤ x ∧ 0 ≤ m ∧ (c₁ / cΓ) * x ≤ 1 ∧
          (∀ u : ℂ, ‖u - 1‖ ≤ 1 / 96 →
            1 / Real.sqrt (2 * ‖u‖) + 4 * (Real.sqrt cΓ / b) ≤ 1) ∧
          (∀ d ≤ n, let l := k + d
            let s := infraredScale D l
            let R := printedFixedRatioFreshCutSides D a w z j l
            let M := printedFixedRatioFreshCutDescendants D a w z j d
            Nonempty (JetKernelTreeShellControl (printedFixedRatioReceivingPair D w z l)
              (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            ((∑' i, wickJoinedNormAt (R.2.1 i) κ b s) +
              (∑' i, wickJoinedNormAt (R.2.2 i) κ b s)) ≤ ENNReal.ofReal x ∧
            (∑' i, wickJoinedNormAt (M.2 i) κ b s) ≤ ENNReal.ofReal m) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFreshCut_joinedMass D
  obtain ⟨q, A₀, hq, hA₀, HA⟩ := printedFixedRatioFreshCutMark_joinedMass
  obtain ⟨v, hv, HS⟩ := printedFixedRatioFreshCutSeed_joinedMass_of_sides D
  obtain ⟨u, hu, HM⟩ := printedPreparedMixedMarkSuffix_highMass_of_seed_and_sides D c₁ cΓ h₁ hΓ
  let κ := min cap (min p (min q (min v u)))
  have hκ : 0 < κ := lt_min hcap (lt_min hp (lt_min hq (lt_min hv hu)))
  have ht₀ : κ ≤ min p (min q (min v u)) := min_le_right _ _
  have ht : κ ≤ min q (min v u) := ht₀.trans (min_le_right _ _)
  have ht' : κ ≤ min v u := ht.trans (min_le_right _ _)
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (ht₀.trans (min_le_left _ _))
  obtain ⟨B, hB, HS⟩ := HS κ hκ (ht'.trans (min_le_left _ _))
  obtain ⟨bM, X₀, C₀, hbM, hX₀, hC₀, HM⟩ := HM κ hκ (ht'.trans (min_le_right _ _))
  obtain ⟨bG, hbG, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max bP (max bM bG)
  have hb : 1 ≤ b := hbP.trans (le_max_left _ _)
  obtain ⟨X₁, δ, hX₁, hδ, HP⟩ := HP b (le_max_left _ _)
  have HM := HM b ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨C₁, hC₁, HR⟩ := printedPreparedMixedMark_fastReadouts_le κ hκ
  let lam := c₁ / cΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let X := 2 * X₁
  let F := A₀ * b ^ 4
  let E := B * (L + 2)
  let W := (2 : ℝ) ^ (3 / 4 : ℝ)
  let A₁ := (1 + W * E) * F
  let Q₁ := W * (2 * lam + C₀ * E) * X * F
  let C := C₁ * b⁻¹ ^ 2
  let ε := min δ (min 1 (min (X₀ / X) (1 / (1 + lam * X))))
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hX : 0 < X := by dsimp only [X]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hA : 0 < A₁ := by dsimp only [A₁]; positivity
  have hQ : 0 < Q₁ := by dsimp only [Q₁]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hRes (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve ζ hz
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at h
    have hbg := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      ((le_max_right bM bG).trans (le_max_right bP (max bM bG)))
    linarith only [h, (mul_le_mul_of_nonneg_left hbg (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  refine ⟨ε, C * (L + 2 * lam * X) * A₁, C * (L * Q₁ + 2 * lam * X * A₁),
    lt_min hδ (lt_min zero_lt_one (lt_min (div_pos hX₀ hX) (by positivity))),
    by positivity, by positivity, ?_⟩
  intro η hη hε a w z ha hw hz j n k l s R M N
  have he := hε.trans (min_le_right _ _)
  have hη₁ : η ≤ 1 := he.trans (min_le_left _ _)
  have hXη : X * η ≤ X₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hX).mp ((he.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hSmall : lam * (X * η) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 1 + lam * X by positivity)).mp
      ((he.trans (min_le_right _ _)).trans (min_le_right _ _))
    nlinarith only [h, hη]
  let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
  let ordinary := printedFixedRatioFreshCutSides D a w z j
  let g := printedFixedRatioReceivingPair D w z
  have hGuard (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hData := HP η hη (hε.trans (min_le_left _ _)) a w z ha hw hz
  have hSides (l : ℕ) (hl : 1 ≤ l) :
      Nonempty (JetKernelTreeShellControl (g l) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ) ∧
      (∑' i, wickJoinedNormAt ((ordinary l).2.1 i) κ b (infraredScale D l)) +
        (∑' i, wickJoinedNormAt ((ordinary l).2.2 i) κ b (infraredScale D l)) ≤ ENNReal.ofReal (X * η) := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = d + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
    refine ⟨(hData 1 d).2.2, ?_⟩
    simpa only [X, mul_assoc] using (printedFixedRatioFreshCutSides_joinedMass_le D a w z j d κ b
      (X₁ * η) (fun cut => (hData cut d).2.1) (by positivity))
  obtain ⟨hMark, hMarkHigh⟩ := HA D a w z j hκ.le (ht.trans (min_le_left _ _)) hb (hw (j + 1))
  have hr : 0 < radius k := innerDefect_radius_pos k
  have hMass (n : ℕ) :
      let l := k + n
      let M := printedFixedRatioFreshCutDescendants D a w z j n
      let μ := radius k * memory (3 / 4) l k
      (∑' i, wickJoinedNormAt (M.2 i) κ b (infraredScale D l)) ≤ ENNReal.ofReal (A₁ * η * μ) ∧
      (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b (infraredScale D l)) ≤
        ENNReal.ofReal (Q₁ * η ^ 2 * μ) := by
    cases n with
    | zero =>
      have hmem : memory (3 / 4) k k = 1 := by simp [memory]
      simp only [Nat.add_zero, hmem, mul_one, printedFixedRatioFreshCutDescendants]
      refine ⟨hMark.trans (ENNReal.ofReal_le_ofReal ?_), hMarkHigh.trans zero_le⟩
      have h : F ≤ A₁ := by
        dsimp only [A₁]
        nlinarith only [mul_nonneg (mul_pos hW hE).le hF.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hη) hr.le
    | succ n =>
      obtain ⟨⟨G⟩, hSide⟩ := hSides k (by dsimp only [k]; omega)
      let m := F * η * radius k
      let x := X * η
      obtain ⟨hSeedI, hSeed, hSeedHigh⟩ := HS a w z j G hb (hGuard _) (hRes _ (hGuard _))
        (by positivity : 0 ≤ x) (by positivity : 0 ≤ m) hSmall hSide hMark hMarkHigh
      have hSeed' : (∑' i, wickJoinedNormAt ((printedFixedRatioFreshCutSeed D a w z j).2 i)
          κ b (infraredScale D (j + 2))) ≤ ENNReal.ofReal (E * m) := by
        refine hSeed.trans (ENNReal.ofReal_le_ofReal ?_)
        change B * ((L + 2 * lam * x) * m) ≤ E * m
        have h : L + 2 * lam * x ≤ L + 2 := by
          have h' : lam * x ≤ 1 := hSmall
          linarith only [h']
        calc
          _ ≤ B * ((L + 2) * m) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h (by positivity)) hB.le
          _ = _ := by dsimp only [E]; ring
      obtain ⟨hf, hh⟩ := HM (j + 2) n ordinary g (fun l => ζ (l + 1))
        (printedFixedRatioFreshCutSeed D a w z j) x (E * m) (2 * lam * x * m)
        (by positivity) hXη (by positivity) (by positivity) hSeedI hSeed' hSeedHigh
        (fun t _ => ⟨(hSides (j + 2 + t) (by omega)).1, hGuard _,
          (hSides (j + 2 + t) (by omega)).2⟩) n le_rfl
      have hl : k + (n + 1) = j + 2 + n := by dsimp only [k]; omega
      dsimp only [printedFixedRatioFreshCutDescendants]
      rw [hl]
      have hmem : memory (3 / 4) (j + 2 + n) (j + 2) = W * memory (3 / 4) (j + 2 + n) k :=
        freshCut_memory_succ j n
      rw [hmem] at hf hh
      refine ⟨hf.trans (ENNReal.ofReal_le_ofReal ?_), hh.trans_eq ?_⟩
      · dsimp only [A₁, m]
        have hmem₀ : 0 ≤ memory (3 / 4) (j + 2 + n) k := by unfold memory; positivity
        nlinarith only [show 0 ≤ F * η * (radius k * memory (3 / 4) (j + 2 + n) k) by positivity]
      · congr 1
        dsimp only [Q₁, x, m]
        ring
  obtain ⟨⟨G⟩, hSide⟩ := hSides l (by dsimp only [l, k]; omega)
  let μ := radius k * memory (3 / 4) l k
  have hμ : 0 ≤ μ := mul_nonneg hr.le (by unfold memory; positivity)
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  obtain ⟨hf, hq⟩ := HR G hb 1 hOne (hRes 1 hOne) R.2.1 R.2.2 M.2
    (by positivity : 0 ≤ X * η) (by positivity : 0 ≤ A₁ * η * μ)
    (by positivity : 0 ≤ Q₁ * η ^ 2 * μ) hSmall hSide (hMass n).1 (hMass n).2
  dsimp only at hf hq
  rw [show (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable,
    show (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
  refine ⟨hf.trans (ENNReal.ofReal_le_ofReal ?_), hq.trans_eq ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ C * 2 * lam * X * A₁ * η * μ by positivity)
    change C * (L * (A₁ * η * μ) + 2 * lam * (X * η) * (A₁ * η * μ)) ≤
      C * (L + 2 * lam * X) * A₁ * η * μ
    nlinarith only [h]
  · congr 1
    change C * (L * (Q₁ * η ^ 2 * μ) + 2 * lam * (X * η) * (A₁ * η * μ)) =
      C * (L * Q₁ + 2 * lam * X * A₁) * η ^ 2 * μ
    ring
  · refine ⟨κ, b, c₁, cΓ, X * η, A₁ * η, hκ, min_le_left _ _, hb,
      by positivity, by positivity, hSmall, hRes, ?_⟩
    intro d hd
    obtain ⟨hG, hSide⟩ := hSides (k + d) (by dsimp only [k]; omega)
    refine ⟨hG, hSide, (hMass d).1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hr₁ : radius k ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hm₁ : memory (3 / 4) (k + d) k ≤ 1 := by
      unfold memory
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hm₀ : 0 ≤ memory (3 / 4) (k + d) k := by unfold memory; positivity
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hr₁ hm₀ hm₁)

end TiltedIsing.Impl.Reference.GMT17Printed
