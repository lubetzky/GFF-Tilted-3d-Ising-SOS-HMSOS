-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSeed
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedMemory
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Three-quarter memory of the folded line seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The aligned sibling kernels on the two adjacent line cuts. -/
@[expose] noncomputable def printedFixedRatioFoldedLineCut_sides
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j l : ℕ) :
    Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi) :=
  let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
  let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
  S.sides T rfl (fun k => 1 + (z k : ℂ)) l

/-- At the first receiver the fast line birth keeps its original address,
and the unchanged all-slow sector has zero difference. -/
@[expose] noncomputable def printedFixedRatioFoldedLineCut_seed
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j : ℕ) :
    Σ J : Type, J → JetKernel chartCellFermi :=
  let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let R := S.inherit ζ j
  let M := printedFixedRatioFoldedLineCut_mark D a w z fresh j (ζ (j + 2))
  ⟨_, Sum.elim (fun _ : R.Ix => 0) (fun i => printedPreparedReceivingRepresentative D (j + 2) (M i))⟩

/-- Descendants of one line birth, from its first receiver onward. In a
branch the earlier and later siblings use their respective actual cut. -/
@[expose] noncomputable def printedFixedRatioFoldedLineCut_descendants
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j n : ℕ) :
    Σ J : Type, J → JetKernel chartCellFermi :=
  printedPreparedMixedMarkSuffix D (j + 2)
    (printedFixedRatioFoldedLineCut_sides D a w z fresh j)
    (printedFixedRatioReceivingPair D w z) (fun l => 1 + (z (l + 1) : ℂ))
    (printedFixedRatioFoldedLineCut_seed D a w z fresh j) n

/-- Both sides of a line cut use the ordinary native pairing from the
cut onward, including every subsequent receiver of a marked line. -/
theorem printedFixedRatioFoldedLineCut_pair_eq_of_le (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh cut l : ℕ) (hl : cut ≤ l) :
    (printedFixedRatioFoldedLineCut D a w z fresh cut).pair l =
      printedFixedRatioReceivingPair D w z l := by
  apply pairing_ext
  funext u v
  simp only [printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
    ite_eq_right (Nat.not_lt_of_ge hl), printedFixedRatioFoldedLine,
    JetKernelOneStepPairingData.perturb, zero_mul, add_zero]

/-- The joined mass of the actual line descendants and its part above
degree four retain squared birth radius and three-quarter memory. The
same constants serve every choice of fresh cut, line birth and receiver. -/
theorem printedFixedRatioFoldedLineCut_suffixMass (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ A Q Aread Qread ε : ℝ, 0 < A ∧ 0 < Q ∧ 0 < Aread ∧ 0 < Qread ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ (fresh j n : ℕ),
        let l := j + 2 + n
        let s := infraredScale D l
        let M := printedFixedRatioFoldedLineCut_descendants D a w z fresh j n
        let m := radius (j + 1) ^ 2 * memory (3 / 4) l (j + 1)
        let R := printedFixedRatioFoldedLineCut_sides D a w z fresh j l
        let N := printedFixedRatioTerminalMarks (printedFixedRatioReceivingPair D w z l) R.2.1 R.2.2 M.2
        (∑' i, wickJoinedNormAt (M.2 i) κ b s) ≤ ENNReal.ofReal (A * η * m) ∧
        (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b s) ≤ ENNReal.ofReal (Q * η ^ 2 * m) ∧
        (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) ≤
          ENNReal.ofReal (Aread * η * m) ∧
        (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) ≤
          ENNReal.ofReal (Qread * η ^ 2 * m) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFoldedLineCut_inputMass D
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioFoldedLineCut_birthMass D
  obtain ⟨v, hv, HV⟩ := printedPreparedMixedMarkSuffix_highMass_of_seed_and_sides D c₁ cΓ h₁ hΓ
  refine ⟨min p (min q v), lt_min hp (lt_min hq hv), ?_⟩
  intro κ hκ hκcap
  have htail := hκcap.trans (min_le_right _ _)
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (hκcap.trans (min_le_left _ _))
  obtain ⟨bQ, _, HQ⟩ := HQ κ hκ (htail.trans (min_le_left _ _))
  obtain ⟨bV, X, C, _, hX, hC, HV⟩ := HV κ hκ (htail.trans (min_le_right _ _))
  let b' := max bQ (max bV (16 * Real.sqrt cΓ))
  refine ⟨max bP b', hbP.trans (le_max_left _ _), ?_⟩
  intro b hb
  have hbTail := (le_max_right bP b').trans hb
  have hbPos : 0 < b := zero_lt_one.trans_le (hbP.trans ((le_max_left _ _).trans hb))
  obtain ⟨A₀, _, ε₀, hA₀, _, hε₀, HP⟩ := HP b ((le_max_left _ _).trans hb)
  obtain ⟨A₁, Q₁, ε₁, hA₁, hQ₁, hε₁, HQ⟩ := HQ b ((le_max_left _ _).trans hbTail)
  have HV := HV b ((le_max_left _ _).trans ((le_max_right _ _).trans hbTail))
  obtain ⟨J, hJ, Hread⟩ := printedPreparedMixedMark_fastReadouts_le κ hκ
  let lam := c₁ / cΓ
  have hlam : 0 < lam := div_pos h₁ hΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hGram : 4 * (Real.sqrt cΓ / b) ≤ 1 / 4 := by
    have h := (le_max_right bV (16 * Real.sqrt cΓ)).trans ((le_max_right bQ _).trans hbTail)
    rw [← mul_div_assoc, div_le_iff₀ hbPos]
    linarith only [h]
  let W := (2 : ℝ) ^ (3 / 4 : ℝ)
  let y := 2 * A₀
  have hy : 0 < y := by dsimp only [y]; positivity
  have hW : 0 < W := Real.rpow_pos_of_pos (by norm_num) _
  let A := A₁ * W
  let Q := (Q₁ + C * y * A₁) * W
  have hA : 0 < A := by dsimp only [A]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let J' := J * b⁻¹ ^ 2
  let E := 1 + lam * y
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨A, Q, J' * (L + 2 * lam * y) * A, J' * (L * Q + 2 * lam * y * A),
    min ε₀ (min ε₁ (min (X / y) E⁻¹)), hA, hQ, by positivity, by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min (div_pos hX hy) (inv_pos.mpr hE))), ?_⟩
  intro η hη hε a w z ha hw hz fresh j n l s M m R N
  let k := j + 2
  let ζ (i : ℕ) : ℂ := 1 + (z i : ℂ)
  let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
  let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
  let ordinary := printedFixedRatioFoldedLineCut_sides D a w z fresh j
  let seed := printedFixedRatioFoldedLineCut_seed D a w z fresh j
  let g := printedFixedRatioReceivingPair D w z
  let r := radius (j + 1)
  have hGuard (i : ℕ) : ‖ζ i - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz i
  have hData := HP η hη (hε.trans (min_le_left _ _)) a w z ha hw hz fresh
  have hx : y * η ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ hy).mp
      ((hε.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηE := (hε.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη₁ : η ≤ 1 := hηE.trans ((inv_le_one₀ hE).2 (le_add_of_nonneg_right (mul_nonneg hlam.le hy.le)))
  have hSmall : lam * (y * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hηE hE.le
    rw [mul_inv_cancel₀ hE.ne'] at h
    dsimp only [E] at h
    nlinarith only [h, hη]
  have hSides (d : ℕ) :
      let R := ordinary (k + d)
      let s := infraredScale D (k + d)
      Nonempty (JetKernelTreeShellControl (g (k + d)) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
      ‖ζ (k + d + 1) - 1‖ ≤ 1 / 96 ∧
      (∑' i, wickJoinedNormAt (R.2.1 i) κ b s) +
        (∑' i, wickJoinedNormAt (R.2.2 i) κ b s) ≤ ENNReal.ofReal (y * η) := by
    intro R t
    let u := j + 1 + d
    have hu : u + 1 = k + d := by dsimp only [u, k]; omega
    have ht : T.pair (u + 1) = g (u + 1) := printedFixedRatioFoldedLineCut_pair_eq_of_le
      D a w z fresh (j + 2) (u + 1) (by dsimp only [u]; omega)
    have hG := (hData (j + 2) u).2.2
    change Nonempty (JetKernelTreeShellControl (T.pair (u + 1))
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D (u + 1)) c₁ cΓ) at hG
    rw [ht, hu] at hG
    refine ⟨hG, hGuard _, ?_⟩
    change (∑' i, wickJoinedNormAt ((S.sides T rfl ζ (k + d)).2.1 i) κ b t) +
      (∑' i, wickJoinedNormAt ((S.sides T rfl ζ (k + d)).2.2 i) κ b t) ≤ _
    have hIx : S.seed.Ix = T.seed.Ix := rfl
    rw [schedule_sides_mass (S := S) (T := T) hIx ζ (k + d) κ b t, ← hu, Nat.succ_sub_one]
    have hh := add_le_add (hData (j + 1) u).1 (hData (j + 2) u).1
    have he : ENNReal.ofReal (y * η) = ENNReal.ofReal (A₀ * η) + ENNReal.ofReal (A₀ * η) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [y]
      ring
    rw [he]
    simpa only [S, T, t, ζ, hu] using hh
  obtain ⟨_, hI, hM₀, hM₁, _, _⟩ := HQ η hη ((hε.trans (min_le_right _ _)).trans (min_le_left _ _))
    a w z ha hw hz fresh j (ζ (j + 2)) (hGuard _)
  have hseedI (i : seed.1) : (seed.2 i).IsIrrelevant := by
    cases i with
    | inl i => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | inr i => exact hI i
  have hzero : wickJoinedNormAt (0 : JetKernel chartCellFermi) κ b (infraredScale D k) = 0 := by
    change wickJoinedNormAt (JetKernel.zero _) κ b _ = 0
    simp [wickJoinedNormAt, JetKernel.zero]
  have hzeroHigh : chartHigherDegree (0 : JetKernel chartCellFermi) = 0 := by
    apply JetKernel.ext_value
    funext n a x
    change (if 4 < n then (0 : ℂ) else 0) = 0
    split <;> rfl
  have hseed₀ : (∑' i, wickJoinedNormAt (seed.2 i) κ b (infraredScale D k)) ≤
      ENNReal.ofReal (A₁ * η * r ^ 2) := by
    rw [show (∑' i, wickJoinedNormAt (seed.2 i) κ b (infraredScale D k)) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
    change (∑' _ : (S.inherit ζ j).Ix, wickJoinedNormAt 0 κ b (infraredScale D k)) + _ ≤ _
    simp only [hzero, tsum_zero, zero_add]
    exact hM₀
  have hseed₁ : (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b (infraredScale D k)) ≤
      ENNReal.ofReal (Q₁ * η ^ 2 * r ^ 2) := by
    rw [show (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b (infraredScale D k)) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
    change (∑' _ : (S.inherit ζ j).Ix, wickJoinedNormAt (chartHigherDegree 0) κ b
      (infraredScale D k)) + _ ≤ _
    simp only [hzeroHigh, hzero, tsum_zero, zero_add]
    exact hM₁
  obtain ⟨h0, h1⟩ := HV k n ordinary g (fun l => ζ (l + 1)) seed
    (y * η) (A₁ * η * r ^ 2) (Q₁ * η ^ 2 * r ^ 2)
    (mul_nonneg hy.le hη) hx (by positivity) (by positivity) hseedI hseed₀ hseed₁
    (fun d _ => hSides d) n le_rfl
  have hmem : memory (3 / 4) l k = W * memory (3 / 4) l (j + 1) := by
    have h : l - (j + 1) = n + 1 := by dsimp only [l]; omega
    unfold memory W
    rw [show l - k = n from Nat.add_sub_cancel_left k n, h,
      Nat.cast_add, Nat.cast_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hFull : (∑' i, wickJoinedNormAt (M.2 i) κ b s) ≤ ENNReal.ofReal (A * η * m) := by
    refine h0.trans_eq ?_
    congr 1
    rw [hmem]
    dsimp only [m, A]
    ring
  have hHigh : (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b s) ≤
      ENNReal.ofReal (Q * η ^ 2 * m) := by
    refine h1.trans_eq ?_
    congr 1
    rw [hmem]
    dsimp only [m, Q]
    ring
  have hm : 0 ≤ m := by dsimp only [m, memory]; positivity
  obtain ⟨⟨G⟩, _, hSide⟩ := hSides n
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hRes : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve 1 hOne
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at h
    rw [one_div]
    linarith only [h, hGram]
  obtain ⟨hRead, hQuartic⟩ := Hread G (hbP.trans ((le_max_left _ _).trans hb)) 1 hOne hRes
    R.2.1 R.2.2 M.2 (by positivity : 0 ≤ y * η) (by positivity : 0 ≤ A * η * m)
    (by positivity : 0 ≤ Q * η ^ 2 * m) hSmall hSide hFull hHigh
  refine ⟨hFull, hHigh, ?_, ?_⟩
  · rw [show (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) = _ from
        ENNReal.summable.tsum_sum ENNReal.summable]
    refine hRead.trans (ENNReal.ofReal_le_ofReal ?_)
    change J' * (L * (A * η * m) + 2 * lam * (y * η) * (A * η * m)) ≤ _
    have h := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ J' * 2 * lam * y * A * η * m by
      dsimp only [J']; positivity)
    nlinarith only [h]
  · rw [show (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) = _ from
        ENNReal.summable.tsum_sum ENNReal.summable]
    refine hQuartic.trans_eq ?_
    congr 1
    change J' * (L * (Q * η ^ 2 * m) + 2 * lam * (y * η) * (A * η * m)) = _
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
