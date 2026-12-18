-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionSuffixFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReadout
import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Signed and absolutely convergent projection readouts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The signed receiving marks retain their birth radii and
three-quarter memory in both readouts. Since the birth has at most four
legs, the high-degree terms feeding unary quartics acquire another
activity. Branching quartic terms also pay for an ordinary sibling. -/
theorem printedFixedRatioFoldedProjectionCut_signedMass (D : InfraredShellData) :
    ∃ A Q ε : ℝ, 0 < A ∧ 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (carry : Bool) (fresh line j n : ℕ),
          let k := j + 2
          let l := k + n
          let s := infraredScale D l
          let R := printedFixedRatioFoldedProjectionCut_sides D a w z carry fresh line j l
          let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
          let M := printedFixedRatioFoldedProjectionCut_descendants D a w z carry fresh line j n
          let N := printedFixedRatioTerminalMarks (S.pair l) R.2.1 R.2.2 M.2
          let m := foldedReceivingRadius carry k * memory (3 / 4) l k
          (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) ≤ ENNReal.ofReal (A * η * m) ∧
          (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) ≤ ENNReal.ofReal (Q * η ^ 2 * m) ∧
          let C := printedFixedRatioTerminalFast (S.pair l) R.2.1
          let T := printedFixedRatioTerminalFast (S.pair l) R.2.2
          Nonempty (PrintedFixedRatioSignedFibre C T N) ∧
            ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
              (∑' i, (C i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
              (∑' i, (T i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
              ∀ i, (N i).FiniteAt κ b (infraredScale D (l + 1)) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFoldedProjectionCut_joinedMass D
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioFoldedProjectionCut_birthMass D
  obtain ⟨u, hu, HM⟩ := printedPreparedMixedMarkSuffix_highMass_of_seed_and_sides D c₁ cΓ h₁ hΓ
  obtain ⟨f, hf, HF⟩ := printedFixedRatioFoldedProjectionCut_terminalFibre_of_finiteAt D
  let κ := min p (min q (min u f))
  have hκ : 0 < κ := lt_min hp (lt_min hq (lt_min hu hf))
  have htail := min_le_right p (min q (min u f))
  have huf := htail.trans (min_le_right _ _)
  obtain ⟨b₀, hb₀, HP⟩ := HP κ hκ (min_le_left _ _)
  obtain ⟨b₁, _, HQ⟩ := HQ κ hκ (htail.trans (min_le_left _ _))
  obtain ⟨b₂, X, B, _, hX, hB, HM⟩ := HM κ hκ (huf.trans (min_le_left _ _))
  obtain ⟨bG, hbG, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max b₀ (max b₁ (max b₂ bG))
  have hb : 1 ≤ b := hb₀.trans (le_max_left _ _)
  have hbPos : 0 < b := zero_lt_one.trans_le hb
  have hbtail : max b₁ (max b₂ bG) ≤ b := le_max_right _ _
  have hbtail' := (le_max_right b₁ (max b₂ bG)).trans hbtail
  obtain ⟨C, r₀, hC, hr₀, HP⟩ := HP b (le_max_left _ _)
  obtain ⟨A, r₁, hA, hr₁, HQ⟩ := HQ b ((le_max_left _ _).trans hbtail)
  have HM := HM b ((le_max_left _ _).trans hbtail')
  obtain ⟨J, hJ, Hread⟩ := printedPreparedMixedMark_fastReadouts_le κ hκ
  let lam := c₁ / cΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let y := 2 * C
  let Q' := B * y * A
  let J' := J * b⁻¹ ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hy : 0 < y := by dsimp only [y]; positivity
  have hQ' : 0 < Q' := by dsimp only [Q']; positivity
  have hRes (ν : ℂ) (hν : ‖ν - 1‖ ≤ 1 / 96) :
      (2 * ‖ν‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      ((le_max_right b₂ bG).trans hbtail')
    linarith only [jetSharp_normalization_reserve ν hν,
      (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (4 : ℝ))).trans hGram]
  let Z := 1 + lam * y
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  let ε := min (min r₀ r₁) (min 1 (min (X / y) Z⁻¹))
  refine ⟨J' * (L + 2 * lam * y) * A, J' * (L * Q' + 2 * lam * y * A), ε,
    by dsimp only [J']; positivity, by dsimp only [J']; positivity,
    lt_min (lt_min hr₀ hr₁) (lt_min zero_lt_one (lt_min (div_pos hX hy) (inv_pos.mpr hZ))), ?_⟩
  intro η hη hε a w z ha hw hz carry fresh line j n k l s R S M N m
  let T := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 3)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let seed := printedFixedRatioFoldedProjectionCut_seed D a w z carry fresh line j
  let sides := printedFixedRatioFoldedProjectionCut_sides D a w z carry fresh line j
  let marks := printedFixedRatioFoldedProjectionCut_descendants D a w z carry fresh line j
  let r := foldedReceivingRadius carry k
  have hr : 0 ≤ r := foldedReceivingRadius_nonneg carry k
  have hm : 0 ≤ m := mul_nonneg hr (by unfold memory; positivity)
  have hGuard (k : ℕ) : ‖ζ k - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz k
  have htail := hε.trans (min_le_right _ _)
  have hyX : y * η ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ hy).mp ((htail.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hη₁ := htail.trans (min_le_left _ _)
  have hSmall : lam * (y * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ((htail.trans (min_le_right _ _)).trans (min_le_right _ _)) hZ.le
    rw [mul_inv_cancel₀ hZ.ne'] at h
    dsimp only [Z] at h
    nlinarith only [h, hη]
  have HOrd := HP η hη ((hε.trans (min_le_left _ _)).trans (min_le_left _ _)) a w z ha hw hz carry fresh line
  obtain ⟨hI, hDeg, hSeed⟩ := HQ η hη ((hε.trans (min_le_left _ _)).trans (min_le_right _ _))
    a w z ha hw hz carry fresh line j
  have hHighSeed (i : seed.1) : chartHigherDegree (seed.2 i) = 0 := by
    apply JetKernel.ext_value
    funext n a x
    change (if 4 < n then (seed.2 i).value n a x else 0) = 0
    split
    · exact hDeg i n (by omega) a x
    · rfl
  have hSeedHigh : (∑' i, wickJoinedNormAt (chartHigherDegree (seed.2 i)) κ b (infraredScale D k)) ≤
      ENNReal.ofReal 0 := by
    have hZero : wickJoinedNormAt (JetKernel.zero chartCellFermi) κ b (infraredScale D k) = 0 := by
      simp [wickJoinedNormAt, JetKernel.zero]
    simp only [hHighSeed, show (0 : JetKernel chartCellFermi) = JetKernel.zero chartCellFermi from rfl,
      hZero, tsum_zero, ENNReal.ofReal_zero, le_refl]
  have hSide (d : ℕ) :
      let l := k + d
      let t := infraredScale D l
      let V := sides l
      Nonempty (JetKernelTreeShellControl (S.pair l) (κ * Real.sqrt (Real.sqrt 2)) t c₁ cΓ) ∧
        ‖ζ (l + 1) - 1‖ ≤ 1 / 96 ∧
        (∑' i, wickJoinedNormAt (V.2.1 i) κ b t) +
          (∑' i, wickJoinedNormAt (V.2.2 i) κ b t) ≤ ENNReal.ofReal (y * η) := by
    intro l t V
    let u := j + 1 + d
    have hl : u + 1 = l := by dsimp only [u, l, k]; omega
    obtain ⟨_, hSO, hG⟩ := HOrd (j + 2) u
    change Nonempty (JetKernelTreeShellControl (S.pair (u + 1)) (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D (u + 1)) c₁ cΓ) at hG
    rw [hl] at hG
    refine ⟨hG, hGuard _, ?_⟩
    have hIx : S.seed.Ix = T.seed.Ix := rfl
    change (∑' i, wickJoinedNormAt ((S.sides T hIx ζ l).2.1 i) κ b t) +
      (∑' i, wickJoinedNormAt ((S.sides T hIx ζ l).2.2 i) κ b t) ≤ _
    rw [schedule_sides_mass (S := S) (T := T) hIx ζ l κ b t, ← hl, Nat.succ_sub_one]
    have h := add_le_add hSO (HOrd (j + 3) u).2.1
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C * η) (by positivity : 0 ≤ C * η),
      show C * η + C * η = y * η by dsimp only [y]; ring] at h
    simpa only [t, ← hl] using h
  have HD := HM k n sides S.pair (fun l => ζ (l + 1)) seed
    (y * η) (A * η * r) 0 (by positivity) hyX (by positivity) le_rfl hI hSeed hSeedHigh
    (fun d _ => hSide d)
  obtain ⟨hM, hHigh⟩ := HD n le_rfl
  obtain ⟨⟨G⟩, _, hSides⟩ := hSide n
  have hFull : (∑' i, wickJoinedNormAt (M.2 i) κ b s) ≤ ENNReal.ofReal (A * η * m) := by
    refine hM.trans_eq ?_
    congr 1
    dsimp only [m, r]
    ring
  have hQuarticMass : (∑' i, wickJoinedNormAt (chartHigherDegree (M.2 i)) κ b s) ≤
      ENNReal.ofReal (Q' * η ^ 2 * m) := by
    refine hHigh.trans_eq ?_
    congr 1
    dsimp only [m, r, Q']
    ring
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hRes₁ := hRes 1 hOne
  rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at hRes₁
  obtain ⟨hScalar, hQuartic⟩ := Hread G hb 1 hOne hRes₁ R.2.1 R.2.2 M.2
    (by positivity : 0 ≤ y * η) (by positivity : 0 ≤ A * η * m)
    (by positivity : 0 ≤ Q' * η ^ 2 * m) hSmall hSides hFull hQuarticMass
  refine ⟨?_, ?_, ?_⟩
  · rw [show (∑' i, ENNReal.ofReal (((N i).localReadout (s / 2)).magnitude : ℝ)) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
    refine hScalar.trans (ENNReal.ofReal_le_ofReal ?_)
    change J' * (L * (A * η * m) + 2 * lam * (y * η) * (A * η * m)) ≤ _
    have h := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ J' * 2 * lam * y * A * η * m by
      dsimp only [J']; positivity)
    nlinarith only [h]
  · rw [show (∑' i, ENNReal.ofReal ‖((N i).localReadout (s / 2)).quartic‖) = _ from
      ENNReal.summable.tsum_sum ENNReal.summable]
    refine hQuartic.trans_eq ?_
    congr 1
    change J' * (L * (Q' * η ^ 2 * m) + 2 * lam * (y * η) * (A * η * m)) = _
    ring
  · have hRate : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
      le_mul_of_one_le_right hκ.le (Real.le_sqrt_of_sq_le (by
        simpa only [one_pow] using (Real.le_sqrt_of_sq_le (by norm_num) : 1 ≤ Real.sqrt 2)))
    have hNext (d : ℕ) (hd : d ≤ n) :
        let l := k + d
        let s := infraredScale D l
        let U := sides l
        let V := marks d
        Nonempty (JetKernelTreeShellControl (S.pair l) κ s c₁ cΓ) ∧
          (∀ i, (U.2.1 i).FiniteAt κ b s ∧ (U.2.2 i).FiniteAt κ b s) ∧
          ∀ i, (V.2 i).FiniteAt κ b s := by
      intro l s U V
      obtain ⟨⟨G⟩, _, hU⟩ := hSide d
      have hD := hU.trans_lt ENNReal.ofReal_lt_top
      have hM := (HD d hd).1.trans_lt ENNReal.ofReal_lt_top
      let finite (I : Type) (K : I → JetKernel chartCellFermi)
          (hK : (∑' i, wickJoinedNormAt (K i) κ b s) < ⊤) (i : I) : (K i).FiniteAt κ b s :=
        ((wickNormAt_le_joinedNormAt (K i) κ b s hκ.le G.scale_pos.le).trans
          (ENNReal.le_tsum (f := fun i => wickJoinedNormAt (K i) κ b s) i)).trans_lt hK
      exact ⟨⟨G.lowerRate hκ.le hRate⟩, fun i =>
        ⟨finite _ U.2.1 (le_self_add.trans_lt hD) i, finite _ U.2.2 (le_add_self.trans_lt hD) i⟩,
        finite _ V.2 hM⟩
    have hF := HF a w z carry fresh line j n hκ (huf.trans (min_le_right _ _)) hbPos hGuard hRes hNext
    have hNorm := printedFixedRatioTerminal_norm_finiteness_of_joined D l G hκ.le hbPos hRes₁
      R.2.1 R.2.2 M.2 (by positivity : 0 ≤ y * η) (by positivity : 0 ≤ A * η * m)
      hSmall hSides hFull
    exact ⟨hF, κ, b, hκ, hb, hNorm⟩

end TiltedIsing.Impl.Reference.GMT17Printed
