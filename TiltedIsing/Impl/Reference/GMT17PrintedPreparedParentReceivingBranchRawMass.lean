-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreAddresses
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # Raw fast branch mass at the next receiver -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The branching part of the joined contraction majorant controls the
normalized raw addresses at the receiving scale before subtraction. -/
theorem printedPreparedBranch_rawReceivingMass_of_joinedMass
    (D : InfraredShellData) (l : ℕ) (R : KernelRoots chartCellFermi) (B : JetKernel chartCellFermi)
    (g : JetKernelOneStepPairingData chartCellFermi)
    {κ b c₁ cΓ x : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D l) c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hζ : ζ ≠ 0) (hguard : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hmass : (∑' i, wickJoinedNormAt ((R.insert B).term i) κ b (infraredScale D l)) ≤ ENNReal.ofReal x)
    {j k : ℕ} (child : R.Ix → ShellTree j)
    (trees : Fin (k + 2) → Unit ⊕ ShellTree j) :
    let U := R.insert B
    let O := U.contract g
    let I := {v : O.Ix // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)}
    let K (v : I) := (O.term v.val).normalize ζ
    (∑' v : I, (wickJoinedReweight (K v) κ (infraredScale D l)).pretrimNorm κ b
      (infraredScale D l)) < ⊤ ∧
      (∑' v : I, (K v).normAt κ b (infraredScale D (l + 1))) < ⊤ := by
  classical
  intro U O I K
  let s := infraredScale D l
  let t := infraredScale D (l + 1)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let F (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize ζ
  have h := joinedContract_pretrimMass U g S hκ hb ζ hζ hguard hreserve hx hmass hsmall
  have hf : (∑' i, (F i).normAt κ b t) < ⊤ := by
    refine (ENNReal.tsum_le_tsum (fun i => ?_)).trans_lt (h.trans_lt ENNReal.ofReal_lt_top)
    refine (wickNormAt_le_joinedNormAt (F i) κ b t hκ ht.le).trans ?_
    rw [show t = s / 2 from infraredScale_succ D l]
    exact wickJoinedNormAt_half_le_reweight_pretrim (F i) κ b s hκ hs
  have hfast (v : I) : ∃ i : PrintedFastIx U.Ix, (Sum.inr i : O.Ix) = v.val := by
    rcases v with ⟨v, hv⟩
    rcases v with v | v
    · rcases v with v | v <;> cases hv
    · exact ⟨v, rfl⟩
  let e (v : I) : PrintedFastIx U.Ix := Classical.choose (hfast v)
  have he (v : I) : (Sum.inr (e v) : O.Ix) = v.val := Classical.choose_spec (hfast v)
  have hei : Function.Injective e := fun u v h => Subtype.ext (by rw [← he u, ← he v, h])
  constructor
  · let N (i : PrintedFastIx U.Ix) := (wickJoinedReweight (F i) κ s).pretrimNorm κ b s
    have hN : (∑' i, N i) < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
    refine (le_of_eq ?_).trans_lt ((ENNReal.tsum_comp_le_tsum_of_injective hei N).trans_lt hN)
    exact tsum_congr fun v => by simp only [N, F, K, he, s]
  · refine (le_of_eq ?_).trans_lt ((ENNReal.tsum_comp_le_tsum_of_injective hei _).trans_lt hf)
    exact tsum_congr fun v => by simp only [F, K, he, t]

/-- One activity radius and positive spatial weight control the actual
normalized raw mixed-branch addresses at receiver two. The incoming and
outgoing ratio guards are independent of the activities. -/
theorem printedPreparedShellOne_mixedBranch_rawReceivingMass (D : InfraredShellData) :
    ∃ κ b r : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < r ∧
      ∀ (a w z z' : ℝ), |a| < r → |w| < r → |z| ≤ 1 / 96 → |z'| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let I := {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
          .inr (.inr ⟨k, trees⟩)}
      let K (v : I) := (O.term v.val).normalize (1 + (z' : ℂ))
      (∑' v : I, (wickJoinedReweight (K v) κ (infraredScale D 1)).pretrimNorm κ b
        (infraredScale D 1)) < ⊤ ∧
      (∑' v : I, (K v).normAt κ b (infraredScale D 2)) < ⊤ ∧
      (∑' v : I, (printedPreparedReceivingRepresentative D 2 (K v)).normAt κ b
        (infraredScale D 2)) < ⊤ := by
  obtain ⟨κ, bMin, hκ, hbMin, Hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨C, cap, hC, hcap, Hfresh⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, cap', hc₁, hcΓ, hcap', Hshell⟩ := printedPreparedPositiveShellControl D
  let v := 1 / Real.sqrt (2 * (1 - (1 / 96 : ℝ)))
  have hv : v < 1 := by
    dsimp only [v]
    rw [div_lt_one (by positivity)]
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  let γ := 1 - v
  have hγ : 0 < γ := sub_pos.mpr hv
  let b := max bMin (4 * Real.sqrt cΓ / γ)
  have hb : 0 < b := (zero_lt_one.trans_le hbMin).trans_le (le_max_left _ _)
  obtain ⟨capR, hcapR, Hreceive⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  let κ' := min κ (min cap (min cap' capR))
  have hκ' : 0 < κ' := lt_min hκ (lt_min hcap (lt_min hcap' hcapR))
  obtain ⟨A, r, hA, hr, Hseed⟩ := Hseed κ' b hκ' (min_le_left _ _) (le_max_left _ _)
  let F := (1 / 2 + C) * b ^ 4
  let J := (c₁ / cΓ) * (A + F)
  have hF : 0 ≤ F := by
    dsimp only [F]
    positivity
  have hJ : 0 ≤ J := mul_nonneg (div_nonneg hc₁.le hcΓ.le) (add_nonneg hA.le hF)
  refine ⟨κ', b, min r (1 / (1 + J)), hκ', hbMin.trans (le_max_left _ _),
    lt_min hr (by positivity), ?_⟩
  intro a w z z' ha hw hz hz' k trees R s g O I K
  let η := max |a| |w|
  have hη : 0 ≤ η := (abs_nonneg a).trans (le_max_left _ _)
  let l := infraredScale D 1
  have hl : 0 < l := div_pos D.dStar.property (by positivity)
  let W (i : ℕ) := if i = 0 then bareCoordinate a else w
  let Z (i : ℕ) := if i = 0 then 0 else z
  have hzW (i : ℕ) : |Z i| ≤ 1 / 96 := by
    by_cases hi : i = 0
    · simp [Z, hi]
    · simpa [Z, hi] using hz
  have hH : (fun i : Fin 2 => (W i.val, Z i.val)) = s := by
    funext i
    fin_cases i <;> simp [W, Z, s]
  obtain ⟨S⟩ := Hshell κ' hκ'.le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) W Z hzW 0
  have S' : JetKernelTreeShellControl g (κ' * Real.sqrt (Real.sqrt 2)) l c₁ cΓ := by
    simpa only [g, l, hH] using S
  have hm := (Hseed a z (ha.trans_le (min_le_left _ _)) hz).2.2
  have hR : (∑' i, wickJoinedNormAt (R.term i) κ' b l) ≤ ENNReal.ofReal (A * η) := by
    refine hm.trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hA.le)
  let B := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
  have hB : wickJoinedNormAt B κ' b l ≤ ENNReal.ofReal (F * η) :=
    printedFresh_joinedMass D hC.le hb hη (w := fun _ => w)
      (fun l hl => Hfresh D l hl κ' b ((min_le_right _ _).trans (min_le_left _ _)) w)
      (fun _ => le_max_right _ _) 1 le_rfl
  have hMass : (∑' i, wickJoinedNormAt ((R.insert B).term i) κ' b l) ≤
      ENNReal.ofReal ((A + F) * η) := by
    change (∑' i : Unit ⊕ R.Ix, wickJoinedNormAt ((R.insert B).term i) κ' b l) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique]
    change wickJoinedNormAt B κ' b l + (∑' i, wickJoinedNormAt (R.term i) κ' b l) ≤ _
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hA.le hη) (mul_nonneg hF hη),
      add_comm (ENNReal.ofReal (A * η))]
    exact add_le_add hB hR
  have hsmall : (c₁ / cΓ) * ((A + F) * η) ≤ 1 := by
    have hη' : η ≤ 1 / (1 + J) := (max_lt ha hw).le.trans
      (min_le_right _ _)
    have hT := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + J)).mp hη'
    rw [← mul_assoc]
    change J * η ≤ 1
    nlinarith only [hη, hT]
  let ζ : ℂ := 1 + (z' : ℂ)
  have hzg : ‖(z' : ℂ)‖ ≤ 1 / 96 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz'
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hzg
  have hn : 1 - (1 / 96 : ℝ) ≤ ‖ζ‖ := by
    have he := norm_add_le ζ (-(z' : ℂ))
    change ‖(1 : ℂ) + (z' : ℂ) + -(z' : ℂ)‖ ≤ _ at he
    rw [add_neg_cancel_right, norm_one, norm_neg] at he
    linarith
  have hne : ζ ≠ 0 := by
    intro hz₀
    rw [hz₀, norm_zero] at hn
    norm_num at hn
  have hroot : 1 / Real.sqrt (2 * ‖ζ‖) ≤ v :=
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
  have hT := (div_le_iff₀ hγ).mp (le_max_right bMin (4 * Real.sqrt cΓ / γ))
  have hlast : 4 * (Real.sqrt cΓ / b) ≤ γ := by
    rw [← mul_div_assoc, div_le_iff₀ hb, mul_comm γ]
    exact hT
  have hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    dsimp only [γ] at hlast
    linarith only [hroot, hlast]
  obtain ⟨hPre, hRaw⟩ := printedPreparedBranch_rawReceivingMass_of_joinedMass D 1 R B g S' hκ'.le hb
    ζ hne hζ hreserve (mul_nonneg (add_nonneg hA.le hF) hη) hsmall hMass
    (printedPreparedShellOneTree D a z) trees
  refine ⟨hPre, hRaw, ?_⟩
  let t := infraredScale D 2
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let N (i : I) := (wickJoinedReweight (K i) κ' l).pretrimNorm κ' b l
  have hN : (∑' i : I, N i) < ⊤ := hPre
  obtain ⟨M, _, hM⟩ := Hreceive κ' hκ'
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP (i : I) : (printedPreparedReceivingRepresentative D 2 (K i)).normAt κ' b t ≤
      ENNReal.ofReal M * N i := by
    have H := (hM b (hbMin.trans (le_max_left _ _)) 1 (K i)
      ((ENNReal.le_tsum i).trans_lt hN)).2.1
    exact (wickNormAt_le_joinedNormAt _ κ' b t hκ'.le ht.le).trans H
  refine (ENNReal.tsum_le_tsum hP).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN

end TiltedIsing.Impl.Reference.GMT17Printed
