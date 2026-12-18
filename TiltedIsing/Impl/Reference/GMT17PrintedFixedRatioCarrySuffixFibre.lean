-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryBirthFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalFibre
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Signed inherited carry on the actual pair of mixed schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- At each later receiver, grouping the marked suffix of the inherited
carry by its original occurrence reproduces the signed difference of
the actual adjacent cuts. The smallness bound is independent of depth.
The terminal fast contraction retains this signed difference before
the receiving trim and outgoing factor. -/
theorem printedFixedRatioCarryCut_suffix_and_terminalFibres (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ j n : ℕ,
        let P := printedFixedRatioSchedule D a w z
        let C := printedFixedRatioCenteredCarrySchedule D a w z
        let S := C.mixed P (j + 2)
        let T := C.mixed P (j + 3)
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        let h := (C.mixed_seed_index_eq P rfl (j + 3)).trans
          (C.mixed_seed_index_eq P rfl (j + 2)).symm
        let M := printedPreparedMixedMarkSuffix D (j + 2)
          (printedFixedRatioCarryCutSides D a w z j) (printedFixedRatioReceivingPair D w z)
          (fun l => ζ (l + 1)) (printedFixedRatioCarryCutSeed D a w z j) n
        let d := j + 1 + n
        Nonempty (PrintedFixedRatioSignedFibre (T.inherit ζ d).term
          ((S.inherit ζ d).term ∘ Equiv.cast (T.inherit_index_eq S h ζ d)) M.2) ∧
          let l := j + 2 + n
          let R := printedFixedRatioCarryCutSides D a w z j l
          let g := printedFixedRatioReceivingPair D w z l
          let A := printedFixedRatioTerminalFast g R.2.1
          let B := printedFixedRatioTerminalFast g R.2.2
          let N := printedFixedRatioTerminalMarks g R.2.1 R.2.2 M.2
          Nonempty (PrintedFixedRatioSignedFibre A B N) ∧
            ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
              (∑' i, (A i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
              (∑' i, (B i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
              (∀ m, (N m).FiniteAt κ b (infraredScale D (l + 1))) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioCarryMaskRoots_joinedMass D
  obtain ⟨q, A, hq, hA, HA⟩ := carryCutSeed_mass D
  obtain ⟨v, hv, HM⟩ := printedPreparedMixedMarkSuffix_joinedMass_of_seed_and_sides D c₁ cΓ h₁ hΓ
  obtain ⟨u, hu, HF⟩ := printedFixedRatioSchedule.inherit_fibreSum_succ_of_finiteAt
  let κ := min p (min q (min v u))
  have hκ : 0 < κ := lt_min hp (lt_min hq (lt_min hv hu))
  have hκp : κ ≤ p := min_le_left _ _
  have hκq : κ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hκv : κ ≤ v := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hκu : κ ≤ u := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ hκp
  obtain ⟨bM, X, hbM, hX, HM⟩ := HM κ hκ hκv
  obtain ⟨bG, hbG, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max bP (max bM bG)
  have hb : 1 ≤ b := hbP.trans (le_max_left _ _)
  obtain ⟨C₀, δ, hC₀, hδ, _, HP⟩ := HP b (le_max_left _ _)
  have HM := HM b ((le_max_left _ _).trans (le_max_right _ _))
  let lam := c₁ / cΓ
  let ε := min δ (min (X / (2 * C₀)) (1 / (1 + lam * (2 * C₀))))
  have hLam : 0 < lam := div_pos h₁ hΓ
  have hRes (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hd := jetSharp_normalization_reserve ζ hζ
    have hb' := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      ((le_max_right bM bG).trans (le_max_right bP (max bM bG)))
    linarith only [hd, (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  refine ⟨ε, lt_min hδ (lt_min (by positivity) (by positivity)), ?_⟩
  intro η hη hηε a w z ha hw hz j n P C S T ζ h M d
  let k := j + 2
  let R := printedFixedRatioCarryCutSides D a w z j
  let g := printedFixedRatioReceivingPair D w z
  let seed := printedFixedRatioCarryCutSeed D a w z j
  let marks := printedPreparedMixedMarkSuffix D k R g (fun l => ζ (l + 1)) seed
  have hGuard (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hRes' (l : ℕ) := hRes (ζ l) (hGuard l)
  let x := 2 * C₀ * η
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hSmallAll : lam * x ≤ 1 := by
    have H := (le_div_iff₀ (show 0 < 1 + lam * (2 * C₀) by positivity)).mp
      (hηε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp only [x]
    nlinarith only [H, hη]
  have hSmall : lam * (C₀ * η) ≤ 1 := by
    have hn : 0 ≤ lam * (C₀ * η) := by positivity
    dsimp only [x] at hSmallAll
    nlinarith only [hSmallAll, hn]
  have hData := HP η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz
  have hSidesMass (l : ℕ) (hl : 1 ≤ l) :
      ((∑' i, wickJoinedNormAt ((R l).2.1 i) κ b (infraredScale D l)) +
        (∑' i, wickJoinedNormAt ((R l).2.2 i) κ b (infraredScale D l))) ≤ ENNReal.ofReal x := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = d + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
    have hm := carryCut_sides_mass D a w z j d κ b (C₀ * η)
      (fun cut => (hData (fun l => decide (cut ≤ l)) d).1)
    rw [← ENNReal.ofReal_add (show 0 ≤ C₀ * η by positivity) (by positivity),
      show C₀ * η + C₀ * η = x by dsimp only [x]; ring] at hm
    exact hm
  have hSides (l : ℕ) (hl : 1 ≤ l) :
      Nonempty (JetKernelTreeShellControl (g l) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ) ∧
      ((∑' i, wickJoinedNormAt ((R l).2.1 i) κ b (infraredScale D l)) +
        (∑' i, wickJoinedNormAt ((R l).2.2 i) κ b (infraredScale D l))) ≤ ENNReal.ofReal X := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = d + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
    refine ⟨(hData (fun _ => true) d).2, (hSidesMass _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h := (le_div_iff₀ (show 0 < 2 * C₀ by positivity)).mp
      (hηε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp only [x]
    linarith only [h]
  have hInput' :
      (∑' i, wickJoinedNormAt ((S.input ζ j).term i) κ b (infraredScale D (j + 1))) ≤
        ENNReal.ofReal (C₀ * η) := by
    rw [carryCut_input_eq_mask D a w z (j + 2) j]
    exact (hData (fun p => decide (j + 2 ≤ p)) j).1
  obtain ⟨S₀⟩ := (hData (fun p => decide (j + 2 ≤ p)) j).2
  have hDiv (l : ℕ) : 1 / Real.sqrt (2 * ‖ζ l‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have H := hRes' l
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at H
    exact H
  obtain ⟨hI, hSeed, _⟩ := HA hκ hκq hb (by positivity : 0 ≤ C₀ * η)
    hSmall a w z j S₀ (hGuard _) (hDiv _) hInput'
  let m := (A * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 + 2)) * (C₀ * η) * radius k
  have hm : 0 ≤ m := by
    have H := jetKernelOneStep_le_self_constant 0
    norm_num at H
    have hRadius : 0 ≤ radius k := by unfold radius; positivity
    dsimp only [m]
    positivity
  have hMass (n : ℕ) :
      (∑' i, wickJoinedNormAt ((marks n).2 i) κ b (infraredScale D (k + n))) ≤
        ENNReal.ofReal (m * memory (3 / 4) (k + n) k) :=
    HM k n R g (fun l => ζ (l + 1)) seed m hm hI hSeed
      (fun p _ => ⟨(hSides (k + p) (by omega)).1, hGuard _, (hSides (k + p) (by omega)).2⟩) n le_rfl
  have hGrow (l : ℕ) (hl : 1 ≤ l) (i : (R l).1) :
      ((R l).2.1 i).FiniteAt κ b (infraredScale D l) ∧
      ((R l).2.2 i).FiniteAt κ b (infraredScale D l) := by
    have hh := (hSides l hl).2.trans_lt ENNReal.ofReal_lt_top
    have hs : 0 ≤ infraredScale D l := (div_pos D.dStar.property (by positivity)).le
    have hC : (∑' i, wickJoinedNormAt ((R l).2.1 i) κ b (infraredScale D l)) < ⊤ :=
      le_self_add.trans_lt hh
    have hP : (∑' i, wickJoinedNormAt ((R l).2.2 i) κ b (infraredScale D l)) < ⊤ :=
      le_add_self.trans_lt hh
    exact ⟨((wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs).trans
        (ENNReal.le_tsum (f := fun v => wickJoinedNormAt ((R l).2.1 v) κ b (infraredScale D l)) i)).trans_lt hC,
      ((wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs).trans
        (ENNReal.le_tsum (f := fun v => wickJoinedNormAt ((R l).2.2 v) κ b (infraredScale D l)) i)).trans_lt hP⟩
  have hFibre (n : ℕ) : Nonempty (PrintedFixedRatioSignedFibre (T.inherit ζ (j + 1 + n)).term
    ((S.inherit ζ (j + 1 + n)).term ∘ Equiv.cast (T.inherit_index_eq S h ζ (j + 1 + n)))
    (marks n).2) := by
    induction n with
    | zero => exact printedFixedRatioCarryCut_seedFibre D a w z j
    | succ n ih =>
      let d := j + 1 + n
      have hL : k + n = d + 1 := by dsimp only [k, d]; omega
      have hd : j + 3 ≤ d + 2 := by dsimp only [d]; omega
      let Q : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D (d + 1), zero_lt_one.trans_le hb,
        div_pos D.dStar.property (by positivity)⟩
      obtain ⟨S₁⟩ := (hSides (d + 1) (by omega)).1
      have hRoot : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hRate : κ ≤ κ * Real.sqrt (Real.sqrt 2) := le_mul_of_one_le_right hκ.le
        (Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hRoot))
      have hMarked (i : (marks n).1) : ((marks n).2 i).FiniteAt Q.κ Q.ρ Q.s := by
        have hM := (ENNReal.le_tsum i).trans_lt ((hMass n).trans_lt ENNReal.ofReal_lt_top)
        rw [hL] at hM
        exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le Q.scale_pos.le).trans_lt hM
      have hB : T.fresh (d + 1) = S.fresh (d + 1) := by
        simp only [T, S, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
          printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self]
      have hgT : T.pair (d + 1) = g (d + 1) := by
        simp only [T, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
          printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self, g]
      have hgS : S.pair (d + 1) = g (d + 1) := by
        simp only [S, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
          printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self, g]
      have hpT : T.prepare (d + 2) = printedPreparedReceivingRepresentative D (d + 2) :=
        ite_eq_right (Nat.not_lt_of_ge hd)
      have hpS : S.prepare (d + 2) = printedPreparedReceivingRepresentative D (d + 2) :=
        ite_eq_right (Nat.not_lt_of_ge ((Nat.le_succ _).trans hd))
      have H := HF D T S h ζ d Q rfl hκ hκu (S₁.lowerRate hκ.le hRate)
        (hGuard _) (hRes' _) hB hgT hgS hpT hpS (marks n)
        (hGrow (d + 1) (by omega)) hMarked ih
      let nextAt (l : ℕ) : Σ I : Type, I → JetKernel chartCellFermi :=
        let A := R l
        let F := marks n
        let prep := printedPreparedReceivingRepresentative D (l + 1)
        ⟨F.1 ⊕ (JetKernelOneStepCanonicalSelfIndex × F.1) ⊕ SingleMarkBranchIx A.1 F.1,
          Sum.elim (fun m => (F.2 m).normalize (ζ (l + 1)))
            (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf (g l) p.1 (F.2 p.2)).normalize (ζ (l + 1))))
              (fun p => prep (preparedParentMixedBranchTerm (g l) A.2.1 A.2.2 F.2 (ζ (l + 1)) p)))⟩
      have hNext : marks (n + 1) = nextAt (d + 1) := by
        refine (show marks (n + 1) = nextAt (k + n) from ?_).trans (congrArg nextAt hL)
        change (⟨_, _⟩ : Σ I : Type, I → JetKernel chartCellFermi) = ⟨_, _⟩
        congr 1
        funext i
        rcases i with i | (p | p) <;> rfl
      rw [hNext]
      exact H

  refine ⟨hFibre n, ?_⟩
  have hL : k + n = d + 1 := by dsimp only [k, d]; omega
  let Q : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D (d + 1), zero_lt_one.trans_le hb,
    div_pos D.dStar.property (by positivity)⟩
  obtain ⟨S₁⟩ := (hSides (d + 1) (by omega)).1
  have hRoot : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hRate : κ ≤ κ * Real.sqrt (Real.sqrt 2) := le_mul_of_one_le_right hκ.le
    (Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hRoot))
  have hMarked (i : (marks n).1) : ((marks n).2 i).FiniteAt Q.κ Q.ρ Q.s := by
    have hM := (ENNReal.le_tsum i).trans_lt ((hMass n).trans_lt ENNReal.ofReal_lt_top)
    rw [hL] at hM
    exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le Q.scale_pos.le).trans_lt hM
  have hFresh : T.fresh (d + 1) = S.fresh (d + 1) := by
    simp only [T, S, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self]
  obtain ⟨F⟩ := hFibre n
  have H := T.terminalFibre_of_finiteAt S h ζ d Q hκ.le (S₁.lowerRate hκ.le hRate)
    (hRes 1 (by norm_num)) hFresh (marks n) F (hGrow (d + 1) (by omega)) hMarked
  let Terminal (l : ℕ) :=
    let A := R l
    let G := printedFixedRatioTerminalFast (g l) A.2.1
    let P := printedFixedRatioTerminalFast (g l) A.2.2
    let N := printedFixedRatioTerminalMarks (g l) A.2.1 A.2.2 (marks n).2
    Nonempty (PrintedFixedRatioSignedFibre G P N) ∧
    ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
      (∑' i, (G i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
      (∑' i, (P i).normAt κ b (infraredScale D (l + 1))) < ⊤ ∧
      (∀ m, (N m).FiniteAt κ b (infraredScale D (l + 1)))
  have H' : Terminal (d + 1) := by
    refine ⟨H, κ, b, hκ, hb, ?_⟩
    have hM' := hMass n
    rw [hL] at hM'
    exact printedFixedRatioTerminal_norm_finiteness_of_joined D (d + 1) S₁ hκ.le (zero_lt_one.trans_le hb)
      (by
        have H := hRes 1 (by norm_num)
        rwa [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at H)
      (R (d + 1)).2.1 (R (d + 1)).2.2 (marks n).2 hx
      (mul_nonneg hm (Real.rpow_nonneg (by norm_num) _)) hSmallAll (hSidesMass _ (by omega)) hM'
  change Terminal (k + n)
  exact hL.symm ▸ H'

/-- At each later receiver, grouping the marked suffix of the inherited
carry by its original occurrence reproduces the signed difference of
the actual adjacent cuts. The smallness bound is independent of depth.
The two cuts use the same prescribed ratios throughout. -/
theorem printedFixedRatioCarryCut_suffixFibre (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ j n : ℕ,
        let P := printedFixedRatioSchedule D a w z
        let C := printedFixedRatioCenteredCarrySchedule D a w z
        let S := C.mixed P (j + 2)
        let T := C.mixed P (j + 3)
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        let h := (C.mixed_seed_index_eq P rfl (j + 3)).trans
          (C.mixed_seed_index_eq P rfl (j + 2)).symm
        let M := printedPreparedMixedMarkSuffix D (j + 2)
          (printedFixedRatioCarryCutSides D a w z j) (printedFixedRatioReceivingPair D w z)
          (fun l => ζ (l + 1)) (printedFixedRatioCarryCutSeed D a w z j) n
        let d := j + 1 + n
        Nonempty (PrintedFixedRatioSignedFibre (T.inherit ζ d).term
          ((S.inherit ζ d).term ∘ Equiv.cast (T.inherit_index_eq S h ζ d)) M.2) := by
  obtain ⟨ε, hε, H⟩ := printedFixedRatioCarryCut_suffix_and_terminalFibres D
  exact ⟨ε, hε, fun η hη hle a w z ha hw hz j n => (H η hη hle a w z ha hw hz j n).1⟩

end TiltedIsing.Impl.Reference.GMT17Printed
