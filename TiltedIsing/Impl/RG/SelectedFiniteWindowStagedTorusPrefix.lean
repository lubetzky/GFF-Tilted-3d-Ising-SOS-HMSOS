-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingGuard
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun

/-! # Physical-period grouped winding through the joint stop -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The physical-period grouped trajectory starts at the given compensated
seed. Each guarded cut constructs its signed successor and pays the
winding defect on one coupling disc. -/
theorem selectedFiniteWindow_stagedOrdinaryWindingStep_of_seed_and_groupedPlaneBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧
      ∀ κ A Bseed cseed : ℝ, 0 < κ → κ ≤ κ₀ → 0 < A → 0 ≤ Bseed → 0 < cseed →
        ∃ B Q c d C : ℝ, 0 ≤ B ∧ 0 ≤ Q ∧ 0 < c ∧ 0 < d ∧ 0 < C ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g ρ L : ℝ)
          (hL : 0 < L) (N : ℕ) (uZero : ∀ q : SectorWord 0, VM q.1 0)
          (v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (Kq : ℝ),
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          16*Real.sqrt Γ ≤ ρ → 0 < |g| → |g| < d →
          StagedOrdinarySeedWinding w g κ ρ Bseed cseed (fun _ => uZero) v →
          StagedOrdinaryGroupedPlaneBudget w g (κ+η) ρ A Kq v →
          ∃ u, u 0 = uZero ∧ StagedOrdinaryWindingStep w g κ ρ B Q c u v ∧
            (∑ j ∈ Finset.range (jointStop w), stagedOrdinaryInputDefect w κ ρ u v j) ≤
              ENNReal.ofReal (C*B* |g|) ∧
            ∀ j, j+1 < jointStop w → StagedOrdinaryAuxiliaryStep w g L hL j (u j) (u (j+1)) := by
  classical
  obtain ⟨Γ,κ₀,η,c₀,hΓ,hκ₀,hη,hηcap,hc₀,Hguard⟩ :=
    finiteWindow_stagedOrdinaryWinding_and_torusFibre_of_planeMass P ηmax hηmax
  refine ⟨Γ,κ₀,η,hΓ,hκ₀,hη,hηcap,?_⟩
  intro κ A Bseed cseed hκ hκcap hA hBseed hcseed
  obtain ⟨Q,K,θ,hQ,hK,hθ,Hguard⟩ := Hguard κ hκ hκcap
  let B := max Bseed (K*A)
  let c := min cseed c₀
  have hc : 0 < c := lt_min hcseed hc₀
  have hB : 0 ≤ B := hBseed.trans (le_max_left ..)
  obtain ⟨C,hC,Hsum⟩ := stagedOrdinaryWindingStep_and_sum_of_guarded Q c hQ hc
  let H := 6*θ.toReal*(A+C*B)
  let d := 1/(2*(1+H))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨B,Q,c,d,C,hB,hQ,hc,hd,hC,?_⟩
  intro i g ρ L hL N uZero v Kq w hρ hg₀ hg hSeed hPlane
  let b := ENNReal.ofReal (A* |g|)
  let bound := ENNReal.ofReal (C*B* |g|)
  let price := ENNReal.ofReal ((A+C*B)* |g|)
  let Table := ∀ q : SectorWord 0, VM q.1 0
  let Defect (j : ℕ) (u : Table) := stagedOrdinaryInputDefect w κ ρ (fun _ => u) v j
  let force (j : ℕ) := ENNReal.ofReal (B* |g| *Real.exp
    (-c*Real.sqrt (stagedScale j*(packet7InitialRadius w.D/2*L))))
  have hPrice : b+bound = price := by
    dsimp only [b,bound,price]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hSmall : θ*(6*price) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hNum : |g| * (2*(1+H)) ≤ 1 := (le_div_iff₀ (by dsimp only [H]; positivity)).mp hg.le
    have hHd : H* |g| ≤ 1/2 := by nlinarith only [hNum,hg₀]
    have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    dsimp only [price]
    rw [← ENNReal.ofReal_toReal hθ.ne, ← ENNReal.ofReal_ofNat 6,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hHalf]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = H* |g| := by dsimp only [H]; ring
      _ ≤ _ := hHd
  have hAdvance (j : ℕ) (u : Table) (hj : j+1 < jointStop w) (hBound : Defect j u ≤ bound) :
      ∃ u', StagedOrdinaryAuxiliaryStep w g L hL j u u' ∧
        Defect (j+1) u' ≤ ENNReal.ofReal Q * Defect j u + force j := by
    obtain ⟨hMass,q,pure,_,_,_,_,hPrefix,_,hPlaneStep⟩ := hPlane
    have hj₀ := (Nat.lt_succ_self j).trans hj
    have hz := (hPrefix j hj₀).2.1
    have hz' := (hPrefix (j+1) hj).2.1
    have hDiv := norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz')
    have hζ : 1 + zAt w g (j+1) ≠ 0 := by
      intro he
      have hzEq : zAt w g (j+1) = -1 := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using he)
      rw [hzEq,norm_neg,norm_one] at hz'
      norm_num at hz'
    have hb : 0 < b := ENNReal.ofReal_pos.mpr (mul_pos hA hg₀)
    have he : b+Defect j u ≤ price := (add_le_add le_rfl hBound).trans_eq hPrice
    have he₀ : b+Defect j u ≠ 0 := (hb.trans_le le_self_add).ne'
    have heFin := he.trans_lt (show price < ⊤ from ENNReal.ofReal_lt_top)
    have heSmall := (mul_le_mul' le_rfl (mul_le_mul' le_rfl he)).trans hSmall
    obtain ⟨hZero,hPlaneMass⟩ := hMass j hj₀
    obtain ⟨⟨u',hFibre⟩,_⟩ := Hguard i g ρ L hL N j (fun _ => u) v b hρ hj₀
      (hz.trans_lt (by norm_num)) he₀ heFin heSmall hZero hPlaneMass hζ hDiv
    let U (k : ℕ) := if k = j then u else u'
    have hIn : U j = u := if_pos rfl
    have hOut : U (j+1) = u' := if_neg (Nat.succ_ne_self j)
    have hDef (k : ℕ) : stagedOrdinaryInputDefect w κ ρ U v k = Defect k (U k) := rfl
    have hDefIn : stagedOrdinaryInputDefect w κ ρ U v j = Defect j u := (hDef j).trans (congrArg (Defect j) hIn)
    have hCut := (Hguard i g ρ L hL N j U v b hρ hj₀ (hz.trans_lt (by norm_num))
      (by change b + stagedOrdinaryInputDefect w κ ρ U v j ≠ 0; rwa [hDefIn])
      (by change b + stagedOrdinaryInputDefect w κ ρ U v j < ⊤; rwa [hDefIn])
      (by change θ*(6*(b + stagedOrdinaryInputDefect w κ ρ U v j)) ≤ _; rwa [hDefIn])
      hZero hPlaneMass hζ hDiv).2
    have ht : StagedOrdinaryAuxiliaryStep w g L hL j (U j) (U (j+1)) := by
      rw [hIn,hOut]
      exact hFibre
    have hp := (hPlaneStep j hj).2.2.1
    have h := hCut ht hp
    change stagedOrdinaryInputDefect w κ ρ U v (j+1) ≤
      ENNReal.ofReal Q * stagedOrdinaryInputDefect w κ ρ U v j +
        ENNReal.ofReal (Real.exp (-c₀*Real.sqrt (stagedScale j*(packet7InitialRadius w.D/2*L)))) *
          ENNReal.ofReal K * b at h
    rw [hDef (j+1),hOut,hDefIn] at h
    refine ⟨u',hFibre,h.trans (add_le_add le_rfl ?_)⟩
    dsimp only [b,force]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K*A)* |g| *Real.exp (-c₀*Real.sqrt (stagedScale j*(packet7InitialRadius w.D/2*L))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) hg₀.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
          (Real.sqrt_nonneg _))) (Real.exp_pos _).le (by positivity)
  let next (j : ℕ) (u : Table) : Table :=
    if h : j+1 < jointStop w ∧ Defect j u ≤ bound then (hAdvance j u h.1 h.2).choose else 0
  let u : ℕ → Table := Nat.rec uZero next
  have hNext (j : ℕ) (hj : j+1 < jointStop w) (hBound : Defect j (u j) ≤ bound) :
      StagedOrdinaryAuxiliaryStep w g L hL j (u j) (u (j+1)) ∧
      Defect (j+1) (u (j+1)) ≤ ENNReal.ofReal Q * Defect j (u j) + force j := by
    change StagedOrdinaryAuxiliaryStep w g L hL j (u j) (next j (u j)) ∧
      Defect (j+1) (next j (u j)) ≤ ENNReal.ofReal Q * Defect j (u j) + force j
    simpa only [next,dite_eq_left (show j+1 < jointStop w ∧ Defect j (u j) ≤ bound from ⟨hj,hBound⟩)]
      using (hAdvance j (u j) hj hBound).choose_spec
  have hSeed' : StagedOrdinarySeedWinding w g κ ρ B c u v := by
    refine hSeed.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) hg₀.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..))
        (Real.sqrt_nonneg _))) (Real.exp_pos _).le (by positivity)
  obtain ⟨hWinding,hSum⟩ := Hsum w g κ ρ B hB u v hSeed' (fun j hj hBound => (hNext j hj hBound).2)
  refine ⟨u,rfl,hWinding,hSum,?_⟩
  intro j hj
  apply (hNext j hj ?_).1
  exact (Finset.single_le_sum (f := stagedOrdinaryInputDefect w κ ρ u v) (fun _ _ => bot_le)
    (Finset.mem_range.mpr ((Nat.lt_succ_self j).trans hj))).trans hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
