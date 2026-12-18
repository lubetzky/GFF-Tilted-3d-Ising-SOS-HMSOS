-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeFirstStepCorrection
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.InfraredCovarianceGram
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Tactic

/-! # The differentiated Gram realization of the fixed-scale correction -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

private theorem fixedJet_phase_norm (α : Fin 4) (q : ℂ) (x : ℤ × ℤ) :
    ‖jetShellPhase α q (jetShellSite x)‖ = 1 := by
  simpa only [jetShellPhase, mul_comm Complex.I] using
    Complex.norm_exp_ofReal_mul_I (jetLabelSign α * inner ℝ q (jetShellSite x))

private theorem fixedJet_memLp
    {f u : ℂ → ℂ} (hf : Integrable f) (hu : Continuous u)
    (h : Integrable (fun q => ‖u q‖^2 * ‖f q‖)) :
    MemLp (fun q => conj (u q) * infraredGramLeft (f q)) 2 volume ∧
      MemLp (fun q => u q * infraredGramRight (f q)) 2 volume := by
  have ⟨hL,hR⟩ := infraredGramFactor_memLp hf
  constructor
  · apply (memLp_two_iff_integrable_sq_norm
      ((continuous_star.comp hu).aestronglyMeasurable.mul hL.aestronglyMeasurable)).2
    simpa only [Pi.mul_apply, Function.comp_apply, norm_mul, norm_star, (infraredGramFactor_norms _).1, mul_pow,
      Real.sq_sqrt (norm_nonneg _)] using h
  · apply (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable.mul hR.aestronglyMeasurable)).2
    simpa only [Pi.mul_apply, norm_mul, (infraredGramFactor_norms _).2, mul_pow,
      Real.sq_sqrt (norm_nonneg _)] using h

private theorem fixedJet_blackLabel (α : Fin 4) (h : α.val % 2 = 0) :
    α = jetBlackLabel (infraredLabelFlavor α) := by
  fin_cases α <;> simp [infraredLabelFlavor,jetBlackLabel] at h ⊢

private theorem fixedJet_whiteLabel (α : Fin 4) (h : α.val % 2 = 1) :
    α = jetWhiteLabel (infraredLabelFlavor α) := by
  fin_cases α <;> simp [infraredLabelFlavor,jetWhiteLabel] at h ⊢

private theorem fixedJet_blackFlavor (w : Fin 2) :
    infraredLabelFlavor (jetBlackLabel w) = w := by
  apply Fin.ext
  simp [infraredLabelFlavor,jetBlackLabel] <;> omega

private theorem fixedJet_single_inner (i j : Fin 2) (X Y : Lp ℂ 2 (volume : Measure ℂ)) :
    ⟪(PiLp.single 2 i X : PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 (volume : Measure ℂ))),
        PiLp.single 2 j Y⟫_ℂ = if i = j then ⟪X,Y⟫_ℂ else 0 := by
  classical
  rw [PiLp.inner_apply]
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp [PiLp.single_apply]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [PiLp.single_apply,h]
    · simp [PiLp.single_apply,hk]

/-- One Hilbert space realizes all color, flavor and derivative labels of the
fixed-scale correction. Both vectors have the shell-scaled degree reserve
at the actual `dStar`. The annulus's radius need not equal that of the first
native shell. §5.4.1 [`sec:infrared-scales`]. -/
theorem nativeFirstStepCorrection_jetGram
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2*A.shell.dStar.val*‖A.A.symm.toContinuousLinearMap‖ ≤ d) :
    let g := sourceRGShellPairing A (nativeFirstStepCorrectionSymbol d A)
    let H := PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 (volume : Measure ℂ))
    let s := A.shell.dStar.val
    ∃ cΓ > 0, ∃ L R : JetLeg × (ℤ × ℤ) → H,
      (∀ l m, g.value l m = ⟪L l,R m⟫_ℂ) ∧
      (∀ l, ‖L l‖ ≤ Real.sqrt (cΓ*s) * s^l.1.2.order) ∧
      (∀ l, ‖R l‖ ≤ Real.sqrt (cΓ*s) * s^l.1.2.order) := by
  intro g H s
  let G := nativeFirstStepCorrectionSymbol d A
  let f (w : Fin 2) := jetShellInverseDensity 1 (G w)
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hreg := nativeFirstStepCorrectionSymbol_regular w d hd hboundary hsep A hD hp₀ hp₁ hmargin
  have hf (w : Fin 2) : Continuous (f w) := by
    unfold f jetShellInverseDensity
    exact continuous_const.mul ((hreg w).1.continuous.comp e.continuous)
  have hcompact (w : Fin 2) : HasCompactSupport (f w) := by
    have hh : HasCompactSupport (fun q : ℂ => G w (q.re,q.im)) :=
      (hreg w).2.comp_homeomorph e
    unfold f jetShellInverseDensity
    simp only [one_mul]
    exact hh.mul_left (f := fun _ : ℂ => (((2*Real.pi)^2 : ℝ)⁻¹ : ℂ))
  let P (l : JetLeg) (q : ℂ) := jetLegMultiplier l.1 l.2 (q.re,q.im)
  let u (l : JetLeg × (ℤ × ℤ)) (q : ℂ) :=
    jetShellPhase l.1.1 q (jetShellSite l.2) * P l.1 q
  have hP (l : JetLeg) : Continuous (P l) :=
    (jetLegMultiplier_contDiff l.1 l.2).continuous.comp e.continuous
  have hu (l : JetLeg × (ℤ × ℤ)) : Continuous (u l) := by
    apply Continuous.mul _ (hP l.1)
    unfold jetShellPhase
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))))
  have huNorm (l : JetLeg × (ℤ × ℤ)) (q : ℂ) : ‖u l q‖ = ‖P l.1 q‖ := by
    rw [show u l q = _ from rfl, norm_mul, fixedJet_phase_norm, one_mul]
  let moment (l : JetLeg) := ∫ q : ℂ, ‖P l q‖^2 * ‖f (infraredLabelFlavor l.1) q‖
  have hmoment (l : JetLeg) : Integrable (fun q : ℂ => ‖P l q‖^2 * ‖f (infraredLabelFlavor l.1) q‖) :=
    (((hP l).norm.pow 2).mul (hf _).norm).integrable_of_hasCompactSupport
      ((hcompact _).norm.mul_left)
  let lDen (l : JetLeg × (ℤ × ℤ)) (q : ℂ) := conj (u l q) * infraredGramLeft (f (infraredLabelFlavor l.1.1) q)
  let rDen (l : JetLeg × (ℤ × ℤ)) (q : ℂ) := u l q * infraredGramRight (f (infraredLabelFlavor l.1.1) q)
  have hLp (l : JetLeg × (ℤ × ℤ)) : MemLp (lDen l) 2 volume ∧ MemLp (rDen l) 2 volume :=
    fixedJet_memLp ((hf _).integrable_of_hasCompactSupport (hcompact _)) (hu l)
      (by simpa only [huNorm] using hmoment l.1)
  let LL (l : JetLeg × (ℤ × ℤ)) := (hLp l).1.toLp (lDen l)
  let RR (l : JetLeg × (ℤ × ℤ)) := (hLp l).2.toLp (rDen l)
  let L (l : JetLeg × (ℤ × ℤ)) : H :=
    if l.1.1.val % 2 = 0 then PiLp.single 2 (infraredLabelFlavor l.1.1) (LL l) else 0
  let R (l : JetLeg × (ℤ × ℤ)) : H :=
    if l.1.1.val % 2 = 1 then PiLp.single 2 (infraredLabelFlavor l.1.1) (RR l) else 0
  have hmoment_pos (l : JetLeg) : 0 ≤ moment l := integral_nonneg (fun _ => by positivity)
  have hLL (l : JetLeg × (ℤ × ℤ)) : ‖LL l‖^2 = moment l.1 := by
    rw [infraredGram_toLp_norm_sq]
    simp only [lDen,norm_mul,Complex.norm_conj,huNorm,(infraredGramFactor_norms _).1,mul_pow,
      Real.sq_sqrt (norm_nonneg _),moment]
  have hRR (l : JetLeg × (ℤ × ℤ)) : ‖RR l‖^2 = moment l.1 := by
    rw [infraredGram_toLp_norm_sq]
    simp only [rDen,norm_mul,huNorm,(infraredGramFactor_norms _).2,mul_pow,
      Real.sq_sqrt (norm_nonneg _),moment]
  have hs : 0 < s := A.shell.dStar.property
  let B := 1 + ∑ l : JetLeg, Real.sqrt (moment l) / s^l.2.order
  have hB : 0 < B := by dsimp [B]; positivity
  let cΓ := B^2/s
  have hcΓ : 0 < cΓ := by dsimp [cΓ]; positivity
  have hscale : Real.sqrt (cΓ*s) = B := by dsimp [cΓ]; rw [div_mul_cancel₀ _ hs.ne',Real.sqrt_sq hB.le]
  have hbnd (l : JetLeg) : Real.sqrt (moment l) ≤ B*s^l.2.order := by
    apply (div_le_iff₀ (pow_pos hs _)).1
    refine (Finset.single_le_sum (f := fun j : JetLeg => Real.sqrt (moment j) / s^j.2.order)
      (fun j _ => by positivity) (Finset.mem_univ l)).trans ?_
    dsimp [B]
    linarith
  refine ⟨cΓ,hcΓ,L,R,?_,?_,?_⟩
  · intro l m
    change jetKernelOneStepShellPairing (jetShellMultiplierJets f) l m = ⟪L l,R m⟫_ℂ
    by_cases hl : l.1.1.val % 2 = 0
    · by_cases hr : m.1.1.val % 2 = 1
      · simp only [L,R,hl,hr,ite_true,jetKernelOneStepShellPairing,true_and]
        rw [fixedJet_single_inner]
        split_ifs with hw
        swap
        · rfl
        rw [L2.inner_def]
        unfold jetShellMultiplierJets
        apply integral_congr_ae
        filter_upwards [(hLp l).1.coeFn_toLp, (hLp m).2.coeFn_toLp] with q hqₗ hqᵣ
        rw [show (LL l : ℂ → ℂ) q = lDen l q from hqₗ,
          show (RR m : ℂ → ℂ) q = rDen m q from hqᵣ,RCLike.inner_apply']
        let w := infraredLabelFlavor l.1.1
        have hb : l.1.1 = jetBlackLabel w := fixedJet_blackLabel l.1.1 hl
        have hwhite : m.1.1 = jetWhiteLabel w :=
          (fixedJet_whiteLabel m.1.1 hr).trans (congrArg jetWhiteLabel hw.symm)
        simp only [lDen,rDen,map_mul,Complex.conj_conj,← hw]
        have hfactor := infraredGramFactor_inner (f w q)
        calc
          _ = (u l q * u m q) * f w q := by
            simp only [u,P,hb,hwhite,fixedJet_blackFlavor]
            rw [← jetShellPhase_black_white w q l.2 m.2]
            ring
          _ = (u l q * u m q) *
              (conj (infraredGramLeft (f w q)) * infraredGramRight (f w q)) :=
            congrArg (fun t => (u l q * u m q) * t) hfactor.symm
          _ = _ := by ring
      · simp [R,hr,jetKernelOneStepShellPairing]
    · simp [L,hl,jetKernelOneStepShellPairing]
  · intro l
    rw [hscale]
    by_cases h : l.1.1.val % 2 = 0
    · simp only [L,if_pos h]
      rw [PiLp.norm_single 2 (fun _ : Fin 2 => Lp ℂ 2 (volume : Measure ℂ))]
      exact ((Real.le_sqrt (norm_nonneg _) (hmoment_pos _)).2 (hLL l).le).trans (hbnd l.1)
    · simpa only [L,if_neg h,norm_zero] using mul_nonneg hB.le (pow_nonneg hs.le l.1.2.order)
  · intro l
    rw [hscale]
    by_cases h : l.1.1.val % 2 = 1
    · simp only [R,if_pos h]
      rw [PiLp.norm_single 2 (fun _ : Fin 2 => Lp ℂ 2 (volume : Measure ℂ))]
      exact ((Real.le_sqrt (norm_nonneg _) (hmoment_pos _)).2 (hRR l).le).trans (hbnd l.1)
    · simpa only [R,if_neg h,norm_zero] using mul_nonneg hB.le (pow_nonneg hs.le l.1.2.order)

end TiltedIsing.Impl.RG.Weak51

