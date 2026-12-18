-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import Mathlib.Tactic

/-! # Uniform Taylor norm bound for a restart with a finite local correction

The prescribed endpoint and the finite correction are charged to the
quadratic tail. The carry uses only the previous irrelevant activity.
All thresholds and norm constants are chosen before the shell index.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem siteRescaleEven_eq_smul_of_card {d s : ℕ} (a : ℂ) (Y : Algebra d)
    (hY : ∀ S, (monomialBasis d).repr Y S ≠ 0 → S.card = s) :
    siteRescaleEven a Y = a^(s/2) • Y := by
  apply (monomialBasis d).ext_elem
  intro S
  rw [repr_siteRescaleEven, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hS : (monomialBasis d).repr Y S = 0
  · rw [hS, mul_zero, mul_zero]
  · rw [hY S hS]

private theorem localQuadratic_repr_card (N : ℕ) (r : LocalValues)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorJetLocalQuadratic N r.nu r.grad) S ≠ 0) :
    S.card = 2 := by
  by_contra hn
  have hp (s s' : TaylorJetSite N) :
      (monomialBasis (taylorJetDim N)).coord S
        (taylorJetGenerator N true s * taylorJetGenerator N false s') = 0 := by
    let v : Fin 2 → GeneratorSpace (taylorJetDim N) :=
      ![whiteVector (taylorJetEquiv N s), blackVector (taylorJetEquiv N s')]
    simpa only [ιMulti_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, taylorJetGenerator,
      Bool.false_eq_true, ite_true, ite_false] using (coord_ιMulti_eq_zero_of_card_ne v hn)
  apply hS
  rw [← Module.Basis.coord_apply]
  simp only [taylorJetLocalQuadratic, map_sum, map_smul, map_add, mul_add,
    mul_smul_comm, hp, smul_zero, add_zero, Finset.sum_const_zero]

/-- The order-one term of the actual rescaled finite local correction
lies in the kernel of the irrelevant projection. -/
theorem taylorTrimLinear_one_rescaled_localPolynomial_eq_zero
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (z a : ℂ) (r : LocalValues) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    taylorTrimLinear c0 L k false
      (siteLogCoefficient C (siteRescaleEven a (taylorJetLocalPolynomial L N r)) 1) = 0 := by
  intro C
  let Q := taylorJetQuartic N
  let M := taylorJetLocalQuadratic N r.nu r.grad
  let u := P.taylorJetGram c0 L N k z false ∘ (taylorJetEquiv N).symm
  let v := P.taylorJetGram c0 L N k z true ∘ (taylorJetEquiv N).symm
  have hgram (i j : Fin (taylorJetDim N)) : C i j = ⟪u i,v j⟫_ℂ := by
    simpa only [C, u, v, Function.comp_apply, Equiv.apply_symm_apply] using
      (P.taylorJetCov_eq_inner c0 hL.ne' N k z ((taylorJetEquiv N).symm i) ((taylorJetEquiv N).symm j))
  let γ := (∑ i, ‖u i‖) + ∑ i, ‖v i‖
  have hu i : ‖u i‖ ≤ γ := (Finset.single_le_sum (fun j _ => norm_nonneg (u j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hv i : ‖v i‖ ≤ γ := (Finset.single_le_sum (fun j _ => norm_nonneg (v j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hM := taylorTrimLinear_one_localQuadratic_eq_zero c0 L k C u v hgram hu hv r.nu r.grad
  have hQ := taylorTrimLinear_taylorJetQuartic_eq_zero c0 L N k
  have hlin (X Y : Algebra (taylorJetDim N)) (b d : ℂ) :
      siteLogCoefficient C (b • X + d • Y) 1 =
        b • siteLogCoefficient C X 1 + d • siteLogCoefficient C Y 1 := by
    simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  have hres : siteRescaleEven a (taylorJetLocalPolynomial L N r) =
      (((L : ℂ)/N)^2 * a) • M + (((L : ℂ)/N)^2 * (r.quartic * a^2)) • Q := by
    simp only [taylorJetLocalPolynomial, map_smul, map_add, M, Q]
    rw [siteRescaleEven_eq_smul_of_card (s := 2) a _ (localQuadratic_repr_card N r),
      siteRescaleEven_eq_smul_of_card (s := 4) a _ (taylorJetQuartic_card_of_repr_ne_zero N)]
    simp only [Nat.reduceDiv, pow_one, smul_add, smul_smul]
  rw [hres, hlin, P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k z,
    map_add, map_smul, map_smul, hM, hQ, smul_zero, smul_zero, add_zero]

/-- The exact Taylor restart, including a small local correction
whose contracted linear term is removed by localization, has a strict
linear carry and a quadratic bound on all nonlinear terms. -/
theorem taylorJetDiameterPhysicalActivity_restart_le_of_small
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
          ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
          L ≤ N * (Real.pi / c0) → ∀ z : ℂ, ‖z‖ ≤ 1/2 →
          ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 →
          ∀ (t : ℝ) (V W : Algebra (taylorJetDim N)),
          (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 →
            Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card ∧ 2 ≤ S.card) →
          ∀ δ e : ℝ, 0 ≤ δ → 0 ≤ e → δ + |t| * ρ^4 + e ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (e*(L/N)^2)) →
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let Y := (V + W) + ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
          taylorTrimLinear c0 L k false (siteLogCoefficient C W 1) = 0 →
          (∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
              (siteLogCoefficient C Y n)‖) ∧
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
              (taylorTrimLinear c0 L k false (siteLogSum C Y)))) g ≤
            ENNReal.ofReal ((q*δ + B*(δ + |t| * ρ^4 + e)^2)*(L/N)^2) := by
  let H := Real.pi / c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κ₁,hκ₁,hstep⟩ := taylorJetDiameterPhysicalActivity_restart_le_of_tail P c0 hc H hH
  obtain ⟨κ₂,ρ₂,hκ₂,_,htail⟩ := taylorJetDiameterPhysicalActivity_tail_le_of_small P c0 hc
  obtain ⟨ρ₃,ε₃,hρ₃,hε₃,hsum⟩ := summable_taylorJet_log_of_diameterActivity P c0 hc
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hκ
  obtain ⟨q,B,ρ₁,hq,hq1,hB,hρ₁,hstep⟩ := hstep κ ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩
  let R := max ρ₁ (max ρ₂ ρ₃)
  refine ⟨R, hρ₁.trans (le_max_left _ _), ?_⟩
  intro ρ hρ
  have hρ₂ : ρ₂ ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have hρ₃ : ρ₃ ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  have hρ₀ : 1 ≤ ρ := hρ₁.trans ((le_max_left _ _).trans hρ)
  obtain ⟨ε,K,hε,hK,htail⟩ := htail κ ⟨hκ.1,hκ.2.trans (min_le_right _ _)⟩ ρ hρ₂
  refine ⟨min ε ε₃,q,B*K,lt_min hε hε₃,hq,hq1,mul_pos hB hK,?_⟩
  intro k L hL N hN hm z hz ζ hζ t V W hV hW δ e hδ he hsmall hVm hWm C Y hWtrim
  let Q := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
  let u := δ + |t| * ρ^4 + e
  let cell := (L/N)^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hLp : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hmesh : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    have hg := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [mul_comm] using hm)
    exact (div_le_div_of_nonneg_right
      (div_le_self hLp.le (one_le_pow₀ (by norm_num))) (Nat.cast_nonneg _)).trans hg
  have hYsupp S (hn : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card := by
    by_contra h
    have hV₀ : (monomialBasis (taylorJetDim N)).repr V S = 0 := by
      by_contra hv
      exact h ⟨(hV S hv).1,(hV S hv).2.1⟩
    have hW₀ : (monomialBasis (taylorJetDim N)).repr W S = 0 := by
      by_contra hw
      exact h (hW S hw)
    have hQ₀ : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S = 0 := by
      by_contra hq
      apply h
      rw [taylorJetQuartic_card_of_repr_ne_zero N S hq]
      decide
    exact hn (by simp [Y, hV₀, hW₀, hQ₀])
  have hY₀ : (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 := by
    by_contra h
    have := (hYsupp ∅ h).2
    simp at this
  have hYm g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (u*cell) := by
    have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ.1.le (zero_le_one.trans hρ₀) g
    refine (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ (V+W) Q g).trans ?_
    refine (add_le_add ((taylorJetDiameterPhysicalActivity_add_le L N k κ ρ V W g).trans
      (add_le_add (hVm g) (hWm g))) hQ).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply congrArg ENNReal.ofReal
    dsimp [u,cell]
    ring
  have hYeven S (h : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) := (hYsupp S h).1
  have hs := hsum ρ hρ₃ κ hκ.1.le z hz k hLp hN hm Y hY₀ hYeven fun g =>
    (hYm g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (hsmall.trans (min_le_right _ _)) (sq_nonneg _)))
  have ht := htail z hz k hLp hN hm Y hYeven u hu (hsmall.trans (min_le_left _ _)) hYm
  refine ⟨hs, fun g => ?_⟩
  have hb := hstep ρ ((le_max_left _ _).trans hρ) k hL hN hmesh z hz ζ hζ
    ((t : ℂ) * ((L : ℂ)/N)^2) V W hV hWtrim (fun S => (hs S).of_norm)
    (δ*cell) (K*u^2*cell) (by dsimp [cell]; positivity) (by dsimp [cell]; positivity) hVm ht g
  refine hb.trans_eq ?_
  apply congrArg ENNReal.ofReal
  dsimp [u,cell]
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
