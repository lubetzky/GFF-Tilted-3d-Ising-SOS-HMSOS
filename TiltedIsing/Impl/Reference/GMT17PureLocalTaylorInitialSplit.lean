-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitial
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSectorTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEvenLog
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic

/-! # Bounded Taylor representative after the first integration

The first-order quartic disappears from the Taylor remainder.
The exact finite potential after the first integration therefore
has an anchored local part and an irrelevant representative with
quadratic activity. This supplies the first restart.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The actual first shell gives a Taylor remainder of order (t^2)
uniform in the grid and volume, with an exact projected local split.
The valence base may be enlarged before choosing the coupling radius. -/
theorem pureLocalPotential_one_taylorSplit_of_small
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
        ∀ t : ℝ, |t| < ε → ∀ {L : ℝ}, 1 ≤ L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) →
        (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) →
        let Y := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L 0 0)
        let Z := siteLogSum C Y
        let I := taylorJetGridAverage N (taylorTrimLinear c0 L 0 false Z)
        scalarPart (P.pureLocalPotential c0 t 1 L) = 0 ∧
        (∀ g, taylorJetDiameterPhysicalActivity L N 1 κ ρ I g ≤
          ENNReal.ofReal (K * t^2 * (L/N)^2)) ∧
        (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
          Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
            ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
        ∃ r : LocalValues,
          projectPureLocalModes (lowShellModes c0 L 1) (P.pureLocalPotential c0 t 1 L) =
            projectPureLocalModes (lowShellModes c0 L 1)
              (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) := by
  let H := Real.pi / c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κ₁, hκ₁, hrestart⟩ := taylorJetDiameterPhysicalActivity_restart_le_of_tail P c0 hc H hH
  obtain ⟨κ₂, ρ₂, hκ₂, hρ₂, htail⟩ := taylorJetDiameterPhysicalActivity_tail_le_of_small P c0 hc
  obtain ⟨ρ₃, ε₃, hρ₃, hε₃, hsum⟩ := summable_taylorJet_log_of_diameterActivity P c0 hc
  let κmax := min κ₁ κ₂
  have hκmax : 0 < κmax := lt_min hκ₁ hκ₂
  -- Fix the trim and activity thresholds at the actual κ before the shell and volume.
  refine ⟨κmax, 1, hκmax, le_rfl, ?_⟩
  intro κ hκ ρ hρ
  obtain ⟨q, B, ρa, _, _, hB, _, hrestartκ⟩ :=
    hrestart κ ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩
  let R := max ρ (max ρa (max ρ₂ ρ₃))
  have hRρ : ρ ≤ R := le_max_left _ _
  have hR : 1 ≤ R := hρ.trans hRρ
  have hRa : ρa ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : ρ₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR₃ : ρ₃ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ε₂, K, hε₂, hK, htailκ⟩ := htail κ ⟨hκ.1, hκ.2.trans (min_le_right _ _)⟩ R hR₂
  let ε := min ε₂ ε₃ / R^4
  have hε : 0 < ε := div_pos (lt_min hε₂ hε₃) (by positivity)
  refine ⟨ε, B*K*R^8, hε, by positivity, ?_⟩
  intro t ht L hL N hN hm hgrid Y C Z I
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let δ := |t| * R^4
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδs : δ ≤ min ε₂ ε₃ := (le_div_iff₀ (by positivity)).mp ht.le
  have hYrep (S) (hh : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) :
      S.card = 4 := by
    apply taylorJetQuartic_card_of_repr_ne_zero N S
    intro hz
    apply hh
    simp only [Y, map_smul, Finsupp.smul_apply, hz, smul_zero]
  have hYe (S) (hS : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) : Even S.card := by
    rw [hYrep S hS]
    decide
  have hY0 : (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 := by
    by_contra h
    have hh := hYrep ∅ h
    simp at hh
  have hYact g : taylorJetDiameterPhysicalActivity L N 0 κ R Y g ≤
      ENNReal.ofReal (δ * (L/N)^2) :=
    taylorJetDiameterPhysicalActivity_quartic_le L N 0 t hκ.1.le (zero_le_one.trans hR) g
  have hz : ‖(0 : ℂ)‖ ≤ 1/2 := by norm_num
  have hSum := hsum R hR₃ κ hκ.1.le (0 : ℂ) hz 0 hLp hN hm Y hY0 hYe
    (fun g => (hYact g).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hδs.trans (min_le_right _ _)) (sq_nonneg _))))
  let T := basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2))
  have hT := htailκ 0 hz 0 hLp hN hm Y hYe δ hδ (hδs.trans (min_le_left _ _)) hYact
  have hζ : ‖(1 : ℂ) - 1‖ ≤ 1/96 := by norm_num
  have hmesh : (L / (2 : ℝ)^(0+1)) / N ≤ H := by
    have hh := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
      (show L ≤ H * (N : ℝ) by simpa only [H, mul_comm] using hm)
    exact (div_le_div_of_nonneg_right (div_le_self hLp.le (by norm_num)) (Nat.cast_nonneg _)).trans hh
  have hzero : siteLogCoefficient C 0 1 = 0 := by
    simp [siteLogCoefficient, TiltedIsing.Impl.RG.gaussianCovarianceJointCumulant,
      TiltedIsing.Impl.RG.gaussianJointCumulant_singleton,
      TiltedIsing.Impl.RG.externalCovarianceFunctional_doubled]
  have hres : siteRescaleEven (1 : ℂ) = (LinearMap.id : Algebra (taylorJetDim N) →ₗ[ℂ] _) := by
    apply (monomialBasis (taylorJetDim N)).ext
    simp [siteRescaleEven, Module.Basis.constr_basis]
  have hact g := hrestartκ R hRa 0 (by simpa using hL) hN hmesh 0 hz 1 hζ
    ((t : ℂ) * ((L : ℂ)/N)^2) 0 0 (by simp)
    (by rw [hzero, map_zero]) (fun S => by simpa only [zero_add] using (hSum S).of_norm)
    0 (K * δ^2 * (L/N)^2) le_rfl (by positivity)
    (fun g => by simp [taylorJetDiameterPhysicalActivity, rootedJetActivity])
    (fun g => by simpa only [zero_add] using hT g) g
  have hact' g : taylorJetDiameterPhysicalActivity L N 1 κ R I g ≤
      ENNReal.ofReal (B*K*R^8 * t^2 * (L/N)^2) := by
    simp only [zero_add, inv_one, hres, LinearMap.id_apply, mul_zero, Nat.zero_add] at hact
    simpa only [I, Z] using (hact g).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by
      dsimp [δ]
      rw [mul_pow, sq_abs]
      ring)))
  have hz₀ := (P.pureLocalConstruction_clauses_zero c0 t).2
  have hC : P.pureLocalStepCovariance c0 t 0 L = P.shellCovariance c0 L 0 0 := by
    rw [pureLocalStepCovariance, hz₀]
  obtain ⟨hvac, r, hr⟩ := P.pureLocalPotential_succ_eq_averagedLocal_of_summable c0 hc t 0 hLp hN hgrid
    (map_zero _) Y (P.splitPureLocalStepInput_zero_eq_taylorQuartic c0 t hLp.ne' hN hgrid)
    (fun a => by simp only [Y, map_smul, taylorJetTranslate_taylorJetQuartic])
    (fun u => by simp only [Y, map_smul, siteScaleBy_taylorJetChiralWeight_taylorJetQuartic])
    (by rw [hC]; exact hSum)
  rw [hC] at hvac hr
  have htrim : taylorTrimLinear c0 L 0 false
      (Z - algebraMap ℂ (Algebra (taylorJetDim N)) ((monomialBasis (taylorJetDim N)).coord ∅ Z)) =
      taylorTrimLinear c0 L 0 false Z := by
    rw [map_sub]
    have hztrim : taylorTrimLinear c0 L 0 false (algebraMap ℂ (Algebra (taylorJetDim N))
        ((monomialBasis (taylorJetDim N)).coord ∅ Z)) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← monomialBasis_empty,
        taylorTrimLinear, Module.Basis.constr_basis, taylorTrimBasisWord]
      simp [taylorTrimWord]
    rw [hztrim, sub_zero]
  have hvac_ne : scalarPart (P.pureLocalStepArgument c0 t 0 L) ≠ 0 := by
    rw [hvac]
    exact Complex.exp_ne_zero _
  refine ⟨scalarPart_logNormalized hvac_ne, ?_, ?_, ?_⟩
  · intro g
    apply le_trans _ (hact' g)
    unfold taylorJetDiameterPhysicalActivity rootedJetActivity
    refine Finset.sum_le_sum fun S _ => ?_
    refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hρ) hRρ _)
  · exact taylorJetGridAverage_irrelevant_of_support _
      (taylorTrimLinear_irrelevant_of_even c0 L 0 Z (fun S hS =>
        siteLogSum_even_of_even C Y (by simpa only [Module.Basis.coord_apply] using hYe) S
          (by simpa only [Module.Basis.coord_apply] using hS)))
  · refine ⟨r, ?_⟩
    simpa only [htrim, I, C, Z] using hr

end TiltedIsing.Impl.Reference.GMT20Parameters
