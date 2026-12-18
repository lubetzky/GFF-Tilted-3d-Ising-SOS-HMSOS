-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorStepRecurrence
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedOnsite
import Mathlib.Tactic

/-! # Common-grid shell estimate for the ordered signed recurrence

Compare the torus and planar restarts at the same complete reference
input. The actual and reference inputs belong in the response term.
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Anchor each nonempty support at the position of its least generator. -/
@[expose] def taylorCommonGridAnchor (L : ℝ) (N k : ℕ) (r : ℕ)
    (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (i : Fin (r+1)) : ℝ × ℝ :=
  if h : (U i).Nonempty then
    (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite ((U i).min' h)))).position
  else 0

/-- The common-grid planar restart uses the planar connected coefficients
at the complete input, then undoes field scaling before ordered trimming. -/
@[expose] def taylorOrderedPlanarRestart (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (z ζ : ℂ) (Y : Algebra (taylorJetDim N)) : Algebra (taylorJetDim N) :=
  let f := taylorJetGeneratorScale N k
  let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r (siteScaleBy f Y)
    (taylorCommonGridAnchor L N k r)
  taylorJetGridAverage N (siteRescaleEven ζ⁻¹
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
      (siteScaleBy (fun i => (f i)⁻¹) (basisTsum (monomialBasis (taylorJetDim N)) Q))))

/-- The shell field holds for these two restarts once the complete reference
input satisfies the stronger activity bound. The constants precede the
choice of mesh, scale, history, and torus size. -/
theorem taylorCommonGridShell_le_of_strongActivity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ : ℝ, 1 ≤ 7*ρ/8 →
      ∃ b R ε B : ℝ, 0 < b ∧ b ≤ κ ∧ 1 ≤ R ∧ 0 < ε ∧ 0 < B ∧
        ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ, ∀ {z ζ : ℂ},
          ‖z‖ ≤ 1/2 → ‖ζ-1‖ ≤ 1/96 → (2 : ℝ)^k ≤ L → (L / (2 : ℝ)^k) / N ≤ H →
          ∀ (Y : Algebra (taylorJetDim N)),
          (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ R Y g ≤ ENNReal.ofReal (ε*(L/N)^2)) →
          (∀ S, Summable fun r => ‖(monomialBasis (taylorJetDim N)).coord S
            (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
              (P.shellCovariance c0 L k z)) Y r)‖) →
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) b ρ
            (P.taylorOrderedSignedRestart c0 L N k z ζ Y -
              P.taylorOrderedPlanarRestart c0 L N k z ζ Y) g ≤
              ENNReal.ofReal ((B * ((2 : ℝ)^(k+1) / L)^2) * (L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ := P.taylorJetDiameterPhysicalActivity_planarRestart_le_of_small c0 hc hH
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ ρ hρ
  obtain ⟨b,R,ε,B,hb,hbκ,hR,hε,hB,hstep⟩ := hstep κ hκ ρ hρ
  refine ⟨b,R,ε,B*ε,hb,hbκ,hR,hε,mul_pos hB hε,?_⟩
  intro L hL N hN k z ζ hz hζ hsize hm Y hY hact hsum g
  have hanchor r U i (hi : (U i).Nonempty) :
      taylorCommonGridAnchor L N k r U i ∈ (U i).image (fun g =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position) := by
    rw [taylorCommonGridAnchor, dite_eq_left hi]
    exact Finset.mem_image_of_mem _ (Finset.min'_mem _ _)
  have h := (hstep hL hN k hz hζ hsize hm Y hY hε.le le_rfl hact
    (taylorCommonGridAnchor L N k) hanchor hsum).2 g
  have hdiff :
      P.taylorOrderedSignedRestart c0 L N k z ζ Y - P.taylorOrderedPlanarRestart c0 L N k z ζ Y =
        taylorJetGridAverage N (siteRescaleEven ζ⁻¹
          (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
            (siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
              (P.shellCovariance c0 L k z)) Y -
              siteScaleBy (fun i => (taylorJetGeneratorScale N k i)⁻¹)
                (basisTsum (monomialBasis (taylorJetDim N))
                  (fun r => P.taylorSupportPlanarOrder c0 L N k z r
                    (siteScaleBy (taylorJetGeneratorScale N k) Y) (taylorCommonGridAnchor L N k r)))))) := by
    simp only [taylorOrderedSignedRestart, taylorOrderedPlanarRestart, map_sub]
  rw [hdiff]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show B*ε / (L / (2 : ℝ)^k)^2 = (B*ε) * ((2 : ℝ)^k/L)^2 by
    field_simp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB.le hε.le)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ hL.le
  rw [pow_succ]
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

/-- At a shared finite local correction and quartic insertion the complete
input difference equals the irrelevant difference. The response coefficient
is strictly below one when both complete inputs are sufficiently small. -/
theorem taylorCommonGridResponse_le_of_sharedLocal
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin, ∃ δ q : ℝ,
        0 < δ ∧ 0 < q ∧ q < 1 ∧
        ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
          L ≤ N * (Real.pi/c0) → ∀ {z ζ : ℂ}, ‖z‖ ≤ 1/2 → ‖ζ-1‖ ≤ 1/96 →
          ∀ (f : ℂ) (r : LocalValues) (V V' : Algebra (taylorJetDim N)),
          let W := siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N r)
          let Y := V + W + f • taylorJetQuartic N
          let Y' := V' + W + f • taylorJetQuartic N
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let b := monomialBasis (taylorJetDim N)
          (∀ S, b.repr (V-V') S ≠ 0 →
            Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          (∀ S, b.repr Y S ≠ 0 → Even S.card) →
          (∀ S, b.repr Y' S ≠ 0 → Even S.card) →
          (∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient C Y n)‖) →
          (∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient C Y' n)‖) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y' g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          ∀ e : ℝ, 0 ≤ e →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ (V-V') g ≤ ENNReal.ofReal (e*(L/N)^2)) →
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (P.taylorOrderedSignedRestart c0 L N k z ζ Y -
              P.taylorOrderedSignedRestart c0 L N k z ζ Y') g ≤
              ENNReal.ofReal (q*e*(L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ := P.taylorJetDiameterPhysicalActivity_orderedRestart_sub_le_of_small c0 hc
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨ρmin,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hstep⟩ := hstep ρ hρ
  let δ := min ε ((1-q)/(2*B))
  have hδ : 0 < δ := lt_min hε (div_pos (sub_pos.mpr hq1) (by positivity))
  refine ⟨δ,(1+q)/2,hδ,by linarith,by linarith,?_⟩
  intro k L hsize N hN hm z ζ hz hζ f r V V' W Y Y' C b hI hy hy' hsum hsum' hact hact' e he hprev g
  have hL : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hsize
  have hW : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogCoefficient C W 1) = 0 :=
    taylorTrimLinearOrdered_one_rescaled_localPolynomial_eq_zero taylorTrimLegLexRank
      P c0 hc hL hN k z (1+z)⁻¹ r
  have hd : Y-Y' = V-V' := by dsimp only [Y,Y']; abel
  have hout :
      P.taylorOrderedSignedRestart c0 L N k z ζ Y - P.taylorOrderedSignedRestart c0 L N k z ζ Y' =
        taylorJetGridAverage N (siteRescaleEven ζ⁻¹
          (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
            (siteLogSum C Y - siteLogSum C Y'))) := by
    simp only [taylorOrderedSignedRestart, C, map_sub]
  have hsmall : B*δ ≤ (1-q)/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
      (show δ ≤ (1-q)/(2*B) from min_le_right _ _)
    linarith only [show δ * (2*B) = 2*(B*δ) by ring, h]
  rw [hout]
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have hlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' : Tendsto (fun n => ENNReal.ofReal ((q*e + B*δ*(e+d n))*(L/N)^2))
      atTop (𝓝 (ENNReal.ofReal ((q*e + B*δ*e)*(L/N)^2))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [add_zero] using
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add hlim))).mul_const
        ((L/N)^2))
  have hbound : ∀ n : ℕ, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
        (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
          (siteLogSum C Y - siteLogSum C Y')))) g ≤
        ENNReal.ofReal ((q*e + B*δ*(e+d n))*(L/N)^2) := by
    intro n
    have hn : 0 < d n := by dsimp [d]; positivity
    apply hstep k hsize hN hm hz hζ f f V V' W W hI hy hy' hW hW hsum hsum'
      hδ (min_le_left _ _) he (add_pos_of_nonneg_of_pos he hn) hact hact' hprev
    intro j
    rw [hd]
    exact (hprev j).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn.le) (sq_nonneg _)))
  refine (ge_of_tendsto hlim' (Eventually.of_forall hbound)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  calc
    q*e + B*δ*e ≤ q*e + ((1-q)/2)*e := add_le_add_right (mul_le_mul_of_nonneg_right hsmall he) _
    _ = (1+q)/2*e := by ring

end TiltedIsing.Impl.Reference.GMT20Parameters
end
