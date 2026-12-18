-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceConvergence
import Mathlib.Tactic

/-! # A genuine exponential input-size reserve for edge sources

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The reserve already included in the canonical node
activities can pay an exponential factor in the sum of input sizes.
This is stronger than unweighted convergence of the cumulant series.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- Total number of original dimers in an ordered input tuple, counted
with multiplicity. Step 6 of the proof of Proposition 5.12 [`st:first-sources`]: source exponentials have one factor
per original edge, even when input patterns overlap. -/
noncomputable def firstSourceTupleSize (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℕ :=
  ∑ v, rgPlanarPatternSize (i.2 v).1

/-- Increasing the endpoint kernel increases the entire tree weight. -/
theorem firstSourceTupleWeight_mono_kernel {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    {k k' : X → X → ℝ≥0∞} (hk : ∀ x y, k x y ≤ k' x y)
    (p : Fin (r+1) → P) :
    firstTreePatternTupleWeight support activity k p ≤
      firstTreePatternTupleWeight support activity k' p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  apply Finset.sum_le_sum
  intro T hT
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply Finset.prod_le_prod
  intro j hj
  unfold firstTreeSupportEdge
  apply Finset.sum_le_sum
  intro x hx
  exact Finset.sum_le_sum (fun y hy => hk x y)

/-- Scalar size weights distribute exactly over the tree's vertices. -/
theorem firstSourceTupleWeight_mul {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity weight : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (p : Fin (r+1) → P) :
    (∏ v, weight (p v)) * firstTreePatternTupleWeight support activity k p =
      firstTreePatternTupleWeight support (fun p => weight p * activity p) k p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib]
  ring

/-- The input-size reserve in the canonical activity is exact. It does
not change the actual selected matrix or its determinant denominator. -/
theorem firstSourceNodeActivity_size_reserve
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius b a c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (p : FirstTreeCanonicalInput) :
    ENNReal.ofReal (Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ))) *
      firstTreeCanonicalNodeActivity Q L T D twist ζ radius b 0 c W B p =
      firstTreeCanonicalNodeActivity Q L T D twist ζ radius b a c W B p := by
  simp only [firstTreeCanonicalNodeActivity,mul_zero,zero_mul,Real.exp_zero,mul_one]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

/-- The actual unmarked canonical cumulant admits an exponential moment
in its total input size. This reserve is what allows source factors
exp(A(e)) on a nonzero complex polydisc, rather than bounded multipliers
on a unit disc alone. -/
theorem firstSourceCumulant_size_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ)
    (radius b a c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    ENNReal.ofReal (Real.exp (12*a*(firstSourceTupleSize ⟨r,p⟩ : ℝ))) *
      (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p)‖) ≤
    firstTreePatternTupleWeight
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstTreeCanonicalNodeActivity Q L T D twist ζ radius b a c W B)
      (firstTreeFastEndpointEdges D (2*a)) p := by
  have hbase := firstTreeCanonicalCumulant_unmarked_bound Q L T D twist ζ radius b 0 c
    (by norm_num) hb hc hs site hinj Cg u W B hgram p
  apply (mul_le_mul_of_nonneg_left hbase bot_le).trans
  have he : ENNReal.ofReal (Real.exp (12*a*(firstSourceTupleSize ⟨r,p⟩ : ℝ))) =
      ∏ v, ENNReal.ofReal (Real.exp (12*a*(rgPlanarPatternSize (p v).1 : ℝ))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (Real.exp_pos _).le),← Real.exp_sum]
    congr 2
    simp [firstSourceTupleSize,Finset.mul_sum]
  rw [he,firstSourceTupleWeight_mul _ _
    (fun p : FirstTreeCanonicalInput =>
      ENNReal.ofReal (Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)))) _ p]
  simp_rw [firstSourceNodeActivity_size_reserve]
  apply firstSourceTupleWeight_mono_kernel
  intro x y
  exact firstTreeFastEndpointEdges_mono D (show 2*(0 : ℝ) ≤ 2*a by linarith) x y

/-- The exponential size moment of the actual paired-source series has
one input-volume factor, including its empty external coefficient. -/
theorem firstSourceWindow_size_bound_of_rooted_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ)
    (radius b a c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (window : Finset HexVertex) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstTreeCanonicalNodeActivity Q L T D twist ζ radius b a c W B)
      (firstTreeFastEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      ENNReal.ofReal (Real.exp (12*a*(firstSourceTupleSize i : ℝ))) *
      ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U
          (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ radius c site window i)‖) ≤
      (window.card : ℝ≥0∞)*δ := by
  let support := fun p : FirstTreeCanonicalInput =>
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let activity := firstTreeCanonicalNodeActivity Q L T D twist ζ radius b a c W B
  let k := firstTreeFastEndpointEdges D (2*a)
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → FirstTreeCanonicalInput,
        if support (p 0) ⊆ window then
          firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro r
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hw : support (p 0) ⊆ window
      · simp only [firstTreeCanonicalSourceWindowTerm,hw,ite_true,support]
        simp_rw [firstTreeCanonicalSourceSeriesTerm_coordinate_norm Q L T D twist ζ
          radius c site hdet]
        have he := firstTreeCumulant_factorial_bound
          (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p) r
        have hh := firstSourceCumulant_size_bound Q L T D twist ζ radius b a c
          ha hb hc hs site hinj Cg u W B hgram p
        have hscale :
            (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
              ‖(monomialBasis d).coord U
                (firstTreeCanonicalSeriesTerm Q L T D twist ζ radius c site ⟨r,p⟩)‖) =
            ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
              ‖(monomialBasis d).coord U
                (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p) /
                  ((r+1).factorial : ℂ)‖ := by
          apply Finset.sum_congr rfl
          intro U hU
          congr 2
          rw [firstTreeCanonicalSeriesTerm,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
        rw [hscale]
        apply (mul_le_mul_of_nonneg_left he bot_le).trans
        simpa only [div_eq_mul_inv,mul_assoc] using ENNReal.div_le_div_right hh (r.factorial : ℝ≥0∞)
      · simp [firstTreeCanonicalSourceWindowTerm,
          show ¬ (rgPlanarPatternSupportFinset (p 0).1).image firstTreePatchVertexEquiv ⊆ window from hw,
          support,hw]
    _ ≤ ∑ x ∈ window, firstTreePatternSeries support activity k x :=
      by simpa only using (firstTreePatternTupleWeight_window_le
        support activity k window firstTreeCanonicalInputSupport_nonempty)
    _ ≤ _ := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        Finset.sum_le_sum (s := window) (fun x _ => hrooted x)

/-- Positive size reserve and a per-volume bound, with all actual
canonical hypotheses discharged. The reserve is fixed before beta,
the finite source set, and the finite input/output windows. -/
theorem firstSourceWindow_size_small_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ τ : ℝ, 0 < τ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
      ∀ window : Finset HexVertex,
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (τ*(firstSourceTupleSize i : ℝ))) *
        ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal
          ‖(monomialBasis dout).coord U
            (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c site window i)‖) ≤
        (window.card : ℝ≥0∞)*ENNReal.ofReal ε := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hroot⟩ := firstTreeCanonicalRooted_small_of_externalInputs
    hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,ha,hab,ha₁,hs,hsmall⟩ := hroot D hw hD hprofile
  refine ⟨L,T,12*a,by positivity,?_⟩
  intro ε hε
  filter_upwards [hsmall ε hε] with β hβsmall
  intro hβ ξ hξ Q twist htwist dout site hinj window
  obtain ⟨hdet,hrooted⟩ := hβsmall hβ ξ hξ Q twist htwist
  exact firstSourceWindow_size_bound_of_rooted_bound Q L T D twist ζ.toFun d b a c
    ha.le hb.le hc hs site hinj _ u W B hgram hdet window (ENNReal.ofReal ε) hrooted

end TiltedIsing.Impl.RG
