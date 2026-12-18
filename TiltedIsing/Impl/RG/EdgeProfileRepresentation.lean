-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SmoothEdgeCumulantAdapter
import all TiltedIsing.Impl.RG.SmoothSourceObservableCumulants
import all TiltedIsing.Impl.Height.SmoothEdgeSource
import Mathlib.Tactic

/-! # The profile-to-coefficient representation

The edge-source cumulant of `eq:smooth-edge-source` (§5.7.3 [`sec:height-gaussianity`]) is the
smooth-source observable cumulant of the sampled complex coefficient lists. This algebraic
identity is proved here for every stationary ergodic lozenge law, together with the coarse
all-scale response bound that covers finitely many small scales. The source's finite-cutoff
comparison (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], large scales only) is then the single named analytic input,
`Packet9AnnularLargeScaleComparisonInput`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Probability

/-- The edge indicator, as an element of `smoothSource_edgeIndicator`, has expectation equal
to the orientation density of the law at any anchor, by translation invariance. -/
theorem packet9_edgeIndicator_integral (ν : StationaryErgodicLozengeLaw) (e : CoefficientRgEdge) :
    ∫ M, smoothSource_edgeIndicator e M ∂ν.measure =
      (lozengeOrientationDensity ν e.2 : ℂ) := by
  have := ν.probability
  have hfun : (fun M => smoothSource_edgeIndicator e M) =
      fun M => (({M : Dimers.PlaneHoneycombMatching | M.val (blackVertex e.1) = e.2}.indicator
        (1 : Dimers.PlaneHoneycombMatching → ℝ) M : ℝ) : ℂ) := by
    funext M
    simp only [smoothSource_edgeIndicator, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      coefficientRgEdgeIndicator, Set.indicator_apply, Pi.one_apply]
    rfl
  rw [hfun, integral_complex_ofReal]
  congr 1
  have hmeas := orientation_event_measurable (blackVertex e.1) e.2
  have hmeas0 := orientation_event_measurable (blackVertex (0, 0)) e.2
  rw [integral_indicator_one hmeas]
  have hpre : {M : Dimers.PlaneHoneycombMatching | M.val (blackVertex e.1) = e.2} =
      (translatePlaneMatching (-e.1)) ⁻¹'
        {M : Dimers.PlaneHoneycombMatching | M.val (blackVertex (0, 0)) = e.2} := by
    ext M
    simp [translatePlaneMatching, translateHex, blackVertex, Prod.mk_zero_zero]
  rw [hpre]
  unfold lozengeOrientationDensity
  rw [Measure.real, Measure.real, ν.stationary_set (e.1) _ hmeas0]

/-- The orientation densities of a stationary law lie in `[0,1]`. -/
theorem packet9_orientationDensity_nonneg_le_one (ν : StationaryErgodicLozengeLaw)
    (r : Fin 3) : 0 ≤ lozengeOrientationDensity ν r ∧ lozengeOrientationDensity ν r ≤ 1 := by
  have := ν.probability
  unfold lozengeOrientationDensity
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The oriented edge indicator has supremum norm at most one. -/
theorem packet9_edgeIndicator_norm_le (e : CoefficientRgEdge) :
    ‖smoothSource_edgeIndicator e‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun M => by
    simp only [smoothSource_edgeIndicator, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      coefficientRgEdgeIndicator]
    split_ifs <;> norm_num

/-- Pointwise formula for the centered smooth-source observable of a summable coefficient list:
the subtracted constants are the orientation densities of the law. -/
theorem packet9_centeredObservable_apply (ν : StationaryErgodicLozengeLaw)
    (A : CoefficientRgEdge → ℂ) (hA : Summable (fun e => ‖A e‖))
    (M : Dimers.PlaneHoneycombMatching) :
    smoothSource_centeredObservable ν A M =
      ∑' e, A e * (((coefficientRgEdgeIndicator M e : ℝ) : ℂ) -
        (lozengeOrientationDensity ν e.2 : ℂ)) := by
  rw [smoothSource_centeredObservable_eq_edgewise ν A hA]
  have hexp (e : CoefficientRgEdge) :
      ∫ M, smoothSource_edgeIndicator e M ∂ν.measure = (lozengeOrientationDensity ν e.2 : ℂ) :=
    packet9_edgeIndicator_integral ν e
  have hterm : Summable (fun e => A e • (smoothSource_edgeIndicator e -
        (∫ M, smoothSource_edgeIndicator e M ∂ν.measure) •
          (1 : Dimers.PlaneHoneycombMatching →ᵇ ℂ))) := by
    refine Summable.of_norm_bounded (g := fun e => 2 * ‖A e‖) (hA.mul_left 2) fun e => ?_
    rw [norm_smul]
    have h2 : ‖smoothSource_edgeIndicator e -
        (∫ M, smoothSource_edgeIndicator e M ∂ν.measure) •
          (1 : Dimers.PlaneHoneycombMatching →ᵇ ℂ)‖ ≤ 2 := by
      refine (BoundedContinuousFunction.norm_le (by norm_num)).2 fun M => ?_
      rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply, hexp e]
      have hρ := packet9_orientationDensity_nonneg_le_one ν e.2
      have h1 := packet9_edgeIndicator_norm_le e
      have hM : ‖smoothSource_edgeIndicator e M‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm _ M).trans h1
      calc ‖smoothSource_edgeIndicator e M - (lozengeOrientationDensity ν e.2 : ℂ) •
            (1 : Dimers.PlaneHoneycombMatching →ᵇ ℂ) M‖
          ≤ ‖smoothSource_edgeIndicator e M‖ +
            ‖(lozengeOrientationDensity ν e.2 : ℂ) • (1 : Dimers.PlaneHoneycombMatching →ᵇ ℂ) M‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := by
          gcongr
          simp only [smul_eq_mul, BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg hρ.1]
          exact hρ.2
        _ = 2 := by norm_num
    calc ‖A e‖ * _ ≤ ‖A e‖ * 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 * ‖A e‖ := mul_comm _ _
  have hev := (BoundedContinuousFunction.evalCLM ℂ M).map_tsum hterm
  have hev' : (∑' e, A e • (smoothSource_edgeIndicator e -
        (∫ M, smoothSource_edgeIndicator e M ∂ν.measure) •
          (1 : Dimers.PlaneHoneycombMatching →ᵇ ℂ))) M =
      ∑' e, (A e • (smoothSource_edgeIndicator e -
        (∫ M, smoothSource_edgeIndicator e M ∂ν.measure) •
          (1 : Dimers.PlaneHoneycombMatching →ᵇ ℂ))) M := hev
  rw [hev']
  refine tsum_congr fun e => ?_
  simp only [BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.coe_one, Pi.one_apply, smul_eq_mul, mul_one, hexp e]
  rfl

/-- The complexification of the scale-`k` edge profiles, as complex Schwartz functions
on the reference sampling plane. -/
noncomputable def packet9ComplexProfile (a : EdgeSourceProfiles) (k : ℕ+) :
    Fin 3 → SchwartzMap ReferenceSamplingPlane ℂ :=
  fun r => SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (a k r)

/-- The sampled lattice profile of the complexified scale-`k` profile is the real amplitude
`A_k(x,r) = k⁻¹ a_{k,r}(x/k)` of `eq:smooth-edge-source`. -/
theorem packet9_latticeProfile_eq (a : EdgeSourceProfiles) (k : ℕ+) (e : CoefficientRgEdge) :
    smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile a k) e =
      ((smoothEdgeAmplitude a k e.1 e.2 : ℝ) : ℂ) := by
  have hpt : (((k : ℕ) : ℝ)⁻¹) • referenceLatticePoint ((finTwoArrowEquiv ℤ).symm e.1) =
      edgeSourcePoint k e.1 := by
    ext i
    fin_cases i <;> simp [referenceLatticePoint, edgeSourcePoint, div_eq_inv_mul]
  simp only [smoothSource_latticeProfile, packet9ComplexProfile, smoothEdgeAmplitude]
  rw [hpt]
  simp [Complex.real_smul]

/-- The sampled coefficient list of a Schwartz profile is absolutely summable. -/
theorem packet9_latticeProfile_summable (a : EdgeSourceProfiles) (k : ℕ+) :
    Summable (fun e => ‖smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile a k) e‖) :=
  smoothSource_latticeProfile_summable_norm (by exact_mod_cast k.pos) _

/-- The centered edge-source observable is the centered smooth-source observable
of the sampled complex coefficient list, at every matching. -/
theorem packet9_edgeObservable_eq (ν : StationaryErgodicLozengeLaw)
    (a : EdgeSourceProfiles) (k : ℕ+) (M : Dimers.PlaneHoneycombMatching) :
    ((packet10EdgeSourceObservable ν a k M : ℝ) : ℂ) =
      smoothSource_centeredObservable ν
        (smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile a k)) M := by
  rw [packet9_centeredObservable_apply ν _ (packet9_latticeProfile_summable a k) M]
  unfold packet10EdgeSourceObservable smoothEdgeObservable
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun z => ?_
  rw [packet9_latticeProfile_eq]
  simp only [packet10EdgeSourceIndicators, decide_eq_true_eq, coefficientRgEdgeIndicator,
    Complex.ofReal_mul, Complex.ofReal_sub]

open scoped Classical in
/-- The moment-partition cumulant of bounded continuous complex observables, written with the
integral of each block product. -/
theorem packet9_observableCumulant_apply (ν : StationaryErgodicLozengeLaw) {m : ℕ}
    (Y : Fin m → Dimers.PlaneHoneycombMatching →ᵇ ℂ) :
    smoothSource_observableCumulant ν m Y =
      ∑ π : Finset (Finset (Fin m)),
        if IsCoefficientRgSetPartition π then
          (((-1 : ℂ) ^ (π.card - 1)) * (Nat.factorial (π.card - 1) : ℂ)) *
            ∏ B ∈ π, ∫ M, (∏ i ∈ B, Y i) M ∂ν.measure
        else 0 := by
  unfold smoothSource_observableCumulant
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : IsCoefficientRgSetPartition π
  · simp only [h, dite_true, ite_true, smul_apply, smul_eq_mul]
    rfl
  · simp [h]

/-- The mixed edge-source cumulant of order at least two is the smooth-source
observable cumulant of the sampled complex coefficient lists. -/
theorem packet9_mixedCumulant_eq_observableCumulant (ν : StationaryErgodicLozengeLaw)
    {m : ℕ} (hm : 2 ≤ m) (a : Fin m → EdgeSourceProfiles) (k : ℕ+) :
    ((packet10EdgeSourceMixedCumulant ν a k : ℝ) : ℂ) =
      smoothSource_observableCumulant ν m (fun i => smoothSource_observable
        (smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k))) := by
  classical
  rw [← smoothSource_centeredCumulant_eq ν hm, packet9_observableCumulant_apply]
  unfold packet10EdgeSourceMixedCumulant
  rw [Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsCoefficientRgSetPartition π
  · simp only [hπ, ite_true, Complex.ofReal_mul, Complex.ofReal_prod, cumulantWeight,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
    congr 1
    refine Finset.prod_congr rfl fun B _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun M => ?_)
    rw [BoundedContinuousFunction.prod_apply]
    dsimp only
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => packet9_edgeObservable_eq ν (a i) k M
  · simp [hπ]

/-- The profile-to-coefficient representation of
`Packet9EdgeProfileCoefficientRepresentations`, proved for every stationary ergodic law: the
sampled complex lattice profile `A_k(x,r) = k⁻¹ a_{k,r}(x/k)` represents the mixed
edge-source cumulant. -/
theorem packet9_edgeProfileCoefficientRepresentations (ν : StationaryErgodicLozengeLaw) :
    Packet9EdgeProfileCoefficientRepresentations ν := by
  intro m hm a k
  exact ⟨fun i => smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k),
    fun i => packet9_latticeProfile_summable (a i) k,
    packet9_mixedCumulant_eq_observableCumulant ν (by omega) a k⟩

/-- The finite-source comparison input for the canonical sampled coefficient lists
`A_{k,i}(x,r) = k⁻¹ a_{k,i,r}(x/k)` only, instead of every representing list. The constant is
uniform over the annular class and the scale; the finite cutoffs may depend on both. -/
def Packet9AnnularSampledComparisonInput
    (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
        ∃ reference : ℕ → ℂ,
          Tendsto reference atTop (𝓝 0) ∧
          ∀ᶠ N : ℕ in atTop, ∀ᶠ F : Finset CoefficientRgEdge in atTop,
            ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0
                (fun i e => smoothSource_latticeProfile ((k : ℕ) : ℝ)
                  (packet9ComplexProfile (a i) k) e.val) - reference N‖ ≤
              C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))

/-- The canonical-list form of the sampled comparison input implies the statement at the same law,
with the profile representation proved rather than assumed. -/
theorem packet9_annularEdgeSourceCumulantAt_of_sampledComparison
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (hComparison : Packet9AnnularSampledComparisonInput ν B) :
    Packet10AnnularEdgeSourceCumulantAt ν := by
  intro m hm ε R S
  obtain ⟨C, hC, hProfiles⟩ := hComparison m hm ε R S
  refine ⟨C, hC, fun a ha k => ?_⟩
  obtain ⟨reference, hReference, hComp⟩ := hProfiles a ha k
  have hBound := smoothSource_observableCumulant_norm_le_of_cutoffComparison ν B hm
    (fun i => smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k))
    (fun i => packet9_latticeProfile_summable (a i) k) reference hReference
    ((k : ℕ) : ℝ) C hComp
  rw [← packet9_mixedCumulant_eq_observableCumulant ν (by omega) a k, Complex.norm_real,
    Real.norm_eq_abs] at hBound
  exact hBound

/-- The sampled comparison input is not stronger than the annular edge-source cumulant statement: whenever it
holds at `ν`, the comparison input holds for every response object
`B` of `ν`, with constant `C + 1` and reference sequence zero. This uses the convergence of the
finite-source derivatives to the centered cumulant. -/
theorem packet9_sampledComparison_of_annularCard
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (hCard : Packet10AnnularEdgeSourceCumulantAt ν) :
    Packet9AnnularSampledComparisonInput ν B := by
  intro m hm ε R S
  obtain ⟨C, hC, hBound⟩ := hCard m hm ε R S
  refine ⟨C + 1, by linarith, fun a ha k => ⟨fun _ => 0, tendsto_const_nhds, ?_⟩⟩
  refine Filter.Eventually.of_forall fun _ => ?_
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast k.pos) _
  have hlim := smoothSource_jointDerivative_tendsto_centeredCumulant ν B (show 2 ≤ m by omega)
    (fun i => smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k))
    (fun i => packet9_latticeProfile_summable (a i) k)
  have hnorm : ‖smoothSource_observableCumulant ν m (fun i => smoothSource_centeredObservable ν
      (smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k)))‖ <
        (C + 1) * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) := by
    rw [smoothSource_centeredCumulant_eq ν (show 2 ≤ m by omega),
      ← packet9_mixedCumulant_eq_observableCumulant ν (show 2 ≤ m by omega) a k,
      Complex.norm_real, Real.norm_eq_abs]
    have := hBound a ha k
    nlinarith
  filter_upwards [(hlim.norm).eventually (gt_mem_nhds hnorm)] with F hF
  simpa using hF.le

/-- The sum over tuples of a product of nonnegative summable families is the product of the
sums. -/
theorem packet9_hasSum_prod_pi {E : Type*} {m : ℕ} (f : Fin m → E → ℝ)
    (hn : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    HasSum (fun e : Fin m → E => ∏ i, f i (e i)) (∏ i, ∑' x, f i x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hTail := ih (fun i : Fin m => f i.succ) (fun i => hn i.succ) (fun i => hs i.succ)
    have h0 : (0 : E → ℝ) ≤ f 0 := fun x => hn 0 x
    have hg0 : (0 : (Fin m → E) → ℝ) ≤ fun x => ∏ i : Fin m, f i.succ (x i) :=
      fun x => Finset.prod_nonneg fun i _ => hn i.succ (x i)
    have hSP := Summable.mul_of_nonneg (hs 0) hTail.summable h0 hg0
    have hProd := (hs 0).hasSum.mul hTail hSP
    let e : (Fin (m + 1) → E) ≃ E × (Fin m → E) :=
      (Fin.insertNthEquiv (fun _ : Fin (m + 1) => E) 0).symm
    have hcomp := (e.hasSum_iff (f := fun p : E × (Fin m → E) =>
      f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i))).mpr hProd
    rw [Fin.prod_univ_succ]
    convert hcomp using 1
    funext x
    change _ = f 0 (x 0) * (∏ i : Fin m, f i.succ (x i.succ))
    rw [Fin.prod_univ_succ]

/-- The coarse response bound: the observable cumulant of summable sources is at most
`m! C^m` times the product of their `ℓ¹` norms, with `C` the constant of the response
object. -/
theorem packet9_observableCumulant_norm_le_crude
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 2 ≤ m) (A : Fin m → CoefficientRgEdge → ℂ)
    (hA : ∀ i, Summable (fun e => ‖A i e‖)) :
    ‖smoothSource_observableCumulant ν m (fun i => smoothSource_observable (A i))‖ ≤
      (Nat.factorial m : ℝ) * B.C ^ m * ∏ i, ∑' e, ‖A i e‖ := by
  rw [← smoothSource_weightedEdgeCumulant_eq_observableCumulant ν B hm A hA]
  have hw := packet9_hasSum_prod_pi (fun i e => ‖A i e‖) (fun _ _ => norm_nonneg _) hA
  have hSumm := smoothSource_jointEdgeCumulant_summable_norm B hm A hA
  have hmaj : ∀ e : Fin m → CoefficientRgEdge,
      ‖(∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)‖ ≤
        (∏ i, ‖A i (e i)‖) * ((Nat.factorial m : ℝ) * B.C ^ m) := by
    intro e
    rw [norm_mul, norm_prod, B.cumulant_eq m (by omega : 1 ≤ m) e]
    refine mul_le_mul_of_nonneg_left ((B.response_decay m hm e).trans ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hDiam : 0 ≤ coefficientRgEdgeTupleDiameter e := by
      unfold coefficientRgEdgeTupleDiameter
      split
      · rfl
      · apply Finset.le_sup'_of_le _ (Finset.mem_univ
          ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin m))
        exact Real.sqrt_nonneg _
    have hFactor : (1 + B.s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
        (le_add_of_nonneg_right (mul_nonneg B.s₀_pos.le hDiam))
        (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    have hC := B.C_pos
    exact mul_le_of_le_one_right (by positivity) hFactor
  refine (norm_tsum_le_tsum_norm hSumm).trans ?_
  calc ∑' e, ‖(∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)‖
      ≤ ∑' e : Fin m → CoefficientRgEdge,
          (∏ i, ‖A i (e i)‖) * ((Nat.factorial m : ℝ) * B.C ^ m) :=
        hSumm.tsum_le_tsum hmaj (hw.summable.mul_right _)
    _ = (Nat.factorial m : ℝ) * B.C ^ m * ∏ i, ∑' e, ‖A i e‖ := by
        rw [tsum_mul_right, hw.tsum_eq]
        ring

/-- Uniform `ℓ¹` bound for the sampled coefficient list of a Schwartz profile, in terms of the
seminorm bounds `S` only: the sampled sum is at most `2⁴ (∑_{p ≤ (4,0)} S p) k³ W` with an
absolute constant `W`. -/
theorem packet9_latticeProfile_tsum_norm_le :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (a : EdgeSourceProfiles) (k : ℕ+) (S : ℕ × ℕ → ℝ),
      (∀ p n, 0 ≤ S (p, n)) → (∀ p n r, SchwartzMap.seminorm ℝ p n (a k r) ≤ S (p, n)) →
      ∑' e, ‖smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile a k) e‖ ≤
        2 ^ 4 * (∑ p ∈ Finset.Iic (4, 0), S p) * ((k : ℕ) : ℝ) ^ 3 * W := by
  refine ⟨∑' z : (ℤ × ℤ) × Fin 3, edgeSourcePlaneLatticeWeight z.1,
    tsum_nonneg fun z => edgeSourcePlaneLatticeWeight_nonneg z.1, ?_⟩
  intro a k S hS0 hS
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hBs0 : 0 ≤ 2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => hS0 p.1 p.2)
  have hbound (r : Fin 3) : edgeSourceSchwartzBound (a k r) ≤
      2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p := by
    unfold edgeSourceSchwartzBound
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun p _ => hS0 p.1 p.2)
      fun p hp => (hS p.1 p.2 r).trans
        (Finset.single_le_sum (f := S) (fun q _ => hS0 q.1 q.2) hp)
  have hpt : ∀ e : CoefficientRgEdge,
      ‖smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile a k) e‖ ≤
        (2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p) * ((k : ℕ) : ℝ) ^ 3 *
          edgeSourcePlaneLatticeWeight e.1 := by
    intro e
    rw [packet9_latticeProfile_eq, Complex.norm_real, Real.norm_eq_abs]
    unfold smoothEdgeAmplitude
    have hs := edgeSourceSchwartz_sample_bound (a k e.2) k e.1
    rw [Real.norm_eq_abs] at hs
    have hw0 := edgeSourcePlaneLatticeWeight_nonneg e.1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hk)]
    calc (((k : ℕ) : ℝ))⁻¹ * |a k e.2 (edgeSourcePoint k e.1)|
        ≤ (((k : ℕ) : ℝ))⁻¹ * ((2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p) *
            ((k : ℕ) : ℝ) ^ 4 * edgeSourcePlaneLatticeWeight e.1) := by
          gcongr
          exact hs.trans (by gcongr; exact hbound e.2)
      _ = (2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p) * ((k : ℕ) : ℝ) ^ 3 *
            edgeSourcePlaneLatticeWeight e.1 := by
          field_simp
  have hmaj : Summable (fun e : CoefficientRgEdge =>
      (2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p) * ((k : ℕ) : ℝ) ^ 3 *
        edgeSourcePlaneLatticeWeight e.1) :=
    edgeSourcePlaneLatticeWeight_product_summable.mul_left _
  calc ∑' e, ‖smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile a k) e‖
      ≤ ∑' e : CoefficientRgEdge, (2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p) *
          ((k : ℕ) : ℝ) ^ 3 * edgeSourcePlaneLatticeWeight e.1 :=
        (packet9_latticeProfile_summable a k).tsum_le_tsum hpt hmaj
    _ = _ := tsum_mul_left

/-- Crude all-scale bound for the mixed cumulant, from the coarse response bound of the
response object `B` and the seminorm bounds `S` alone. -/
theorem packet9_mixedCumulant_abs_le_crude
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (a : Fin m → EdgeSourceProfiles) (k : ℕ+) (S : ℕ × ℕ → ℝ),
      (∀ p n, 0 ≤ S (p, n)) → (∀ p n i r, SchwartzMap.seminorm ℝ p n (a i k r) ≤ S (p, n)) →
      |packet10EdgeSourceMixedCumulant ν a k| ≤
        (Nat.factorial m : ℝ) * B.C ^ m *
          (2 ^ 4 * (∑ p ∈ Finset.Iic (4, 0), S p) * ((k : ℕ) : ℝ) ^ 3 * W) ^ m := by
  obtain ⟨W, hW0, hW⟩ := packet9_latticeProfile_tsum_norm_le
  refine ⟨W, hW0, fun a k S hS0 hS => ?_⟩
  have hC := B.C_pos
  have hcrude := packet9_observableCumulant_norm_le_crude ν B hm
    (fun i => smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k))
    (fun i => packet9_latticeProfile_summable (a i) k)
  rw [← packet9_mixedCumulant_eq_observableCumulant ν hm a k, Complex.norm_real,
    Real.norm_eq_abs] at hcrude
  refine hcrude.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∏ i, ∑' e, ‖smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k) e‖
      ≤ ∏ _i : Fin m, (2 ^ 4 * (∑ p ∈ Finset.Iic (4, 0), S p) * ((k : ℕ) : ℝ) ^ 3 * W) :=
        by
          gcongr with i
          exact hW (a i) k S hS0 (fun p n r => hS p n i r)
    _ = _ := by simp

/-- The finite-cutoff comparison of `prop:smooth-source-cumulants` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]), in the
form it is stated in the source: for sufficiently large scales `k` only, for the canonical
sampled coefficient lists, with a reference term tending to zero. The threshold `k₀` and the
constant `C` are fixed after the order, annulus and seminorm bounds, before the profiles. -/
def Packet9AnnularLargeScaleComparisonInput
    (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, k₀ ≤ k →
        ∃ reference : ℕ → ℂ,
          Tendsto reference atTop (𝓝 0) ∧
          ∀ᶠ N : ℕ in atTop, ∀ᶠ F : Finset CoefficientRgEdge in atTop,
            ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0
                (fun i e => smoothSource_latticeProfile ((k : ℕ) : ℝ)
                  (packet9ComplexProfile (a i) k) e.val) - reference N‖ ≤
              C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))

/-- The statement at the same law from the large-scale comparison input alone: the finitely many
small scales are covered by the coarse response bound of `B`, and the large scales by the
smooth-source helper. -/
theorem packet9_annularEdgeSourceCumulantAt_of_largeScaleComparison
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (hComparison : Packet9AnnularLargeScaleComparisonInput ν B) :
    Packet10AnnularEdgeSourceCumulantAt ν := by
  intro m hm ε R S
  obtain ⟨k₀, C, hC, hLarge⟩ := hComparison m hm ε R S
  obtain ⟨W, hW0, hW⟩ := packet9_mixedCumulant_abs_le_crude ν B (show 2 ≤ m by omega)
  have hk₀ : (0 : ℝ) < ((k₀ : ℕ) : ℝ) := by exact_mod_cast k₀.pos
  let Mc : ℝ := (Nat.factorial m : ℝ) * B.C ^ m *
    (2 ^ 4 * (∑ p ∈ Finset.Iic (4, 0), S p) * ((k₀ : ℕ) : ℝ) ^ 3 * W) ^ m
  refine ⟨max C (Mc * ((k₀ : ℕ) : ℝ) ^ (1 / 128 : ℝ)), le_trans hC (le_max_left _ _),
    fun a ha k => ?_⟩
  have hkpos : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hkb : 0 < ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) := Real.rpow_pos_of_pos hkpos _
  by_cases hk : k₀ ≤ k
  · obtain ⟨reference, hReference, hComp⟩ := hLarge a ha k hk
    have hBound := smoothSource_observableCumulant_norm_le_of_cutoffComparison ν B hm
      (fun i => smoothSource_latticeProfile ((k : ℕ) : ℝ) (packet9ComplexProfile (a i) k))
      (fun i => packet9_latticeProfile_summable (a i) k) reference hReference
      ((k : ℕ) : ℝ) C hComp
    rw [← packet9_mixedCumulant_eq_observableCumulant ν (by omega) a k, Complex.norm_real,
      Real.norm_eq_abs] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hkb.le)
  · have hkle : ((k : ℕ) : ℝ) ≤ ((k₀ : ℕ) : ℝ) := by
      exact_mod_cast (not_le.mp hk).le
    have hS0 : ∀ p n, 0 ≤ S (p, n) := ha.2.2.1
    have hBs0 : 0 ≤ 2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => hS0 p.1 p.2)
    have hcr := hW a k S hS0 (fun p n i r => ha.2.2.2.2 p n i k r)
    have hC' := B.C_pos
    have hMon : |packet10EdgeSourceMixedCumulant ν a k| ≤ Mc := by
      refine hcr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
    have hMc0 : 0 ≤ Mc := by
      dsimp only [Mc]
      positivity
    have hratio : 1 ≤ ((k₀ : ℕ) : ℝ) ^ (1 / 128 : ℝ) * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) := by
      rw [Real.rpow_neg hkpos.le, ← div_eq_mul_inv, ← Real.div_rpow hk₀.le hkpos.le]
      exact Real.one_le_rpow ((one_le_div hkpos).mpr hkle) (by norm_num)
    calc |packet10EdgeSourceMixedCumulant ν a k| ≤ Mc := hMon
      _ ≤ Mc * (((k₀ : ℕ) : ℝ) ^ (1 / 128 : ℝ) * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) :=
        le_mul_of_one_le_right hMc0 hratio
      _ = (Mc * ((k₀ : ℕ) : ℝ) ^ (1 / 128 : ℝ)) * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hkb.le

/-- The all-scale sampled comparison input implies the large-scale one, with threshold `1`. -/
theorem packet9_largeScaleComparison_of_sampledComparison
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (h : Packet9AnnularSampledComparisonInput ν B) :
    Packet9AnnularLargeScaleComparisonInput ν B := by
  intro m hm ε R S
  obtain ⟨C, hC, hC'⟩ := h m hm ε R S
  exact ⟨1, C, hC, fun a ha k _ => hC' a ha k⟩

/-- The cold inputs after discharging the profile representation: one threshold chosen
before the temperature, slope, law, profile and order quantifiers, with the response object `B`
and the canonical-list comparison supplied on the same law. -/
def Packet9ColdSampledComparisonInputs (F : Family) (_hF : Admissible F) : Prop :=
  ∃ β₉ : ℝ, 0 < β₉ ∧ ∀ β : ℝ, β₉ ≤ β →
    ∀ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
        ∀ ν : StationaryErgodicLozengeLaw,
          CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
            (coefficientRgSlopeMemSlice F.range hx β) ν →
          ∃ B : CoefficientRgBulkSourceResponseData ν,
            Packet9AnnularSampledComparisonInput ν B

/-- The family form from the canonical-list comparison inputs. -/
theorem packet9_coldAnnularEdgeSourceCumulantCard_of_sampledComparison
    (F : Family) (hF : Admissible F)
    (hInputs : Packet9ColdSampledComparisonInputs F hF) :
    Packet9ColdAnnularEdgeSourceCumulantCard F hF := by
  obtain ⟨β₉, hβ₉, hAt⟩ := hInputs
  refine ⟨β₉, hβ₉, ?_⟩
  intro β hβ hb x y hx ν hP5
  obtain ⟨B, hComparison⟩ := hAt β hβ hb x y hx ν hP5
  exact packet9_annularEdgeSourceCumulantAt_of_sampledComparison ν B hComparison

/-- The cold inputs in the source's form: one threshold chosen before the temperature,
slope, law, profile and order quantifiers, with the response object `B` and the large-scale
comparison supplied on the same law. -/
def Packet9ColdLargeScaleComparisonInputs (F : Family) (_hF : Admissible F) : Prop :=
  ∃ β₉ : ℝ, 0 < β₉ ∧ ∀ β : ℝ, β₉ ≤ β →
    ∀ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
        ∀ ν : StationaryErgodicLozengeLaw,
          CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
            (coefficientRgSlopeMemSlice F.range hx β) ν →
          ∃ B : CoefficientRgBulkSourceResponseData ν,
            Packet9AnnularLargeScaleComparisonInput ν B

/-- The family form from the large-scale comparison inputs. -/
theorem packet9_coldAnnularEdgeSourceCumulantCard_of_largeScaleComparison
    (F : Family) (hF : Admissible F)
    (hInputs : Packet9ColdLargeScaleComparisonInputs F hF) :
    Packet9ColdAnnularEdgeSourceCumulantCard F hF := by
  obtain ⟨β₉, hβ₉, hAt⟩ := hInputs
  refine ⟨β₉, hβ₉, ?_⟩
  intro β hβ hb x y hx ν hP5
  obtain ⟨B, hComparison⟩ := hAt β hβ hb x y hx ν hP5
  exact packet9_annularEdgeSourceCumulantAt_of_largeScaleComparison ν B hComparison

end TiltedIsing.Impl.RG.Weak51
