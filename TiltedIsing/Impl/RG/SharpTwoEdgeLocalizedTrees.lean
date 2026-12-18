-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeMarkedCumulant
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardChains
public import TiltedIsing.Impl.RG.SharpTwoEdgeZeroMode
public import TiltedIsing.Impl.RG.SharpTwoEdgeWickRemainder
public import TiltedIsing.Impl.RG.ReferenceUVPairwiseCouplingLimit
import TiltedIsing.Impl.RG.ReferenceDensityPositionComparison
import Mathlib.Tactic

/-! # Merger-scale marks and the mixed-density cutoff comparison -/

public section

open Classical Filter MeasureTheory
open scoped Topology NNReal FourierTransform

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Sum propagator, normalization and endpoint marks before and after
the first source merger (§5.7.2 [`sec:height-covariance`]). The late branch budget
is grouped by the distance above the merger scale. The stretched
exponential at the merger remains in the entire bound. -/
theorem sharpTwoEdgeMergerMajorant_of_markBudgets
    (D : ℕ → ℂ) (rate b γ c R E A : ℝ)
    (hb : b < γ) (hE : 0 ≤ E)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s < 1)
    (hD : ∀ j, ‖D j‖ ≤ dyadicSourceTerm rate c R j *
      (E * (∑ k ∈ Finset.range (j+1), dyadicWeight γ (j-k) * dyadicWeight b k) +
        A * dyadicWeight b j * (∑' k : ℕ, s^k))) :
    ∀ j, ‖D j‖ ≤
      (E * (1 - (2 : ℝ)^(-(γ-b)))⁻¹ + A * (1-s)⁻¹) *
        dyadicSourceTerm (rate+b) c R j := by
  let q : ℝ := (2 : ℝ)^(-(γ-b))
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  intro j
  have hFactor (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      dyadicWeight γ (j-k) * dyadicWeight b k = dyadicWeight b j * q^(j-k) := by
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [dyadicWeight_eq_rpow, dyadicWeight_eq_rpow, dyadicWeight_eq_rpow,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hkj]
    congr 1
    ring
  have hSum : (∑ k ∈ Finset.range (j+1), q^(j-k)) ≤ (1-q)⁻¹ := by
    calc
      _ = ∑ k ∈ Finset.range (j+1), q^k := by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k => q^k) (j+1)
      _ ≤ _ := by
        rw [← tsum_geometric_of_lt_one hq₀ hq₁]
        exact (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ (fun k _ => pow_nonneg hq₀ _)
  have hDy : dyadicSourceTerm rate c R j * dyadicWeight b j =
      dyadicSourceTerm (rate+b) c R j := by
    unfold dyadicSourceTerm
    rw [mul_right_comm]
    congr 1
    simp only [dyadicWeight, ← Real.exp_add]
    congr 1
    ring
  apply (hD j).trans
  rw [Finset.sum_congr rfl hFactor, ← Finset.mul_sum, tsum_geometric_of_lt_one hs₀ hs₁]
  have hw : 0 ≤ dyadicWeight b j := (Real.exp_pos _).le
  have hPos : 0 ≤ dyadicSourceTerm rate c R j := by unfold dyadicSourceTerm dyadicWeight; positivity
  calc
    _ ≤ dyadicSourceTerm rate c R j *
        (E * (dyadicWeight b j * (1-q)⁻¹) + A * dyadicWeight b j * (1-s)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hw) hE) le_rfl) hPos
    _ = _ := by rw [← hDy]; ring

/-- The physical shell difference is split at the first merger. A
pre-merger mark carries a short-memory factor to the merger, and a
post-merger mark carries the geometric bound on its extra height.
Taking absolute sums retains the merger's spatial factor in both sums. -/
theorem sharpTwoEdgeMergerShellBound_of_markedSplit
    {D : ℂ} {I : Type*} (early late : ℕ → Finset I)
    (E A : ℕ → I → ℂ) (j : ℕ) (rate b γ c distance e a s : ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s < 1)
    (hReadout : D = (∑ k ∈ Finset.range (j+1), ∑ t ∈ early k, E k t) +
      ∑' k : ℕ, ∑ t ∈ late k, A k t)
    (hEarly : ∀ k ≤ j, (∑ t ∈ early k, ‖E k t‖) ≤
      dyadicSourceTerm rate c distance j * e * (dyadicWeight γ (j-k) * dyadicWeight b k))
    (hLate : ∀ k, (∑ t ∈ late k, ‖A k t‖) ≤
      dyadicSourceTerm rate c distance j * a * dyadicWeight b j * s^k) :
    ‖D‖ ≤ dyadicSourceTerm rate c distance j *
      (e * (∑ k ∈ Finset.range (j+1), dyadicWeight γ (j-k) * dyadicWeight b k) +
        a * dyadicWeight b j * (∑' k : ℕ, s^k)) := by
  let L (k : ℕ) := ∑ t ∈ late k, A k t
  let K := dyadicSourceTerm rate c distance j * a * dyadicWeight b j
  have hL (k : ℕ) : ‖L k‖ ≤ K * s^k := (norm_sum_le _ _).trans (hLate k)
  have hSum : Summable (fun k : ℕ => K * s^k) :=
    (summable_geometric_of_lt_one hs₀ hs₁).mul_left _
  have hNorm : Summable (fun k => ‖L k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hL hSum
  have hTail : ‖∑' k, L k‖ ≤ K * (∑' k : ℕ, s^k) := by
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hNorm).trans (hNorm.tsum_le_tsum hL hSum)
  rw [hReadout]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (∑ k ∈ Finset.range (j+1), dyadicSourceTerm rate c distance j * e *
          (dyadicWeight γ (j-k) * dyadicWeight b k)) + K * (∑' k : ℕ, s^k) :=
      add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk =>
        (norm_sum_le _ _).trans (hEarly k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))) hTail
    _ = _ := by rw [← Finset.mul_sum]; dsimp [K]; ring

/-- Apply the merger-scale mark budgets to the actual bulk two-edge
cumulant. The fixed ultraviolet contribution covers an initial scalar
contact block. The two finite-source functionals retain their own
labeled supports and directional marks. -/
theorem sharpTwoEdgeCumulant_of_mergerMarkBudgets
    {ν : TiltedIsing.Impl.Transfer.StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {rate b γ κ c s E A Auv : ℝ}
    (hb : b < γ) (hκ : 0 ≤ κ) (hRate : 2 + κ ≤ rate+b)
    (hc : 0 < c) (hs₀ : 0 ≤ s) (hs₁ : s < 1) (hE : 0 ≤ E) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F G : Finset CoefficientRgEdge) (R : CoefficientRgFiniteSourceFunctional G)
      (edge : Fin 2 → CoefficientRgEdge) (he : ∀ i, edge i ∈ F)
      (w : Fin 2 → CoefficientRgFiniteSource G) (distance : ℝ), 0 ≤ distance →
      let S := B.sourceFunctional F
      let v (i : Fin 2) := Pi.single ⟨edge i, he i⟩ (1 : ℂ)
      (∀ J, AnalyticOnNhd ℂ
        (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) (Metric.ball 0 S.smallerRadius)) →
      (∀ J, AnalyticOnNhd ℂ
        (coefficientRgSourceTruncation G R.ultraviolet R.scaleTerm J) (Metric.ball 0 R.smallerRadius)) →
      ‖iteratedFDeriv ℂ 2 S.ultraviolet 0 v - iteratedFDeriv ℂ 2 R.ultraviolet 0 w‖ ≤
        Auv * (1 + distance) ^ (-(2 + κ)) →
      (∀ j, ‖iteratedFDeriv ℂ 2 (S.scaleTerm j) 0 v -
        iteratedFDeriv ℂ 2 (R.scaleTerm j) 0 w‖ ≤ dyadicSourceTerm rate c distance j *
          (E * (∑ k ∈ Finset.range (j+1), dyadicWeight γ (j-k) * dyadicWeight b k) +
            A * dyadicWeight b j * (∑' k : ℕ, s^k))) →
      ‖(coefficientRgEdgeCumulant ν 2 edge : ℂ) - iteratedFDeriv ℂ 2 R.limit 0 w‖ ≤
        (Auv + C) * (1 + distance) ^ (-(2 + κ)) := by
  have hq : (2 : ℝ)^(-(γ-b)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hConst : 0 ≤ E * (1 - (2 : ℝ)^(-(γ-b)))⁻¹ + A * (1-s)⁻¹ := by
    positivity [sub_pos.mpr hq, sub_pos.mpr hs₁]
  obtain ⟨C, hC, hCmp⟩ := sharpTwoEdgeCumulant_of_scalarShellComparison
    (Auv := Auv) B hκ hRate hc hConst
  refine ⟨C, hC, ?_⟩
  intro F G R edge he w distance hd S v hS hR hUV hMarks
  apply hCmp F G R edge he w distance hd hS hR hUV
  exact sharpTwoEdgeMergerMajorant_of_markBudgets _ rate b γ c distance E A hb hE s hs₀ hs₁ hMarks

/-- A fixed-cutoff analytic covariance pairing may be read on any
coupling in its common disc once its interaction-order coefficients
have the ordered-chain limits. The pairing identity and the
order-by-order comparison are the two interfaces to the connected
Wick expansion. -/
theorem referenceMixedDensity_pairing_tendsto_of_chainCoefficients
    (cut : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (chain : ℕ → ℂ)
    (g Ward : ℂ) (R : ℝ≥0) (hR : 0 < R) (hg : ‖g‖ < R)
    (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSize : ∀ N r, ‖c N r‖ * (R : ℝ)^r ≤ A)
    (hDiff : ∀ N N' r, N ≤ N' → ‖c N' r - c N r‖ * (R : ℝ)^r ≤ A*θ^N)
    (hCut : ∀ᶠ N in atTop, cut N = ∑' r, c N r * g^r)
    (hOrder : ∀ r, Tendsto (fun N => c N r * g^r) atTop (𝓝 (chain r)))
    (hChain : HasSum chain Ward) :
    Tendsto cut atTop (𝓝 Ward) := by
  obtain ⟨b, hb, _, _, hLim⟩ :=
    referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise c R hR A θ hθ₀ hθ₁ hSize hDiff
  have heq (r : ℕ) : b r * g^r = chain r :=
    tendsto_nhds_unique ((hb r).mul_const _) (hOrder r)
  have h := hLim.tendsto_at (mem_ball_zero_iff.mpr hg)
  simp only [heq, hChain.tsum_eq] at h
  exact h.congr' (hCut.mono fun _ eq => eq.symm)

/-- The full mixed connected cutoff covariance tested at a periodic
transfer. The adapted position variable is mapped by the dual of
the inverse momentum chart. This uses the Fourier-series convention
in which inversion carries one inverse torus area. -/
@[expose] noncomputable def referenceMixedDensityCutoffTransfer
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (k : ℤ × ℤ) (ω : Bool) : ℂ :=
  let p : ℝ × ℝ := (2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))
  ∫ x : ℝ × ℝ in (Set.Icc 0 L) ×ˢ (Set.Icc 0 L),
    let y := (momentumPairing (P.momentumChart.symm (1, 0)) x,
      momentumPairing (P.momentumChart.symm (0, 1)) x)
    Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) *
      referenceTwoEdgeCovariance P L hL N false (!ω) ω y

/-- On the common finite carrier the native ordered density is the
negative of the black–white density in the adapted chart. The sign
appears once per insertion, so it cancels in a connected pair.
The chart condition uses the adjoint change of position coordinates. -/
theorem referenceTwoEdgeBilinear_density_eq_neg_adapted
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (x y : ℝ × ℝ)
    (hChart : ∀ k, momentumPairing (P.momentumChart k) x = momentumPairing k y) :
    referenceTwoEdgeBilinear P L hL N false ω x =
      -referenceDensityTorusDensity L hL N ω y := by
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let B := referenceUV_colourLinear blackVector (referenceUV_positionProbe L hL N ω y)
  let W := referenceUV_colourLinear whiteVector (referenceUV_positionProbe L hL N ω (-y))
  have hf (plus : Bool) :
      gmt20WardField P L hL N plus ω x = ExteriorAlgebra.ι ℂ (if plus then W else B) := by
    have hp (k : ℤ × ℤ) :
        (if plus then Complex.I else -Complex.I) *
            (momentumPairing (P.momentumChart (referenceDensityPhysicalModeMomentum L k)) x : ℂ) =
          referenceDensityTorusRawFourierPhase L k (if plus then -y else y) := by
      rw [hChart, referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum_eq_physicalModeMomentum]
      cases plus
      · rfl
      · simp [momentumPairing, Prod.fst_neg, Prod.snd_neg]
        ring
    cases plus <;>
      simp only [gmt20WardField, B, W, Bool.false_eq_true, ite_false, ite_true,
        referenceUV_colourLinear, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun,
        LinearEquiv.refl_apply, map_sum, map_smul] <;>
      apply Finset.sum_congr rfl <;> intro i _
    · have hi := hp (referenceDensityTorusDecode L hL N i).2.val
      simp only [Bool.false_eq_true, ite_false] at hi
      simp only [referenceUV_positionProbe, ← hi, psiB, blackVector, ite_smul, zero_smul]
    · have hi := hp (referenceDensityTorusDecode L hL N i).2.val
      simp only [ite_true] at hi
      simp only [referenceUV_positionProbe, ← hi, psiW, whiteVector, ite_smul, zero_smul]
  rw [referenceTwoEdgeBilinear_density, hf true, hf false,
    referenceDensityTorusDensity_eq_referenceUVPositionDensity]
  exact generator_anticommute d W B

private theorem referenceDensityMomentumPairing_dual
    (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (k x : ℝ × ℝ) :
    momentumPairing (M k) x =
      momentumPairing k (momentumPairing (M (1, 0)) x, momentumPairing (M (0, 1)) x) := by
  have h : k = k.1 • ((1, 0) : ℝ × ℝ) + k.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hm := congrArg M h
  simp only [map_add, map_smul] at hm
  rw [hm]
  simp only [momentumPairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- In the cutoff Fourier integral the native bilinears at physical
positions reduce to adapted density insertions on the same finite
carrier. The Gaussian and quartic insertion are the native ones,
and the two ordering signs cancel before taking any limits. -/
theorem referenceMixedDensityCutoffTransfer_eq_adapted
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (k : ℤ × ℤ) (ω : Bool) :
    referenceMixedDensityCutoffTransfer P L hL N k ω =
      ∫ x : ℝ × ℝ in (Set.Icc 0 L) ×ˢ (Set.Icc 0 L),
        let p : ℝ × ℝ := (2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))
        let A := referenceDensityTorusDensity L hL N (!ω) x
        let B := referenceDensityTorusDensity L hL N ω 0
        let W := gmt20WardInsertion P L hL N
        Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) *
          (W (A * B) / W 1 - W A * W B / (W 1)^2) := by
  let W := gmt20WardInsertion P L hL N
  let G := gaussianExpectationLinearMap (gmt20WardGaussianKernel P L hL N)
    (gmt20WardGaussianKernel_det_ne_zero P L hL N)
  let E := grassmannExp (gmt20WardInteraction P L hL N)
    (gmt20WardInteraction_even_zeroScalar P L hL N).1
    (gmt20WardInteraction_even_zeroScalar P L hL N).2
  have hNeg (v : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
      W (-v) = -W v := by
    have h : G (E * -v) = -G (E * v) := by rw [mul_neg, map_neg]
    simpa only [G, gaussianExpectationLinearMap_apply, E, W, gmt20WardInsertion] using h
  unfold referenceMixedDensityCutoffTransfer
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro x _
  let y := (momentumPairing (P.momentumChart.symm (1, 0)) x,
    momentumPairing (P.momentumChart.symm (0, 1)) x)
  have hChart (p : ℝ × ℝ) : momentumPairing (P.momentumChart p) y = momentumPairing p x := by
    have h := referenceDensityMomentumPairing_dual P.momentumChart.symm.toContinuousLinearMap
      (P.momentumChart p) x
    change momentumPairing (P.momentumChart.symm (P.momentumChart p)) x =
      momentumPairing (P.momentumChart p) y at h
    rw [P.momentumChart.symm_apply_apply] at h
    exact h.symm
  have hZero (p : ℝ × ℝ) : momentumPairing (P.momentumChart p) 0 = momentumPairing p 0 := by
    simp [momentumPairing]
  let p : ℝ × ℝ := (2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))
  apply congrArg (fun C : ℂ => Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) * C)
  unfold referenceTwoEdgeCovariance
  dsimp only
  rw [referenceTwoEdgeBilinear_density_eq_neg_adapted P L hL N (!ω) y x hChart,
    referenceTwoEdgeBilinear_density_eq_neg_adapted P L hL N ω 0 0 hZero, neg_mul_neg]
  change _ / W 1 - W (-referenceDensityTorusDensity L hL N (!ω) x) *
    W (-referenceDensityTorusDensity L hL N ω 0) / (W 1)^2 = _
  rw [hNeg, hNeg, neg_mul_neg]

/-- At nonzero transfer, the Taylor expansion of the full connected
cutoff pairing has the ordered-chain limit if all other connected
order contributions vanish on UV removal. The smallness condition is
the strict bound on the limiting geometric ratio. -/
theorem referenceMixedDensity_cutoffTransfer_tendsto_of_orderRemainders
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool)
    (c : ℕ → ℕ → ℂ) (R : ℝ≥0) (hR : 0 < R)
    (hg : |P.bareQuartic| < R) (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSize : ∀ N r, ‖c N r‖ * (R : ℝ)^r ≤ A)
    (hDiff : ∀ N N' r, N ≤ N' → ‖c N' r - c N r‖ * (R : ℝ)^r ≤ A*θ^N)
    (hCut : ∀ᶠ N in atTop, referenceMixedDensityCutoffTransfer P L hL N k ω =
      ∑' r, c N r * (P.bareQuartic : ℂ)^r) :
    let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) *
      P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    let d := σ / ((4 * Real.pi : ℝ) : ℂ)
    let τv := -(d * v)
    ‖d * v‖ < 1 →
    (∀ r, Tendsto (fun N => c N r * (P.bareQuartic : ℂ)^r -
      referenceDensityAlternatingChain (fun a => -σ * referenceDensityTorusBubble L hL N a k)
        v r (!ω) ω) atTop (𝓝 0)) →
    Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω)
      atTop (𝓝 (-(d * τv) / (1 - τv^2))) := by
  intro σ v d τv hv hRemainder
  have hg' : ‖(P.bareQuartic : ℂ)‖ < (R : ℝ) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hg
  have hChain := referenceDensityExplicitBubble_mixedChain_hasSum_ward L hL k hk σ v (!ω) hv
  simp only [Bool.not_not] at hChain
  apply referenceMixedDensity_pairing_tendsto_of_chainCoefficients _ c _ _ _ R hR hg' A θ
    hθ₀ hθ₁ hSize hDiff hCut _ hChain
  intro r
  have h := (hRemainder r).add
    (referenceDensityCutoffOrderedChain_tendsto_explicit L hL k hk σ v r (!ω) ω)
  simpa only [sub_add_cancel, zero_add] using h

/-- A partition into pairs has just one permutation representative:
the partner of a given occurrence is the only other member of its
cycle. This makes the paired and non-paired pieces disjoint. -/
private theorem referenceDensity_pairPermutation_unique
    {q : ℕ} (σ τ : Equiv.Perm (Fin q))
    (hInv : Function.Involutive σ) (hFixed : ∀ i, σ i ≠ i)
    (hSame : Equiv.Perm.SameCycle.setoid σ = Equiv.Perm.SameCycle.setoid τ) :
    σ = τ := by
  have hPow : σ ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat]
    apply Equiv.ext
    intro i
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hInv i
  have hOrbit {i j : Fin q} (h : σ.SameCycle i j) : j = i ∨ j = σ i := by
    obtain ⟨k, hk⟩ := h
    have he : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hShift : σ ^ k = σ ^ (k % 2) := by
      nth_rw 1 [← Int.emod_add_mul_ediv k 2]
      rw [zpow_add, zpow_mul, hPow, one_zpow, mul_one]
    rw [hShift] at hk
    rcases he with he | he
    · left; simpa [he] using hk.symm
    · right; simpa [he] using hk.symm
  apply Equiv.ext
  intro i
  have hτ₁ : τ.SameCycle i (σ i) := by
    change (Equiv.Perm.SameCycle.setoid τ).r i (σ i)
    rw [← hSame]
    exact (Equiv.Perm.SameCycle.refl σ i).apply_right
  have hτ₂ : σ.SameCycle i (τ i) := by
    change (Equiv.Perm.SameCycle.setoid σ).r i (τ i)
    rw [hSame]
    exact (Equiv.Perm.SameCycle.refl τ i).apply_right
  rcases hOrbit hτ₂ with h | h
  · exact False.elim (hFixed i (hτ₁.eq_of_left h).symm)
  · exact h.symm

/-- The part of a selected two-source Wick weight whose cycles are
all pairs, before the common exterior sign and the transfer sum. -/
@[expose] noncomputable def referenceDensityTorusPairedWickWeight
    (L : ℝ) (hL : 0 < L) (N : ℕ) {r q : ℕ}
    (owner : Fin q → Fin 2 ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) : ℂ :=
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
    if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧
        Function.Involutive σ ∧ ∀ i, σ i ≠ i then
      ∏ j : Quotient S, referenceDensityGroupedCycleWeight
        (fun i : {i : Fin q // Quotient.mk S i = j} =>
          referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
        (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
          (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)
    else 0

/-- The exact two-source selected Wick expansion splits into paired
and non-paired cycle partitions. The two-source vertex set is
nonempty, so the top reachable setoid is equivalent to connectedness. -/
theorem referenceDensityTorusGroupedWickWeight_eq_paired_add_nonPaired
    (L : ℝ) (hL : 0 < L) (N r : ℕ)
    (degree : Fin 2 ⊕ₗ Fin r → ℕ)
    (chirality : (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
    (transfer : (v : Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ) :
    let q := Fintype.card (Σ v, Fin (degree v))
    let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
    let owner (i : Fin q) := (e.symm i).1
    let χ (i : Fin q) := chirality (e.symm i).1 (e.symm i).2
    let p (i : Fin q) := transfer (e.symm i).1 (e.symm i).2
    referenceDensityTorusGroupedWickWeight L hL N degree chirality transfer =
      (referenceDensityPairedOccurrenceFamily owner).wickSign *
        (referenceDensityTorusPairedWickWeight L hL N owner χ p +
          referenceDensityTorusNonPairedWickWeight L hL N owner χ p) := by
  intro q e owner χ p
  unfold referenceDensityTorusGroupedWickWeight referenceDensityTorusPairedWickWeight
    referenceDensityTorusNonPairedWickWeight
  dsimp only
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  let P := Equiv.Perm.SameCycle.setoid (α := Fin q)
  have hc (σ : Equiv.Perm (Fin q)) :
      (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ ↔
        (diracWickContractionGraph owner owner σ).Connected := by
    let T := diracWickContractionGraph owner owner σ
    constructor
    · intro h
      let _ : Nonempty (Fin 2 ⊕ₗ Fin r) := ⟨Sum.inl 0⟩
      apply SimpleGraph.Connected.mk
      intro u v
      change T.reachableSetoid.r u v
      rw [show T.reachableSetoid = ⊤ from h]
      trivial
    · intro h
      ext u v
      exact ⟨fun _ => trivial, fun _ => h.preconnected u v⟩
  let IsPair (σ : Equiv.Perm (Fin q)) := Function.Involutive σ ∧ ∀ i, σ i ≠ i
  let W := ∏ j : Quotient S, referenceDensityGroupedCycleWeight
      (fun i : {i : Fin q // Quotient.mk S i = j} =>
        referenceDensityTorusDensityMatrix L hL N (χ i.val) (p i.val))
      (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
        (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)
  change (if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
      then W else 0) =
    (if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧ IsPair σ
      then W else 0) +
    (if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧ ¬IsPair σ
      then W else 0)
  simp only [hc]
  by_cases hp : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected ∧ IsPair σ
  · obtain ⟨σ, he, hConn, hPair⟩ := hp
    have hTotal : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected :=
      ⟨σ, he, hConn⟩
    have hNone : ¬ ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).Connected ∧
        ¬ IsPair τ := by
      rintro ⟨τ, he', _, hnp⟩
      have hEq := referenceDensity_pairPermutation_unique σ τ hPair.1 hPair.2 (he.trans he'.symm)
      exact hnp (hEq ▸ hPair)
    simp only [ite_eq_left hTotal, ite_eq_left (show ∃ σ, P σ = S ∧
      (diracWickContractionGraph owner owner σ).Connected ∧ IsPair σ from ⟨σ, he, hConn, hPair⟩),
      ite_eq_right hNone, add_zero]
  · by_cases hTotal : ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).Connected
    · obtain ⟨σ, he, hConn⟩ := hTotal
      have hNon : ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).Connected ∧
          ¬ IsPair τ := ⟨σ, he, hConn, fun h => hp ⟨σ, he, hConn, h⟩⟩
      simp only [ite_eq_left (show ∃ σ, P σ = S ∧
        (diracWickContractionGraph owner owner σ).Connected from ⟨σ, he, hConn⟩),
        ite_eq_right hp, ite_eq_left hNon, zero_add]
    · have hNone : ¬ ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).Connected ∧
          ¬ IsPair τ := fun ⟨τ, he, hConn, _⟩ => hTotal ⟨τ, he, hConn⟩
      simp only [ite_eq_right hTotal, ite_eq_right hp, ite_eq_right hNone, add_zero]

/-- At fixed nonzero transfer, the actual non-paired Wick terms vanish
after summing the interaction transfers. The finite identification
splits the full covariance coefficient into the ordered-chain term
and this concrete non-paired remainder. -/
theorem referenceMixedDensity_cutoffTransfer_tendsto_of_wickDecomposition
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool)
    (coeff : ℕ → ℕ → ℂ) (R : ℝ≥0) (hR : 0 < R) (hg : |P.bareQuartic| < R)
    (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSize : ∀ N r, ‖coeff N r‖ * (R : ℝ)^r ≤ A)
    (hDiff : ∀ N N' r, N ≤ N' → ‖coeff N' r - coeff N r‖ * (R : ℝ)^r ≤ A*θ^N)
    (hCut : ∀ᶠ N in atTop, referenceMixedDensityCutoffTransfer P L hL N k ω =
      ∑' r, coeff N r * (P.bareQuartic : ℂ)^r)
    (vHat : (ℤ × ℤ) → ℂ) (hvHat : Summable (fun x => ‖vHat x‖))
    (weight : ℕ → ℂ)
    (owner : (r : ℕ) → Fin (2 + 2*r) → Fin 2 ⊕ₗ Fin r)
    (χ : (r : ℕ) → Fin (2+2*r) → Bool)
    (p : (r : ℕ) → (Fin r → ℤ × ℤ) → Fin (2+2*r) → ℤ × ℤ)
    (z : (r : ℕ) → (Fin r → ℤ × ℤ) → Fin 2 ⊕ₗ Fin r → Bool)
    (hz : ∀ r t i, z r t (owner r i) = decide (p r t i = 0))
    (s : (r : ℕ) → Fin (2+2*r)) (hs : ∀ r t, p r t (s r) ≠ 0)
    (allowed : (r : ℕ) → ℕ → (Fin r → ℤ × ℤ) → Bool) :
    let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) *
      P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    let d := σ / ((4 * Real.pi : ℝ) : ℂ)
    let τv := -(d * v)
    ‖d * v‖ < 1 →
    (∀ N r, coeff N r * (P.bareQuartic : ℂ)^r =
      referenceDensityAlternatingChain (fun a => -σ * referenceDensityTorusBubble L hL N a k)
        v r (!ω) ω +
      weight r * (∑' t : Fin r → ℤ × ℤ, (∏ i, vHat (t i)) *
        (if allowed r N t then
          referenceDensityTorusNonPairedWickWeight L hL N (owner r) (χ r) (p r t) else 0))) →
    Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω)
      atTop (𝓝 (-(d * τv) / (1 - τv^2))) := by
  intro σ v d τv hSmall hSplit
  dsimp only [σ, v] at hSplit
  apply referenceMixedDensity_cutoffTransfer_tendsto_of_orderRemainders
    P L hL k hk ω coeff R hR hg A θ hθ₀ hθ₁ hSize hDiff hCut hSmall
  intro r
  simpa only [hSplit, add_sub_cancel_left, mul_zero] using
    (referenceDensityTorusNonPairedWickTransferSum_tendsto_zero L hL hL₁
      (owner r) (χ r) (p r) (z r) (hz r) (s r) (hs r) vHat hvHat (allowed r)).const_mul (weight r)

/-- For the actual GMT20 separated-point cutoff covariance.
The building blocks are the polynomial residual after nonzero-transfer
identification and a decaying majorant along every separated ray.
The finite-cutoff bound supplies the ray-decay premise. -/
theorem referenceMixedDensity_cutoffLimit_eq_chainInverse_of_polynomialResidual
    (P : GMT20WardTorusParameters) (A : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (cov : Bool → ReferenceDensityGreenPlane → ℂ)
    (hCut : ∀ ω x, x ≠ 0 →
      ReferenceTwoEdgeCutoffLimit P false (!ω) ω (x 0, x 1) (cov ω x))
    (bound : Bool → ReferenceDensityGreenPlane → ℝ → ℝ)
    (hDecay : ∀ ω x, x ≠ 0 → Tendsto (bound ω x) atTop (𝓝 0))
    (hBound : ∀ ω x, x ≠ 0 → ∀ᶠ t : ℝ in atTop, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ hL : 0 < L.val, ∀ᶠ N : ℕ in atTop,
        ‖referenceTwoEdgeCovariance P L.val hL N false (!ω) ω
            ((t • x) 0, (t • x) 1)‖ ≤ bound ω x t)
    (hResidual : ∀ ω (x : ReferenceDensityGreenPlane), x ≠ 0 →
      ∃ Q : Polynomial ℂ, ∀ t : ℝ, t ≠ 0 →
        cov ω (t • x) - (𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) (t • x) =
          Q.eval (t : ℂ)) :
    ∀ ω x, x ≠ 0 → ReferenceTwoEdgeCutoffLimit P false (!ω) ω (x 0, x 1)
      ((𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) x) := by
  have hRay ω x (hx : x ≠ 0) := referenceMixedDensity_rayDecay_of_cutoffBound
    P ω x hx (cov ω) (hCut ω) (bound ω x) (hDecay ω x hx) (hBound ω x hx)
  intro ω x hx
  rw [← referenceMixedDensity_eq_inverseFourier_of_rayDecay A (cov ω)
    (hRay ω) (hResidual ω) x hx]
  exact hCut ω x hx

end TiltedIsing.Impl.RG

/-!
## Statements for the internal localized estimates

These are helper statements.

### `sharpTwoEdgeMergerShellBound_of_markedSplit`

```lean
theorem sharpTwoEdgeMergerShellBound_of_markedSplit
 {D: ℂ} {I: Type*} (early late: ℕ → Finset I)
 (E A: ℕ → I → ℂ) (j: ℕ) (rate b γ c distance e a s: ℝ)
 (hs₀ : 0 ≤ s) (hs₁ : s < 1)
 (hReadout: D = (∑ k ∈ Finset.range (j+1), ∑ t ∈ early k, E k t) +
 ∑' k: ℕ, ∑ t ∈ late k, A k t)
 (hEarly: ∀ k ≤ j, (∑ t ∈ early k, ‖E k t‖) ≤
 dyadicSourceTerm rate c distance j * e * (dyadicWeight γ (j-k) * dyadicWeight b k))
 (hLate: ∀ k, (∑ t ∈ late k, ‖A k t‖) ≤
 dyadicSourceTerm rate c distance j * a * dyadicWeight b j * s^k):
 ‖D‖ ≤ dyadicSourceTerm rate c distance j *
 (e * (∑ k ∈ Finset.range (j+1), dyadicWeight γ (j-k) * dyadicWeight b k) +
 a * dyadicWeight b j * (∑' k: ℕ, s^k))
```

- §5.7.2 [`sec:height-covariance`]. `hReadout` gives the identity at the first merger. `hEarly` pays for each mark before the merger, and `hLate` pays for marks above it.
- The conclusion retains the common fixed-position decay while summing the early marks and the absolutely summable late marks.

### `referenceDensityTorusGroupedWickWeight_eq_paired_add_nonPaired`

```lean
theorem referenceDensityTorusGroupedWickWeight_eq_paired_add_nonPaired
 (L: ℝ) (hL: 0 < L) (N r: ℕ)
 (degree: Fin 2 ⊕ₗ Fin r → ℕ)
 (chirality: (v: Fin 2 ⊕ₗ Fin r) → Fin (degree v) → Bool)
 (transfer: (v: Fin 2 ⊕ₗ Fin r) → Fin (degree v) → ℤ × ℤ):
 let q := Fintype.card (Σ v, Fin (degree v))
 let e: (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
 let owner (i: Fin q) := (e.symm i).1
 let χ (i: Fin q) := chirality (e.symm i).1 (e.symm i).2
 let p (i: Fin q) := transfer (e.symm i).1 (e.symm i).2
 referenceDensityTorusGroupedWickWeight L hL N degree chirality transfer =
 (referenceDensityPairedOccurrenceFamily owner).wickSign *
 (referenceDensityTorusPairedWickWeight L hL N owner χ p +
 referenceDensityTorusNonPairedWickWeight L hL N owner χ p)
```

- §5.7.2 [`sec:height-covariance`]; §5.7.3 [`sec:height-gaussianity`]. The finitary expansion uses two distinct labeled source vertices and `r` interaction vertices. `degree, chirality, transfer` are the selected Fourier word.
- The right side splits the actual grouped weight into paired and non-paired cycle partitions with the common exterior sign intact.

### `referenceTwoEdgeBilinear_density_eq_neg_adapted`

```lean
theorem referenceTwoEdgeBilinear_density_eq_neg_adapted
 (P: GMT20WardTorusParameters) (L: ℝ) (hL: 0 < L) (N: ℕ)
 (ω : Bool) (x y: ℝ × ℝ)
 (hChart: ∀ k, momentumPairing (P.momentumChart k) x = momentumPairing k y):
 referenceTwoEdgeBilinear P L hL N false ω x =
 -referenceDensityTorusDensity L hL N ω y
```

- GMT20 (4.7), (4.10) and §5.7.2 [`sec:height-covariance`]. The fields are on the same retained-mode carrier. `hChart` specifies the dual change of coordinates.
- The two field factors retain their inverse volume normalization. Reversing their order introduces the sign in the conclusion.

### `referenceMixedDensityCutoffTransfer_eq_adapted`

```lean
theorem referenceMixedDensityCutoffTransfer_eq_adapted
 (P: GMT20WardTorusParameters) (L: ℝ) (hL: 0 < L)
 (N: ℕ) (k: ℤ × ℤ) (ω : Bool):
 referenceMixedDensityCutoffTransfer P L hL N k ω =
 ∫ x: ℝ × ℝ in (Set.Icc 0 L) ×ˢ (Set.Icc 0 L),
 let p: ℝ × ℝ := (2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))
 let A := referenceDensityTorusDensity L hL N (!ω) x
 let B := referenceDensityTorusDensity L hL N ω 0
 let W := gmt20WardInsertion P L hL N
 Complex.exp (-Complex.I * (momentumPairing p x: ℂ)) *
 (W (A * B) / W 1 - W A * W B / (W 1)^2)
```

- §5.7.2 [`sec:height-covariance`]. For every cutoff and periodic transfer, the dual chart in the Fourier integral is the one from the momentum chart of the native model.
- The conclusion keeps the same finite Gaussian expectation and quartic insertion. The density ordering signs cancel in the full connected pair.

### `referenceMixedDensity_cutoffTransfer_tendsto_of_wickDecomposition`

```lean
theorem referenceMixedDensity_cutoffTransfer_tendsto_of_wickDecomposition
 (P: GMT20WardTorusParameters) (L: ℝ) (hL: 0 < L) (hL₁ : 1 ≤ L)
 (k: ℤ × ℤ) (hk: k ≠ 0) (ω : Bool)
 (coeff: ℕ → ℕ → ℂ) (R: ℝ≥0) (hR: 0 < R) (hg: |P.bareQuartic| < R)
 (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
 (hSize: ∀ N r, ‖coeff N r‖ * (R: ℝ)^r ≤ A)
 (hDiff: ∀ N N' r, N ≤ N' → ‖coeff N' r - coeff N r‖ * (R: ℝ)^r ≤ A*θ^N)
 (hCut: ∀ᶠ N in atTop, referenceMixedDensityCutoffTransfer P L hL N k ω =
 ∑' r, coeff N r * (P.bareQuartic: ℂ)^r)
 (vHat: (ℤ × ℤ) → ℂ) (hvHat: Summable (fun x => ‖vHat x‖))
 (weight: ℕ → ℂ)
 (owner: (r: ℕ) → Fin (2 + 2*r) → Fin 2 ⊕ₗ Fin r)
 (χ : (r: ℕ) → Fin (2+2*r) → Bool)
 (p: (r: ℕ) → (Fin r → ℤ × ℤ) → Fin (2+2*r) → ℤ × ℤ)
 (z: (r: ℕ) → (Fin r → ℤ × ℤ) → Fin 2 ⊕ₗ Fin r → Bool)
 (hz: ∀ r t i, z r t (owner r i) = decide (p r t i = 0))
 (s: (r: ℕ) → Fin (2+2*r)) (hs: ∀ r t, p r t (s r) ≠ 0)
 (allowed: (r: ℕ) → ℕ → (Fin r → ℤ × ℤ) → Bool):
 let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val: ℝ): ℂ)⁻¹
 let v: ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ): ℂ) *
 P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
 let d := σ / ((4 * Real.pi: ℝ): ℂ)
 let τv := -(d * v)
 ‖d * v‖ < 1 →
 (∀ N r, coeff N r * (P.bareQuartic: ℂ)^r =
 referenceDensityAlternatingChain (fun a => -σ * referenceDensityTorusBubble L hL N a k)
 v r (!ω) ω +
 weight r * (∑' t: Fin r → ℤ × ℤ, (∏ i, vHat (t i)) *
 (if allowed r N t then
 referenceDensityTorusNonPairedWickWeight L hL N (owner r) (χ r) (p r t) else 0))) →
 Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω)
 atTop (𝓝 (-(d * τv) / (1 - τv^2)))
```

- §5.7.2 [`sec:height-covariance`]. `hCut` is the finite connected cutoff covariance expansion and `hSize, hDiff` are its named pairwise analytic bounds. The final equality premise identifies each finite coefficient with the paired chain and the non-paired Wick transfer sum. `weight r` carries the order-specific scalar factors.
- `hk` restricts this transfer statement to nonzero momentum, and the strict geometric-ratio bound justifies summing all interaction orders. The conclusion is the chain value for the full connected pairing at that transfer.

### `referenceMixedDensity_cutoffLimit_eq_chainInverse_of_polynomialResidual`

```lean
theorem referenceMixedDensity_cutoffLimit_eq_chainInverse_of_polynomialResidual
 (P: GMT20WardTorusParameters) (A: SchwartzMap ReferenceDensityGreenPlane ℂ)
 (cov: Bool → ReferenceDensityGreenPlane → ℂ)
 (hCut: ∀ ω x, x ≠ 0 →
 ReferenceTwoEdgeCutoffLimit P false (!ω) ω (x 0, x 1) (cov ω x))
 (bound: Bool → ReferenceDensityGreenPlane → ℝ → ℝ)
 (hDecay: ∀ ω x, x ≠ 0 → Tendsto (bound ω x) atTop (𝓝 0))
 (hBound: ∀ ω x, x ≠ 0 → ∀ᶠ t: ℝ in atTop, ∀ᶠ L: Set.Ici (1 : ℝ) in atTop,
 ∀ hL: 0 < L.val, ∀ᶠ N: ℕ in atTop,
 ‖referenceTwoEdgeCovariance P L.val hL N false (!ω) ω
 ((t • x) 0, (t • x) 1)‖ ≤ bound ω x t)
 (hResidual: ∀ ω (x: ReferenceDensityGreenPlane), x ≠ 0 →
 ∃ Q: Polynomial ℂ, ∀ t: ℝ, t ≠ 0 →
 cov ω (t • x) - (𝓕⁻ A: SchwartzMap ReferenceDensityGreenPlane ℂ) (t • x) =
 Q.eval (t: ℂ)):
 ∀ ω x, x ≠ 0 → ReferenceTwoEdgeCutoffLimit P false (!ω) ω (x 0, x 1)
 ((𝓕⁻ A: SchwartzMap ReferenceDensityGreenPlane ℂ) x)
```

- §5.7.2 [`sec:height-covariance`]. `hCut` identifies the iterated limit of the separated-point covariance. `hResidual` is the named position-space polynomial representation of a possible distribution supported at momentum zero.
- `hBound, hDecay` give the cutoff estimates along separated rays, and `referenceMixedDensity_rayDecay_of_cutoffBound` supplies the explicit ray-decay hypothesis of the exclusion. The conclusion gives the inverse Fourier value of the cutoff limit at every separated point.
-/
