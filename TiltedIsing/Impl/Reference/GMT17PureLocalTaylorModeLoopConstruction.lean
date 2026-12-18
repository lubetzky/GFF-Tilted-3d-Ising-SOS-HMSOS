-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMomentumLimit
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeConservation
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInversionLimits
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderLimit

/-! # From momentum graphs to the finite-torus construction

A finite list of independent loop sums for each prescribed mode
coefficient suffices for the fixed-order limits.
The graph representation is a proof obligation on the actual shell
readouts. The limit step uses GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- A mode shell order with no grid in the recurrence. The use of grid
size one in the prescribed history is valid by grid-size independence. -/
@[expose] noncomputable def taylorUnaveragedModeShellOrder (P : GMT20Parameters)
    (c0 t L : ℝ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) : Alg (irDim c0 L) :=
  let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
    (rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L 1 z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
  embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) W (n+1))

/-- The sampled anchored coefficients that prescribe the earlier
subtractions of the correction-free history. -/
@[expose] noncomputable def taylorPrescribedAnchoredOrder (P : GMT20Parameters)
    (c0 t L : ℝ) (N k n : ℕ) : LocalValues :=
  let z := P.pureLocalScalarRatio c0 t
  let f := (t : ℂ)*((L : ℂ)/N)^2
  let W q := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
    if q = 0 then f • taylorJetQuartic N else 0
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (z k))
  finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true (siteLogTotalOrder C W (n+1)))))

/-- At an admissible grid, the untrimmed readout uses the same
unaveraged mode map, with that grid's actual prescribed history. -/
theorem taylorCorrectionFreeShellOrder_eq_modeTest_of_admissibleGrid
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k n : ℕ)
    (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L)
    (hgrid : ∀ m ∈ irModes c0 L, 4*|m.1| < N ∧ 4*|m.2| < N)
    (i : LocalValuesComponent) :
    P.taylorCorrectionFreeShellOrder c0 t L N k i n =
      i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L
        (P.pureLocalScalarRatio c0 t) (P.taylorPrescribedAnchoredOrder c0 t L N) k n)) := by
  let z := P.pureLocalScalarRatio c0 t
  let r := P.taylorPrescribedAnchoredOrder c0 t L N
  let F (H : ℕ → Alg (irDim c0 L)) := i.get (finiteLocalValues c0 L
    (embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k)))
        (fun q => ExteriorAlgebra.map (splitModeGen (irDim c0 L))
          (rescaleEven (1+z k)⁻¹ (H q) + if q = 0 then (t : ℂ) • localQuartic c0 L else 0))
        (n+1))))
  have he : P.taylorModeHistoryOrder c0 t L N z r k =
      P.taylorModeHistoryOrder c0 t L 1 z r k :=
    funext (P.taylorModeHistoryOrder_gridSize_congr c0 t L hN Nat.one_pos z r k)
  calc
    _ = F (P.taylorModeHistoryOrder c0 t L N z r k) :=
      P.taylorCorrectionFreeShellOrder_eq_unaveraged_modeHistoryOrder c0 t hc hL hN k hsize hgrid i n
    _ = F (P.taylorModeHistoryOrder c0 t L 1 z r k) := congrArg F he
    _ = _ := rfl

/-- The centered order can be read directly in modes at every admissible
volume. The auxiliary site grid drops out of the recursion itself. -/
theorem taylorCorrectionFreeShellOrder_eq_modeTest_of_dyadicSize
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (k n : ℕ)
    (hvol : max (max 1 (c0/Real.pi)) (2*Real.pi/c0)*(2 : ℝ)^k ≤ L)
    (i : LocalValuesComponent) :
    P.taylorCorrectionFreeShellOrder c0 t L (limitGridSize c0 L) k i n =
      i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L
        (P.pureLocalScalarRatio c0 t) (P.taylorPrescribedAnchoredOrder c0 t L (limitGridSize c0 L)) k n)) := by
  obtain ⟨hL, _, hN, _, hgrid, _⟩ := limitGridSize_admissible_of_dyadicSize hc k hvol
  have hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hvol
  exact P.taylorCorrectionFreeShellOrder_eq_modeTest_of_admissibleGrid c0 t hc hL hN k n hsize hgrid i

private theorem taylorCorrectionFreeShellOrder_eventually_eq_modeTest
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) (k n : ℕ)
    (i : LocalValuesComponent) :
    (fun L => P.taylorCorrectionFreeShellOrder c0 t L (limitGridSize c0 L) k i n) =ᶠ[atTop]
      fun L => i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L
        (P.pureLocalScalarRatio c0 t) (P.taylorPrescribedAnchoredOrder c0 t L (limitGridSize c0 L)) k n)) := by
  filter_upwards [eventually_ge_atTop (max (max 1 (c0/Real.pi)) (2*Real.pi/c0)*(2 : ℝ)^k)]
    with L hvol
  exact P.taylorCorrectionFreeShellOrder_eq_modeTest_of_dyadicSize c0 t hc k n hvol i

/-- One term of a fixed-order mode expansion after the dependent
momenta have been solved. The external readout, including any
difference quotient, is included in the integrand. -/
structure TaylorModeLoopTerm (c0 : ℝ) where
  loops : ℕ
  integrand : ℝ → (Fin loops → ℝ × ℝ) → ℂ
  limitIntegrand : (Fin loops → ℝ × ℝ) → ℂ
  compact : ∀ᶠ L in atTop, ∀ p, (∃ j, c0 ≤ planeNorm (p j)) → integrand L p = 0
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L in atTop, ∀ p, ‖integrand L p‖ ≤ B
  converges : ∀ u q, Tendsto q atTop (𝓝 u) →
    Tendsto (fun L => integrand L (q L)) atTop (𝓝 (limitIntegrand u))

/-- Evaluation of the loop term with its cell-volume factors. -/
@[expose] noncomputable def TaylorModeLoopTerm.eval {c0 : ℝ} (F : TaylorModeLoopTerm c0) (L : ℝ) : ℂ :=
  ((2*Real.pi/L : ℝ) : ℂ)^(2*F.loops) *
    ∑ m ∈ Fintype.piFinset (fun _ : Fin F.loops => irModes c0 L),
      F.integrand L (fun j => adaptedMode L (m j))

/-- A finite loop expansion of the actual unaveraged shell tests
suffices for PureLocalConstruction, including the all-scale
eventual vacuum clause. The expansion is required only for endpoint
degree at least two, at positive shell index after the earlier limits. -/
theorem pureLocalConstruction_of_positiveScale_modeLoopExpansions
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hexpand : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ i, (∀ w, i ≠ LocalValuesComponent.value w) → ∀ n,
      ∃ (m : ℕ) (terms : Fin m → TaylorModeLoopTerm c0), ∀ᶠ L in atTop,
        i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L
          (P.pureLocalScalarRatio c0 t) (P.taylorPrescribedAnchoredOrder c0 t L (limitGridSize c0 L))
          k (n+1))) = ∑ j, (terms j).eval L) :
    P.PureLocalConstruction c0 := by
  apply P.pureLocalConstruction_of_positiveScale_fixedShellOrderLimits c0 hc ha₀
  intro t ht k hk hprior i hi n
  obtain ⟨m, terms, he⟩ := hexpand t ht k hk hprior i hi n
  have hterm (j : Fin m) : Tendsto (terms j).eval atTop (𝓝 (∫ u, (terms j).limitIntegrand u)) := by
    obtain ⟨B,hB,hbound⟩ := (terms j).bounded
    exact tendsto_antiperiodic_loopSum hc hB _ _ (terms j).compact hbound (terms j).converges
  refine ⟨_, (tendsto_finsetSum Finset.univ (fun j _ => hterm j)).congr' ?_⟩
  exact ((P.taylorCorrectionFreeShellOrder_eventually_eq_modeTest c0 t hc k (n+1) i).trans he).symm

end TiltedIsing.Impl.Reference.GMT20Parameters
