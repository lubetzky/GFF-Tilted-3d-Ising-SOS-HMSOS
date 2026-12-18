-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedLimit
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import Mathlib.Tactic

/-! # Fixed-period variation of the signed receiving history -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem continuousOn_shellCovariance_ratio
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (i : Fin (irDim c L)) :
    ContinuousOn (fun z => P.shellCovariance c L j z i) (ball (0 : ℂ) (1 / 2)) := by
  let x := adaptedMode L ((irEquiv c L).symm i).1.1
  let a := (P.irCutoff c j x : ℂ)
  have ha : ‖a‖ ≤ 1 := by
    simpa only [a, Complex.norm_real, Real.norm_of_nonneg (P.irCutoff_mem c j x).1]
      using (P.irCutoff_mem c j x).2
  have hn (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 2)) : 1 + z * a ≠ 0 := by
    have hsmall : ‖z * a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg z) ha).trans_lt
        ((mem_ball_zero_iff.mp hz).trans (by norm_num))
    intro he
    have he' : z * a = -1 := by linear_combination he
    simp [he'] at hsmall
  have hnum : Continuous (fun z : ℂ => (P.irShell c j x : ℂ) * (1 + z)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have hden : Continuous (fun z : ℂ => 1 + z * a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  unfold GMT20Parameters.shellCovariance GMT20Parameters.absorbedShell
  exact (continuousOn_const.mul (hnum.continuousOn.div hden.continuousOn hn)).div_const _

/-- At fixed physical period every finite-mode covariance entry is
continuous in the incoming ratio on the guarded disc. -/
theorem continuousOn_torusCovarianceAtRatio_ratio
    (D : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    ContinuousOn (fun z => torusCovarianceAtRatio D z j L χ ψ u v d e)
      (ball (0 : ℂ) (1 / 2)) := by
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_pi.mpr
  intro l
  unfold torusCovarianceAtRatio
  simp only [Matrix.of_apply]
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_const.mul (continuousOn_shellCovariance_ratio _ _ _ _ i)).mul
      continuousOn_const

/-- At fixed physical period the covariance matrices for all positions
and all ratios in a closed subdisc lie in one compact set. -/
theorem torusCovarianceAtRatio_compact_range
    (D : AdaptedInfraredCutoffData) (j : ℕ) (L ρ : ℝ) (hρ : ρ < 1 / 2) {q : ℕ}
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) :
    ∃ K : Set (Matrix (Fin q) (Fin q) ℂ), IsCompact K ∧
      ∀ z ∈ closedBall (0 : ℂ) ρ, ∀ u v,
        torusCovarianceAtRatio D z j L χ ψ u v d e ∈ K := by
  classical
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let X (i : Fin q) := nativeOrdinaryOccurrenceJet c L T a (χ i,true) ((d i).map E)
  let Y (i : Fin q) := nativeOrdinaryOccurrenceJet c L T a (ψ i,false) ((e i).map E)
  let C (z : ℂ) := P.shellCovariance c L j z
  have hC (l : Fin (irDim c L)) : ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖C z l‖ ≤ K := by
    have h := (continuousOn_shellCovariance_ratio P c L j l).norm.mono
      (closedBall_subset_ball hρ)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) ρ).bddAbove_image h
    exact ⟨K, fun z hz => hK ⟨z, hz, rfl⟩⟩
  choose J hJ using hC
  choose B hB using fun i : Fin q => nativeOrdinaryOccurrenceJet_norm_le c L T a
      (χ i,true) ((d i).map E)
  choose B' hB' using fun i : Fin q => nativeOrdinaryOccurrenceJet_norm_le c L T a
      (ψ i,false) ((e i).map E)
  let R (i k : Fin q) := ∑ l, B i * max 0 (J l) * B' k
  refine ⟨univ.pi (fun i => univ.pi (fun k => closedBall (0 : ℂ) (R i k))),
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall .., ?_⟩
  intro z hz u v
  refine mem_pi.mpr fun i _ => mem_pi.mpr fun k _ => mem_closedBall_zero_iff.mpr ?_
  change ‖∑ l, X i (u i) (phiIdx l false) * C z l * Y k (v k) (phiIdx l true)‖ ≤ R i k
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul
    (mul_le_mul ((norm_le_pi_norm _ _).trans (hB i (u i)))
      ((hJ l z hz).trans (le_max_right _ _)) (norm_nonneg _) ((norm_nonneg _).trans (hB i 0)))
    ((norm_le_pi_norm _ _).trans (hB' k (v k))) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans (hB i 0)) (le_max_left _ _))

/-- At a fixed finite placement measure, convergence in variation of
the incoming words and pointwise convergence of uniformly bounded
signed Wick densities imply convergence in variation of the pinned row. -/
theorem pinnedHistoryPushforward_etvDist_tendsto_of_cutoff
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z]
    (U : ℕ → ∀ i, VectorMeasure (X i) ℂ) [∀ N i, IsFiniteMeasure (U N i).variation]
    (V : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (V i).variation]
    (hUV : ∀ i, Tendsto (fun N => VectorMeasure.etvDist (U N i) (V i)) atTop (𝓝 0))
    (m : Measure Y) [IsFiniteMeasure m]
    (d : ℕ → (∀ i, X i) × Y → ℂ) (e : (∀ i, X i) × Y → ℂ)
    (hd : ∀ N, Measurable (d N)) (B : ℝ)
    (hB : ∀ᶠ N in atTop, ∀ p, ‖d N p‖ ≤ B)
    (he : ∀ p, Tendsto (fun N => d N p) atTop (𝓝 (e p)))
    (keep : (∀ i, X i) × Y → Z) (hk : Measurable keep) :
    Tendsto (fun N => VectorMeasure.etvDist
      (pinnedHistoryPushforward (referenceUV_coefficientProduct (U N)) m (d N) keep)
      (pinnedHistoryPushforward (referenceUV_coefficientProduct V) m e keep)) atTop (𝓝 0) := by
  let μ (L : ℝ) := referenceUV_coefficientProduct (U ⌊L⌋₊)
  let ν := referenceUV_coefficientProduct V
  let hFin (L : ℝ) : IsFiniteMeasure (μ L).variation :=
    referenceUV_coefficientProduct_finite (U ⌊L⌋₊)
  let hV : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite V
  have hFloor : Tendsto (fun L : ℝ => ⌊L⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hco : Tendsto (fun N => VectorMeasure.etvDist
      (referenceUV_coefficientProduct (U N)) ν) atTop (𝓝 0) :=
    referencePlanar_coefficientProduct_variation_tendsto U V hUV
  have hμ : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0) := hco.comp hFloor
  have hInt : Integrable (fun _ : Y => B) m := integrable_const B
  have hLim (p : (∀ i, X i) × Y) :
      Tendsto (fun L : ℝ => d ⌊L⌋₊ p) atTop (𝓝 (e p)) := (he p).comp hFloor
  have hBound : ∀ᶠ L : ℝ in atTop, ∀ p, ‖d ⌊L⌋₊ p‖ ≤ B := hFloor.eventually hB
  let F (L : ℝ) := VectorMeasure.etvDist
      (pinnedHistoryPushforward (μ L) m (d ⌊L⌋₊) keep) (pinnedHistoryPushforward ν m e keep)
  have h : Tendsto F atTop (𝓝 0) :=
    @pinnedHistoryPushforward_etvDist_tendsto _ _ _ _ _ _ _
      μ ν hFin hV hμ m _ (fun L => d ⌊L⌋₊) e (fun L => hd ⌊L⌋₊)
      (fun _ => B) hInt hBound hLim (fun _ => keep) keep (fun _ => hk) hk
      (fun _ => Eventually.of_forall fun _ => rfl)
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr (fun N => ?_)
  simp only [Function.comp_apply, F, μ, ν, Nat.floor_natCast]

/-- At a fixed finite placement measure, the pinned signed density
has a cutoff variation limit when its incoming measure factors converge
and its covariance lies in a common compact range on closed ratio
subdiscs. The retaining map and wrap sign are fixed during UV removal. -/
theorem routeB_pinnedHistoryPushforward_etvDist_tendsto_of_cutoff_and_ratio
    {n : ℕ} {X : Fin n → Type*} [∀ k, MeasurableSpace (X k)]
    {Y Z M : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (U : ℕ → ∀ k, VectorMeasure (X k) ℂ) [∀ N k, IsFiniteMeasure (U N k).variation]
    (V : ∀ k, VectorMeasure (X k) ℂ) [∀ k, IsFiniteMeasure (V k).variation]
    (hUV : ∀ k, Tendsto (fun N => VectorMeasure.etvDist (U N k) (V k)) atTop (𝓝 0))
    (m : Measure Y) [IsFiniteMeasure m]
    (z : ℕ → ℂ) (z₀ : ℂ) (hz : ‖z₀‖ < 1 / 2)
    (hratio : Tendsto z atTop (𝓝 z₀))
    (C : ℂ → (∀ k, X k) × Y → M) (hC : ∀ u, Measurable (C u))
    (hCont : ∀ p, ContinuousOn (fun u => C u p) (ball (0 : ℂ) (1 / 2)))
    (hCompact : ∀ ρ < 1 / 2, ∃ K : Set M, IsCompact K ∧
      ∀ u ∈ closedBall (0 : ℂ) ρ, ∀ p, C u p ∈ K)
    (f : M → ℂ) (hf : Continuous f)
    (sign : (∀ k, X k) × Y → ℂ) (hsign : Measurable sign)
    (hUnit : ∀ p, ‖sign p‖ = 1)
    (pin : (∀ k, X k) × Y → Z) (hpin : Measurable pin) :
    let density (u : ℂ) (p : (∀ k, X k) × Y) := sign p * f (C u p)
    Tendsto (fun N => VectorMeasure.etvDist
      (pinnedHistoryPushforward (referenceUV_coefficientProduct (U N)) m (density (z N)) pin)
      (pinnedHistoryPushforward (referenceUV_coefficientProduct V) m (density z₀) pin)) atTop (𝓝 0) := by
  intro density
  have hd (u : ℂ) : Measurable (density u) := hsign.mul (hf.measurable.comp (hC u))
  let ρ := (‖z₀‖ + 1 / 2) / 2
  have hzρ : ‖z₀‖ < ρ := by dsimp [ρ]; linarith
  have hρ : ρ < 1 / 2 := by dsimp [ρ]; linarith
  obtain ⟨K,hK,hRange⟩ := hCompact ρ hρ
  obtain ⟨B,hB⟩ := hK.bddAbove_image hf.norm.continuousOn
  have hBound : ∀ᶠ N in atTop, ∀ p, ‖density (z N) p‖ ≤ B := by
    filter_upwards [hratio.norm.eventually_lt_const hzρ] with N hN p
    change ‖sign p * f (C (z N) p)‖ ≤ B
    rw [norm_mul, hUnit p, one_mul]
    exact hB ⟨_, hRange (z N) (mem_closedBall_zero_iff.mpr hN.le) p, rfl⟩
  have hlim (p : (∀ k, X k) × Y) : Tendsto (fun N => density (z N) p) atTop (𝓝 (density z₀ p)) := by
    have hs : z₀ ∈ ball (0 : ℂ) (1/2) := mem_ball_zero_iff.mpr hz
    have hc := (hCont p z₀ hs).continuousAt (isOpen_ball.mem_nhds hs)
    have hCov : Tendsto (fun N => C (z N) p) atTop (𝓝 (C z₀ p)) := hc.tendsto.comp hratio
    exact ((hf.tendsto (C z₀ p)).comp hCov).const_mul (sign p)
  exact pinnedHistoryPushforward_etvDist_tendsto_of_cutoff U V hUV m
    (fun N => density (z N)) (density z₀) (fun N => hd (z N)) B hBound hlim pin hpin

end TiltedIsing.Impl.Reference.Packet7R1
