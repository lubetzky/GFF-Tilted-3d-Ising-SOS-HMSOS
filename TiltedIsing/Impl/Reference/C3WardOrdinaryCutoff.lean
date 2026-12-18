-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOrdinaryVacuumOrder
public import TiltedIsing.Impl.Reference.C3WardPositiveCutoff
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import TiltedIsing.Impl.Reference.NativeUVInputC3RestartVacuumSum
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import Mathlib.Tactic

/-! # Removing the upper cutoff in the unmarked selected C.3 restart -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def wardOrdinaryOrder (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (r : ℕ) : ℂ :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let X := substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
  (basis _).coord u (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L (stepLogCoefficient C X r))

private theorem wardOrdinaryOrder_zero (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) :
    wardOrdinaryOrder G g L N u 0 = 0 := by
  simp [wardOrdinaryOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]

private theorem wardOrdinaryOrder_eq_emptyWord (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (r : ℕ) :
    wardOrdinaryOrder G g L N u r =
      packet7C3WardUVOrder (q := 0) G g L N r Fin.elim0 Fin.elim0 u := by
  let V := gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
  have hV (i : Fin (r+0)) :
      Fin.addCases (fun _ : Fin r => V)
        (fun i : Fin 0 => packet7C3WardTestedDensity G g L N (Fin.elim0 i) (Fin.elim0 i)) i = V := by
    refine Fin.addCases ?_ (fun j => Fin.elim0 j) i
    intro j
    rw [Fin.addCases_left]
  unfold wardOrdinaryOrder packet7C3WardUVOrder
  dsimp only
  rw [gmt20NativeUV_stepLogCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  simp only [V] at hV
  simp only [hV, AlgHom.comp_apply]
  rfl

private theorem wardOrdinaryOrder_eventually_zero_of_odd (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (hL : 0 < L) (hside : 1 ≤ (packet7InitialRadius G / 2)*L)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (hu : Odd u.card) :
    ∀ᶠ N : ℤ in atTop, ∀ r, wardOrdinaryOrder G g L N u r = 0 := by
  let s := packet7InitialRadius G / 2
  let T := s*L
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  let hT : 0 < T := mul_pos hs hL
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  let j : Fin u.card ⊕ Fin 0 := .inl ⟨0, hu.pos⟩
  obtain ⟨_, _, _, _, _, _, hp⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := hp T hT hside
  filter_upwards [eventually_ge_atTop (k+2)] with N hN r
  cases r with
  | zero => exact wardOrdinaryOrder_zero G g L N u
  | succ r =>
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hindex : (M : ℤ)+k+1 = N := by dsimp [M]; omega
    letI positiveOrder : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    rw [← hindex, wardOrdinaryOrder_eq_emptyWord]
    have hPair := packet7C3WardUVOrder_eq_restoredPairings (r := r+1) (q := 0)
      G g L hL k hs hk top M hM (htop L hL M) Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) u j hv.continuous hv.even
    rw [hPair]
    have hz (β : Fin u.card → Bool × Bool) :
        nativeUVC3TopFullCoefficient (r := r+1) T hT (nativeUVTorusPotential T s hT hs)
          top 0 M (fun i : Fin 0 => decide (Fin.elim0 i = (1 : ℤˣ))) β j = 0 := by
      have he := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r+1)
        T hT s hs hv.continuous top 0 M (fun i : Fin 0 => decide (Fin.elim0 i = (1 : ℤˣ))) β j
      simp only [Nat.cast_zero] at he
      rw [he, nativeUVC3TopCoefficient_eq_zero_of_odd hu]
      simpa only [Finset.sum_empty] using
        (referenceUV_restoreCoefficient_finsetSum T (∅ : Finset Unit)
          (fun _ => (0 : VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ)) (by simp))
    dsimp only [T, s] at hz
    simp only [hz, VectorMeasure.integral_zero_vectorMeasure, Finset.sum_const_zero, mul_zero]

/-- The actual ordinary UV logarithm converges on the retained exterior
carrier at fixed period. The limit is the ordinary input of the selected
absorbed history. The disc precedes the period and the retained word. -/
theorem packet7C3WardUVWeight_ordinary_coord_tendsto (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L →
      ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ u : Finset (Fin (4*irDim c L)),
        Tendsto (fun N : ℤ => (basis _).coord u
          (logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N))) atTop
          (𝓝 ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))) := by
  intro P c
  let s := c/2
  let K : Set ℝ := {s}
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  have hK : IsCompact K := isCompact_singleton
  have hpos : K ⊆ Ioi 0 := by
    intro w hw
    have hw' : w = s := hw
    rwa [hw']
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ₀, hγ₀, H₀⟩ := nativeUVC3TopVacuumCoefficient_summable_on_compact K hK hpos ε hε hsmall
  obtain ⟨γ₁, hγ₁, H₁⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff G
  refine ⟨min γ₀ γ₁, lt_min hγ₀ hγ₁, ?_⟩
  intro L hL hside g hg u
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  let A N v r := wardOrdinaryOrder G g L N v r
  have hVac : ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N ∅ r‖ := by
    filter_upwards [eventually_ge_atTop (k+2)] with N hN
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hindex : (M : ℤ)+k+1 = N := by dsimp [M]; omega
    have hSum := H₀ ⟨s, rfl⟩ T hT hside top M (g / (P.discriminant : ℂ))
      ((hg.trans_le (min_le_left _ _)).le)
    rw [← hindex]
    refine (hSum.mul_left ‖(T : ℂ)^2‖).congr fun r => ?_
    change _ = ‖scalarPart _‖
    rw [packet7C3WardUVVacuumOrder_eq_topVacuum G g L hL k hs hk top M hM (htop L hL M) r]
    simp only [norm_mul]
    rfl
  have hPositive (v : Finset (Fin (4*irDim c L))) (hv : 2 ≤ v.card) :
      ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ r, ‖A N v (r+1)‖ ≤ B r) ∧
        ∃ b : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => A N v (r+1)) atTop (𝓝 (b r)) := by
    obtain ⟨B, hB, hdom, b, hb⟩ := H₁ (q := 0) L hL hside 1 (by omega)
      Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) v hv g (hg.trans_le (min_le_right _ _))
    let a (i : Fin 0) := packet7C3WardPeriodizedFourier G L (Fin.elim0 i)
    have ha : a = Fin.elim0 := Subsingleton.elim _ _
    have he (N : ℤ) (r : ℕ) : A N v (r+1) =
        packet7C3WardUVOrder (q := 0) G g L N (r+1) Fin.elim0 a v := by
      rw [ha]
      exact wardOrdinaryOrder_eq_emptyWord G g L N v (r+1)
    refine ⟨B, hB, hdom.mono fun N hN r => ?_, b, fun r => ?_⟩
    · rw [he]
      exact hN r
    · refine (hb r).congr (fun N => (he N r).symm)
  have hPos (v : Finset (Fin (4*irDim c L))) (hv : v.Nonempty) :
      (∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N v r‖) ∧
        ∃ d : ℂ, Tendsto (fun N : ℤ => ∑' r, A N v r) atTop (𝓝 d) := by
    by_cases h : 2 ≤ v.card
    · obtain ⟨B, hB, hdom, b, hb⟩ := hPositive v h
      have hs := hdom.mono fun N hN => hB.of_nonneg_of_le (fun r => norm_nonneg _) hN
      refine ⟨hs.mono fun N hN => (summable_nat_add_iff 1).mp hN, ∑' r, b r, ?_⟩
      refine (tendsto_tsum_of_dominated_convergence hB hb hdom).congr' ?_
      filter_upwards [hs] with N hN
      have hzero : A N v 0 = 0 := wardOrdinaryOrder_zero G g L N v
      rw [tsum_eq_zero_add' hN.of_norm, hzero, zero_add]
    · have hcard : v.card = 1 := by have := Finset.card_pos.mpr hv; omega
      have ho : Odd v.card := ⟨0, hcard⟩
      have hz := wardOrdinaryOrder_eventually_zero_of_odd G g L hL hside v ho
      refine ⟨hz.mono fun N hN => by simp only [A, hN, norm_zero, summable_zero], 0,
        tendsto_const_nhds.congr' (hz.mono fun N hN => ?_)⟩
      simp only [A, hN, tsum_zero]
  let W (N : ℤ) := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N
  have hSum (v : Finset (Fin (4*irDim c L))) : ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N v r‖ := by
    by_cases hv : v.Nonempty
    · exact (hPos v hv).1
    · rwa [Finset.not_nonempty_iff_eq_empty.mp hv]
  have hlog : ∀ᶠ N : ℤ in atTop, scalarPart (W N) ≠ 0 ∧
      ∀ v : Finset (Fin (4*irDim c L)), v.Nonempty →
        (basis _).coord v (logNormalized (W N)) = ∑' r, A N v r := by
    filter_upwards [Filter.eventually_all.mpr hSum] with N hN
    exact gmt20NativeUVLog_eq_projectedSeries_of_summable P packet7C3UVProfile c packet7Gaussian g L N hN
  have hLimit : ∃ d : ℂ, Tendsto (fun N => (basis _).coord u (logNormalized (W N))) atTop (𝓝 d) := by
    by_cases hu : u.Nonempty
    · obtain ⟨d, hd⟩ := (hPos u hu).2
      exact ⟨d, hd.congr' (hlog.mono fun N hN => (hN.2 u hu).symm)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
      exact ⟨0, tendsto_const_nhds.congr' (hlog.mono fun N hN => (scalarPart_logNormalized hN.1).symm)⟩
  obtain ⟨d, hd⟩ := hLimit
  let read (v : Finset (Fin (4*irDim c L))) : ℂ :=
    limUnder atTop fun N : ℤ => (basis _).repr (logNormalized (W N)) v
  have hcoord : (basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
      read u := coord_sum_scaled_basis read u
  have hlim : read u = d := hd.limUnder_eq
  have he := hcoord.trans hlim
  exact he ▸ hd

end TiltedIsing.Impl.Reference
