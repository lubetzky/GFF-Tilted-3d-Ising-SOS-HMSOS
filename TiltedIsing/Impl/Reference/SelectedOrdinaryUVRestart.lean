-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import all TiltedIsing.Impl.Reference.GMT20UVFixedPeriod
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The signed ordinary restart on a compact family of C.3 widths -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem ordinaryUVOrder_eq_restored
    {r : ℕ} (hr : 0 < r)
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (j : Fin u.card ⊕ Fin 0) :
    let c := packet7InitialRadius G
    let s := c/2
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    Continuous v → (∀ z, v (-z) = v z) →
      packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0 u =
        (g / (P.discriminant : ℂ))^r *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β
            (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β j] := by
  intro c s P T hT v d hv hev
  let vertices : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
  have hh := packet7C3WardUVOrder_eq_restoredPairings (r := r) (q := 0)
    G g L hL k hs hk top M hM htop Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) u j hv hev
  let J : Fin 0 → ReferenceUVSquareTorus T → ℂ := fun i =>
    packet7C3WardSpatialProfile T (Fin.elim0 i) (Fin.elim0 i)
  have hJ : J = Fin.elim0 := funext fun i => i.elim0
  have hχ : (fun i : Fin 0 => decide (Fin.elim0 i = (1 : ℤˣ))) = Fin.elim0 :=
    funext fun i => i.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
    mul_one, hχ] at hh
  change _ = (g / (P.discriminant : ℂ))^r *
    ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β j] at hh
  rwa [hJ] at hh

private theorem ordinaryOrder_positive_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData),
      (packet7InitialRadius G / 2) ∈ K →
      ∀ (L : ℝ), 0 < L → 1 ≤ (packet7InitialRadius G / 2)*L →
      ∀ (g : ℂ), ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ < γ →
      ∀ (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))), 2 ≤ u.card →
        ∃ (B : ℕ → ℝ) (b : ℕ → ℂ), Summable B ∧
          (∀ᶠ N : ℤ in atTop, ∀ r, ‖wardOrdinaryOrder G g L N u (r+1)‖ ≤ B r) ∧
          ∀ r, Tendsto (fun N : ℤ => wardOrdinaryOrder G g L N u (r+1)) atTop (𝓝 (b r)) := by
  obtain ⟨γ, hγ, H⟩ :=
    nativeUVC3TopFullPairing_geometric_of_positive_vertices_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro G hG L hL hside g hg u hu
  let s := packet7InitialRadius G / 2
  let T := s*L
  let P := packet7C3Parameters G
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  let hT : 0 < T := mul_pos hs hL
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  let w : K := ⟨s, hG⟩
  let v := nativeUVTorusPotential T s hT hs
  obtain ⟨_, _, _, _, _, _, hv⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv' := hv T hT hside
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let z := g / (P.discriminant : ℂ)
  let j : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
  let F β := packet7C3WardRetainedTest (packet7InitialRadius G) L T d u β
    (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ)
  let X (M r : ℕ) (β : Fin u.card → Bool × Bool) :=
    ∫ᵛ y, F β y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β j]
  have hX (β : Fin u.card → Bool × Bool) :
      ∃ D ≥ 0, ∃ b : ℕ → ℂ, ∀ M r,
        ‖X M (r+1) β‖ * γ^(r+1) ≤ D ∧
          ‖X M (r+1) β - b (r+1)‖ * γ^(r+1) ≤ D * (3/4 : ℝ)^M := by
    obtain ⟨hm, D, hD⟩ := packet7C3WardRetainedTest_measurable_bounded
      (packet7InitialRadius G) L T d u β Fin.elim0 (fun i => i.elim0)
    obtain ⟨E, hE, b, hb⟩ := H w T hT hside hu Fin.elim0 β j _ hm D hD
    exact ⟨E, hE, b, fun M r => hb top M (r+1) (by omega)⟩
  choose D hD b hb using hX
  let B r := (∑ β, D β) * (‖z‖ / γ)^(r+1)
  have hB : Summable B := by
    have hGeom := summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg _) hγ.le) ((div_lt_one hγ).mpr hg)
    exact ((summable_nat_add_iff 1).mpr hGeom).mul_left _
  have hread (M r : ℕ) (hM : 1 ≤ M) :
      wardOrdinaryOrder G g L ((M : ℤ)+k+1) u (r+1) = z^(r+1) * ∑ β, X M (r+1) β := by
    rw [wardOrdinaryOrder_eq_emptyWord]
    exact ordinaryUVOrder_eq_restored (Nat.succ_pos r) G g L hL k hs hk top M hM
      (htop L hL M) u j hv'.continuous hv'.even
  have hsum (Y : (Fin u.card → Bool × Bool) → ℂ) (V : ℝ) (r : ℕ)
      (hY : ∀ β, ‖Y β‖ * γ^(r+1) ≤ D β * V) :
      ‖z^(r+1) * ∑ β, Y β‖ ≤ B r * V := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖z‖^(r+1) * ∑ β, ‖Y β‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (‖z‖ / γ)^(r+1) * ∑ β, ‖Y β‖ * γ^(r+1) := by
        rw [← Finset.sum_mul, div_pow]
        field_simp [hγ.ne']
      _ ≤ (‖z‖ / γ)^(r+1) * ∑ β, D β * V :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hY β) (by positivity)
      _ = B r * V := by rw [← Finset.sum_mul]; simp only [B]; ring
  let limit r := z^(r+1) * ∑ β, b β (r+1)
  have hweighted (N : ℤ) (hN : k+2 ≤ N) (r : ℕ) :
      ‖wardOrdinaryOrder G g L N u (r+1)‖ ≤ B r ∧
        ‖wardOrdinaryOrder G g L N u (r+1) - limit r‖ ≤ B r * (3/4 : ℝ)^(N-k-1).toNat := by
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hindex : (M : ℤ)+k+1 = N := by dsimp [M]; omega
    have hread' := hread M r hM
    rw [hindex] at hread'
    rw [hread']
    refine ⟨?_, ?_⟩
    · simpa only [mul_one] using hsum _ 1 r (fun β => by simpa only [mul_one] using (hb β M r).1)
    · dsimp only [limit]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact hsum _ ((3/4 : ℝ)^M) r (fun β => (hb β M r).2)
  refine ⟨B, limit, hB, (eventually_ge_atTop (k+2)).mono fun N hN r => (hweighted N hN r).1, ?_⟩
  intro r
  have hM : Tendsto (fun N : ℤ => (N-k-1).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop ((m : ℤ)+k+1)] with N hN
    omega
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hG := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ))
    (by norm_num)).comp hM).const_mul (B r)
  simp only [mul_zero] at hG
  exact squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
    ((eventually_ge_atTop (k+2)).mono fun N hN => (hweighted N hN r).2) hG

private theorem nativeUVRestart_coord_eq_of_tendsto
    (P : GMT20Parameters) (c L : ℝ) (g z : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hz : Tendsto (fun N : ℤ => (basis _).coord u (logNormalized
      (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N))) atTop (𝓝 z)) :
    (basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) = z := by
  let read (v : Finset (Fin (4*irDim c L))) : ℂ :=
    limUnder atTop fun N : ℤ => (basis _).repr (logNormalized
      (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N)) v
  have hRead : (basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
      read u := coord_sum_scaled_basis read u
  exact hRead.trans hz.limUnder_eq

/-- The ordinary normalized UV logarithm converges coordinatewise on the
retained carrier. On each positive-field coordinate the limit is the sum
of the signed coupling orders, on a common disc for the compact widths. -/
theorem nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData),
      (packet7InitialRadius G / 2) ∈ K →
      let s := packet7InitialRadius G / 2
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      ∀ (L : ℝ), 0 < L → 1 ≤ s*L →
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ u : Finset (Fin (4*irDim c L)),
        Tendsto (fun N : ℤ => (basis _).coord u
          (logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N))) atTop
          (𝓝 ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))) ∧
        (2 ≤ u.card →
        ∃ b : ℕ → ℂ,
          (∀ r, Tendsto (fun N : ℤ => packet7C3WardUVOrder G g L N (r+1)
            Fin.elim0 Fin.elim0 u) atTop (𝓝 (b r))) ∧
          HasSum b ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ₀, hγ₀, H₀⟩ := nativeUVC3TopVacuumCoefficient_summable_on_compact
    K hK hpos ε hε hsmall
  obtain ⟨γ₁, hγ₁, H₁⟩ := ordinaryOrder_positive_on_compact K hK hpos ε hε hsmall
  refine ⟨min γ₀ γ₁, lt_min hγ₀ hγ₁, ?_⟩
  intro G hG s P c L hL hside g hg u
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let periodPositive : Fact (0 < T) := ⟨hT⟩
  let A (N : ℤ) v r := wardOrdinaryOrder G g L N v r
  have hVac : ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N ∅ r‖ := by
    filter_upwards [eventually_ge_atTop (k+2)] with N hN
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hIndex : (M : ℤ)+k+1 = N := by dsimp [M]; omega
    have hSum := H₀ ⟨s, hG⟩ T hT hside top M (g / (P.discriminant : ℂ))
      ((hg.trans_le (min_le_left _ _)).le)
    rw [← hIndex]
    refine (hSum.mul_left ‖(T : ℂ)^2‖).congr fun r => ?_
    change _ = ‖scalarPart _‖
    rw [packet7C3WardUVVacuumOrder_eq_topVacuum G g L hL k hs hk top M hM (htop L hL M) r]
    simp only [norm_mul]
    rfl
  have hPositive (v : Finset (Fin (4*irDim c L))) (hv : 2 ≤ v.card) :
      ∃ (B : ℕ → ℝ) (b : ℕ → ℂ), Summable B ∧
        (∀ᶠ N : ℤ in atTop, ∀ r, ‖A N v (r+1)‖ ≤ B r) ∧
        (∀ r, Tendsto (fun N : ℤ => A N v (r+1)) atTop (𝓝 (b r))) := H₁ G hG L hL hside g (hg.trans_le (min_le_right _ _)) v hv
  have hSum (v : Finset (Fin (4*irDim c L))) : ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N v r‖ := by
    by_cases h : 2 ≤ v.card
    · obtain ⟨B, _, hB, hdom, _⟩ := hPositive v h
      exact hdom.mono fun N hN => (summable_nat_add_iff 1).mp
        (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hN)
    by_cases hv : v.Nonempty
    · have hcard : v.card = 1 := by have := Finset.card_pos.mpr hv; omega
      have hz := wardOrdinaryOrder_eventually_zero_of_odd G g L hL hside v ⟨0, hcard⟩
      exact hz.mono fun N hN => by simp only [A, hN, norm_zero, summable_zero]
    · rwa [Finset.not_nonempty_iff_eq_empty.mp hv]
  let W (N : ℤ) := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N
  have hlog : ∀ᶠ N : ℤ in atTop, scalarPart (W N) ≠ 0 ∧
      ∀ v : Finset (Fin (4*irDim c L)), v.Nonempty →
        (basis _).coord v (logNormalized (W N)) = ∑' r, A N v r := by
    filter_upwards [Filter.eventually_all.mpr hSum] with N hN
    exact gmt20NativeUVLog_eq_projectedSeries_of_summable P packet7C3UVProfile c packet7Gaussian g L N hN
  by_cases hu : 2 ≤ u.card
  · obtain ⟨B, b, hB, hdom, hb⟩ := hPositive u hu
    have hbBound (r : ℕ) : ‖b r‖ ≤ B r :=
      le_of_tendsto (hb r).norm (hdom.mono fun _ h => h r)
    have hbSum := (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hbBound).of_norm
    have hlim := tendsto_tsum_of_dominated_convergence hB hb hdom
    have hUV : Tendsto (fun N : ℤ => (basis _).coord u (logNormalized (W N)))
        atTop (𝓝 (∑' r, b r)) := by
      refine hlim.congr' ?_
      filter_upwards [hlog, hSum u] with N hN hNu
      have hRead := hN.2 u (Finset.card_pos.mp (by omega))
      have hsum := (summable_nat_add_iff 1).mpr hNu.of_norm
      have hz : A N u 0 = 0 := wardOrdinaryOrder_zero G g L N u
      rw [hRead, tsum_eq_zero_add' hsum, hz, zero_add]
    have he := nativeUVRestart_coord_eq_of_tendsto P c L g _ u hUV
    rw [he]
    exact ⟨hUV, fun _ => ⟨b,
      fun r => (hb r).congr (fun N => wardOrdinaryOrder_eq_emptyWord G g L N u (r+1)),
      hbSum.hasSum⟩⟩
  · refine ⟨?_, fun h => (hu h).elim⟩
    have hzero : ∀ᶠ N : ℤ in atTop, (basis _).coord u (logNormalized (W N)) = 0 := by
      by_cases hne : u.Nonempty
      · have hcard : u.card = 1 :=
          le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hu)) (Finset.card_pos.mpr hne)
        have hOdd : Odd u.card := ⟨0, hcard⟩
        filter_upwards [hlog, wardOrdinaryOrder_eventually_zero_of_odd G g L hL hside u hOdd]
          with N hN hNU
        rw [hN.2 u hne]
        simp only [A, hNU, tsum_zero]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact hlog.mono fun N hN => scalarPart_logNormalized hN.1
    have hUV := tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
    have he := nativeUVRestart_coord_eq_of_tendsto P c L g 0 u hUV
    rw [he]
    exact hUV

/-- Every positive-field coordinate of the actual UV restart is an absolutely
convergent sum of signed coupling orders. The coupling disc is chosen
using the compact width set, before the chart, period and degree. -/
theorem nativeOrdinaryUVRestart_coord_hasSum_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData),
      (packet7InitialRadius G / 2) ∈ K →
      let s := packet7InitialRadius G / 2
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      ∀ (L : ℝ), 0 < L → 1 ≤ s*L →
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (u : Finset (Fin (4*irDim c L))), 2 ≤ u.card →
        ∃ b : ℕ → ℂ,
          (∀ r, Tendsto (fun N : ℤ => packet7C3WardUVOrder G g L N (r+1)
            Fin.elim0 Fin.elim0 u) atTop (𝓝 (b r))) ∧
          HasSum b ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  obtain ⟨γ, hγ, H⟩ := nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact K hK hpos
  exact ⟨γ, hγ, fun G hG L hL hside g hg u hu => (H G hG L hL hside g hg u).2 hu⟩

/-- Identify the signed orders of the actual ordinary restart with
the paired limits of the pinned C.3 measures. The Haar restoration is
applied to the same measure before each retained-word test. -/
theorem nativeOrdinaryUVRestart_coord_hasSum_of_pinnedLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let s := c / 2
      ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n =
        nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
      let j : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
      let X := (Fin u.card ⊕ Fin 0) → ℝ × ℝ
      let T := s*L
      let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ → VectorMeasure X ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M (r+1)
            Fin.elim0 β j)) atTop (𝓝 0)) →
        ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
          HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) *
            ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β
              (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
              ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)])
            ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  obtain ⟨γ, hγ, H⟩ := nativeOrdinaryUVRestart_coord_hasSum_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hG P c s L hL hs _ hSide k hk top hTop u hu j X T d U hU hLim g hg
  let hT : 0 < T := mul_pos hs hL
  obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := Hpot T hT hSide
  obtain ⟨b, hb, hbSum⟩ := H G hG L hL hSide g hg u hu
  let F β := packet7C3WardRetainedTest c L T d u β
    (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ)
  let W (β : Fin u.card → Bool × Bool) (M r : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β j
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hAll (β : Fin u.card → Bool × Bool) (r : ℕ) :
      Tendsto (fun M : ℕ => ∫ᵛ y, F β y ∂[B;
        nativeUVC3TopFullCoefficient (r := r+1) T hT
          (nativeUVTorusPotential T s hT hs) top 0 M Fin.elim0 β j])
        atTop (𝓝 (∫ᵛ y, F β y ∂[B; referenceUV_restoreCoefficient T (U β r)])) := by
    have := hU β r
    let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    have hfin (M : ℕ) : IsFiniteMeasure (W β M r).variation :=
      topCoefficient_finiteVariation (r := r+1) T hT s hs hv.continuous top 0 M Fin.elim0 β j
    obtain ⟨hm, A, hA⟩ := packet7C3WardRetainedTest_measurable_bounded
      c L T d u β Fin.elim0 (fun i => i.elim0)
    let test (y : X) := ∫ a : ReferenceUVSquareTorus T,
      F β (referenceUV_restoreLift T (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (a,y))
    obtain ⟨hTm,hTb⟩ := c3RestoredTest_measurable_bounded T (F β) hm A hA
    have hPair := pair_tendsto_of_variation (U β r) (fun M => W β M r) hfin
      (hLim β r) test hTm _ hTb
    rw [referenceUV_restoreCoefficient_complexPair T _ (F β) hm A hA]
    refine hPair.congr fun M => ?_
    have := hfin M
    have h := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r+1)
      T hT s hs hv.continuous top 0 M Fin.elim0 β j
    simp only [Nat.cast_zero] at h
    rw [h, referenceUV_restoreCoefficient_complexPair T _ (F β) hm A hA]
  have hcofinal : Tendsto (fun M : ℕ => (M : ℤ)+k+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop ((N-k-1).toNat)] with M hM
    omega
  have hEq (r : ℕ) : b r = (g / (P.discriminant : ℂ))^(r+1) *
       ∑ β, ∫ᵛ y, F β y ∂[B; referenceUV_restoreCoefficient T (U β r)] := by
    have hlim := (tendsto_finsetSum Finset.univ fun β _ => hAll β r).const_mul
      ((g / (P.discriminant : ℂ))^(r+1))
    apply tendsto_nhds_unique ((hb r).comp hcofinal)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (ordinaryUVOrder_eq_restored (Nat.succ_pos r) G g L hL k hs hk top M hM
      (hTop M) u j hv.continuous hv.even).symm
  simpa only [funext hEq, F, B] using hbSum

end TiltedIsing.Impl.Reference.Packet7R1
