-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import TiltedIsing.Impl.Reference.C3WardPositiveCutoff
import TiltedIsing.Impl.Reference.C3WardOrdinaryVacuumOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Signed order series of the actual ordinary UV restart -/

public section

open Filter Set Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Each positive-field coordinate of the actual scale-zero ordinary
action sums the fixed-period limits of the signed, zero-source coupling
orders. The disc is common to a compact set of transported widths. -/
theorem packet7C3WardUVRestart_coord_hasSum_orders_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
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
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ₀, hγ₀, H₀⟩ := nativeUVC3TopVacuumCoefficient_summable_on_compact
    K hK hpos ε hε hsmall
  obtain ⟨γ₁, hγ₁, H₁⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  refine ⟨min γ₀ γ₁, lt_min hγ₀ hγ₁, ?_⟩
  intro G hWidth s P c L hL hside g hg u hu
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
    have hSum := H₀ ⟨s, hWidth⟩ T hT hside top M (g / (P.discriminant : ℂ))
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
        (∀ r, Tendsto (fun N : ℤ => A N v (r+1)) atTop (𝓝 (b r))) := by
    obtain ⟨B, hB, hdom, b, hb⟩ := H₁ G hWidth (q := 0) L hL hside 1 (by omega)
      Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) v hv g (hg.trans_le (min_le_right _ _))
    let a (i : Fin 0) := packet7C3WardPeriodizedFourier G L (Fin.elim0 i)
    have ha : a = Fin.elim0 := Subsingleton.elim _ _
    have he (N : ℤ) (r : ℕ) : A N v (r+1) =
        packet7C3WardUVOrder (q := 0) G g L N (r+1) Fin.elim0 a v := by
      rw [ha]
      exact wardOrdinaryOrder_eq_emptyWord G g L N v (r+1)
    exact ⟨B, b, hB, hdom.mono (fun N hN r => (he N r).symm ▸ hN r),
      fun r => (hb r).congr (fun N => (he N r).symm)⟩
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
  obtain ⟨B, b, hB, hdom, hb⟩ := hPositive u hu
  have hbBound (r : ℕ) : ‖b r‖ ≤ B r := le_of_tendsto (hb r).norm (hdom.mono fun _ h => h r)
  have hbSum := (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hbBound).of_norm
  refine ⟨b, fun r => (hb r).congr (fun N => wardOrdinaryOrder_eq_emptyWord G g L N u (r+1)), ?_⟩
  have hlim := tendsto_tsum_of_dominated_convergence hB hb hdom
  let W (N : ℤ) := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N
  have hcoord : Tendsto (fun N : ℤ => (basis _).coord u (logNormalized (W N)))
      atTop (𝓝 (∑' r, b r)) := by
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_all.mpr hSum] with N hN
    have h := gmt20NativeUVLog_eq_projectedSeries_of_summable P packet7C3UVProfile c packet7Gaussian g L N hN
    have hne : u.Nonempty := Finset.card_pos.mp (by omega)
    have hlog : (basis _).coord u (logNormalized (W N)) = ∑' r, A N u r := h.2 u hne
    have ha : Summable (A N u) := (hN u).of_norm
    have htotal : (∑' r, A N u r) = A N u 0 + ∑' r, A N u (r+1) :=
      tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr ha)
    have hz : A N u 0 = 0 := wardOrdinaryOrder_zero G g L N u
    exact (hlog.trans (by simpa only [hz, zero_add] using htotal)).symm
  let read (v : Finset (Fin (4*irDim c L))) : ℂ :=
    limUnder atTop fun N : ℤ => (basis _).repr (logNormalized (W N)) v
  have hread : (basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
      read u := coord_sum_scaled_basis read u
  have hlimEq : read u = ∑' r, b r := hcoord.limUnder_eq
  rw [hread, hlimEq]
  exact hbSum.hasSum

/-- Each positive-field coordinate of the actual scale-zero ordinary
action sums the fixed-period limits of the signed, zero-source coupling
orders. The disc is chosen before the period or retained word. -/
theorem packet7C3WardUVRestart_coord_hasSum_orders (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (L : ℝ), 0 < L → 1 ≤ s*L →
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (u : Finset (Fin (4*irDim c L))), 2 ≤ u.card →
        ∃ b : ℕ → ℂ,
          (∀ r, Tendsto (fun N : ℤ => packet7C3WardUVOrder G g L N (r+1)
            Fin.elim0 Fin.elim0 u) atTop (𝓝 (b r))) ∧
          HasSum b ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  intro s P c
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_coord_hasSum_orders_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨γ, hγ, H G rfl⟩

end TiltedIsing.Impl.Reference
