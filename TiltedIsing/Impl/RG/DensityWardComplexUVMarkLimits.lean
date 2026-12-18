-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import all TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import all TiltedIsing.Impl.Reference.C3WardEven
import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.C3WardPositiveCutoff
import TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters Packet7R1

/-- The three normalized marked coordinates have genuine UV limits on a
disc common to the compact chart family. The period threshold precedes
the coupling and the tested profiles. -/
theorem wardUVWeight_normalizedMarks_coord_tendsto_on_compact_complex
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ δ > (0 : ℝ), ∀ D : AdaptedInfraredCutoffData,
      packet7InitialRadius D / 2 ∈ K → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ᶠ L : ℝ in atTop, ∀ (ω : Fin 2 → ℤˣ) (J : Fin 2 → (ℝ × ℝ) → ℂ),
        (∀ i, HasCompactSupport (J i)) → ∀ g ∈ ball (0 : ℂ) δ,
        let a i := packet7C3WardPeriodizedFourier D L (J i)
        let UV N := (packet7C3WardUVWeight D g L N (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks
        (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (UV N).2.2) atTop (𝓝 v)) ∧
        (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (UV N).1) atTop (𝓝 v)) ∧
        (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (UV N).2.1) atTop (𝓝 v)) := by
  obtain ⟨v, hv, hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc K hK hpos d₀ hd₀
  obtain ⟨γ, hγ, hOrders⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  let δ := min (v/2) (d₀*γ)
  refine ⟨δ, lt_min (half_pos hv) (mul_pos hd₀ hγ), ?_⟩
  intro D hWidth hDisc
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := hpos hWidth
  obtain ⟨L₀, N₀, hVac⟩ := hVac D hWidth hDisc
  filter_upwards [eventually_ge_atTop (max 1 (max L₀ (1/s)))] with L hL
  intro ω J hJ g hg a UV
  let P := packet7C3Parameters D
  let W N := packet7C3WardUVWeight D g L N (ω 0) (ω 1) (a 0) (a 1)
  have hLpos := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hSide : 1 ≤ s*L := by
    have h := ((le_max_right L₀ (1/s)).trans (le_max_right (1 : ℝ) _)).trans hL
    exact ((div_le_iff₀ hs).mp h).trans_eq (mul_comm _ _)
  have hg' := mem_ball_zero_iff.mp hg
  have hActivity : ‖g / (P.discriminant : ℂ)‖ < γ := by
    rw [norm_div, Complex.norm_of_nonneg (hd₀.le.trans hDisc)]
    apply (div_lt_iff₀ (hd₀.trans_le hDisc)).mpr
    exact (hg'.trans_le (min_le_right ..)).trans_le (by
      rw [mul_comm γ]
      exact mul_le_mul_of_nonneg_right hDisc hγ.le)
  have hGuard N (hN : N₀ ≤ N) (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (3/2 : ℝ)) :
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (x*g) L N) ≠ 0 := by
    apply hVac L (((le_max_left L₀ (1/s)).trans (le_max_right (1 : ℝ) _)).trans hL) N hN
    rw [mem_ball_zero_iff, norm_mul]
    have h := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg g)
    exact (h.trans_lt (mul_lt_mul_of_pos_left (hg'.trans_le (min_le_left ..)) (by norm_num))).trans
      (by linarith)
  have hCoord (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
      (∀ i : Fin 2, ∃ z, Tendsto (fun N => (basis _).coord u
        (if i = 0 then (UV N).1 else (UV N).2.1)) atTop (𝓝 z)) ∧
      (∃ z, Tendsto (fun N => (basis _).coord u (UV N).2.2) atTop (𝓝 z)) := by
    by_cases hu : 2 ≤ u.card
    · have hu' : u.Nonempty := Finset.card_pos.mp (by omega)
      have hSum : ∀ᶠ N : ℤ in atTop,
          (∀ i : Fin 2, HasSum (fun n => packet7C3WardUVOrder D g L N n
            (fun _ : Fin 1 => ω i) (fun _ => a i) u)
            ((basis _).coord u (if i = 0 then (UV N).1 else (UV N).2.1))) ∧
          HasSum (fun n => packet7C3WardUVOrder D g L N n ω a u) ((basis _).coord u (UV N).2.2) := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hW : scalarPart (W N).ordinary ≠ 0 := by
          change scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
            packet7Gaussian g L N) ≠ 0
          simpa only [one_mul] using hGuard N hN 1 (by norm_num [mem_closedBall_zero_iff])
        obtain ⟨h₁, h₂⟩ := packet7C3WardUVPartition_summable_of_vacuum D g L N ω a (hGuard N hN)
        refine ⟨fun i => wardUVWeight_single_coord_hasSum_of_summable D g L N ω a u hu' i hW (h₁ i), ?_⟩
        have hm := packet7C3WardUVWeight_mixedLog_hasSum_of_summable D g L N ω a hW h₁ h₂ u
        have he : (basis _).coord u (UV N).2.2 = (basis _).coord u (W N).mixedLog := by
          change (basis _).coord u ((W N).mixedLog - algebraMap ℂ _ (scalarPart (W N).mixedLog)) = _
          rw [map_sub, coord_algebraMap_of_nonempty hu', sub_zero]
        rwa [he]
      constructor
      · intro i
        obtain ⟨B, hB, hDom, b, hlim⟩ := hOrders D hWidth L hLpos hSide 0 (by decide)
          (fun _ : Fin 1 => ω i) (fun _ => J i) (fun _ => hJ i) u hu g hActivity
        exact ⟨∑' n, b n, (tendsto_tsum_of_dominated_convergence hB hlim hDom).congr'
          (hSum.mono fun N hN => (hN.1 i).tsum_eq)⟩
      · obtain ⟨B, hB, hDom, b, hlim⟩ := hOrders D hWidth L hLpos hSide 0 (by decide)
          ω J hJ u hu g hActivity
        exact ⟨∑' n, b n, (tendsto_tsum_of_dominated_convergence hB hlim hDom).congr'
          (hSum.mono fun _ hN => hN.2.tsum_eq)⟩
    · have hZero N :
          ((basis _).coord u (UV N).1 = 0) ∧ ((basis _).coord u (UV N).2.1 = 0) ∧
          ((basis _).coord u (UV N).2.2 = 0) := by
        by_cases he : u = ∅
        · subst u
          change scalarPart (UV N).1 = 0 ∧ scalarPart (UV N).2.1 = 0 ∧ scalarPart (UV N).2.2 = 0
          simp only [UV, Packet7C3MarkedWeight.normalizedMarks, scalarPart_gmt20NativeLogInsertion,
            map_sub, scalarPart_algebraMap, sub_self, and_self]
        · have hCard : u.card = 1 := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
            omega
          have hOdd : ¬ Even u.card := by rw [hCard]; decide
          obtain ⟨h₀, h₁, h₂, hm⟩ := wardSign_uvWeight D g L N (ω 0) (ω 1) (a 0) (a 1)
          obtain ⟨ha, hb, hc⟩ := wardSign_marks (W N) h₀ h₁ h₂ hm
          exact ⟨wardSign_even_coord ha u hOdd, wardSign_even_coord hb u hOdd,
            wardSign_even_coord hc u hOdd⟩
      refine ⟨fun i => ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)⟩,
        ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun N => (hZero N).2.2.symm)⟩⟩
      fin_cases i
      · change 0 = (basis _).coord u (UV N).1
        exact (hZero N).1.symm
      · change 0 = (basis _).coord u (UV N).2.1
        exact (hZero N).2.1.symm
  refine ⟨fun u => (hCoord u).2, ?_, ?_⟩
  · intro u
    simpa only [eq_self, ite_true] using (hCoord u).1 0
  · intro u
    simpa only [one_ne_zero, ite_false] using (hCoord u).1 1

end TiltedIsing.Impl.Reference
