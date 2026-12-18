-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicUVRadiusFromDerivativeFirstPlaneOn
public import TiltedIsing.Impl.RG.AtomicUVScalarWardPeriod
import TiltedIsing.Impl.RG.AtomicUVWardCompactPlane
import TiltedIsing.Impl.RG.UVScalarSupportedCompact
import TiltedIsing.Impl.RG.UVPhysicalCompactBall
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Signed derivative-first UV limit on the compact charts -/

public section

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open Filter Metric Set TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

private theorem profileFourier_continuous (J : Profile) :
    Continuous (packet8ProfileFourier J) := by
  unfold packet8ProfileFourier
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 J).continuous.comp (by fun_prop)

private theorem profileFourier_compact {r : ℝ} {J : Fin 2 → Bool → Profile}
    (hJ : Packet9FourierSupportedIn r J) (i : Fin 2) (a : Bool) :
    HasCompactSupport (packet8ProfileFourier (J i a)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) r)
  intro k hk
  have h := lt_of_not_ge (fun h => hk (hJ i a k h))
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_iff.mpr ⟨by simpa [Real.norm_eq_abs] using (abs_fst_le_planeNorm k).trans h.le,
    by simpa [Real.norm_eq_abs] using (abs_snd_le_planeNorm k).trans h.le⟩

/-- On a compact chart interval the full supported profile list has a signed
derivative-first plane limit on one disc fixed before the chart. -/
theorem derivativeFirstPeriod_on_compact {lo hi d : ℝ}
    (hlo : 0 < lo) (hd : 0 < d) :
    ∃ R : ℝ≥0, 0 < R ∧
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ Icc lo hi →
        d ≤ (packet7C3Parameters D).discriminant →
        ∀ (g : ℝ), ‖(g : ℂ)‖₊ < R →
        ∀ {r : ℝ} {J : Fin 2 → Bool → Profile}, Packet9FourierSupportedIn r J →
          ∃ u : ℂ, Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 u) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 1000]
  let hPos : Icc lo hi ⊆ Ioi 0 := fun _ h => hlo.trans_le h.1
  have hSmooth := packet9UV_compactSmoothedPairBound (Icc lo hi) isCompact_Icc hPos ε hε hsmall
  obtain ⟨Rvac, hRvac, HGerm⟩ :=
    packet9UV_physicalRescaledBall_on_compact hlo hd ε hε hsmall hSmooth
  let δ := (Rvac : ℝ)
  have hδ : 0 < δ := by exact_mod_cast hRvac
  obtain ⟨Ruv, hRuv, hUV⟩ := packet9UVScalar_supported_on_compact (hi := hi) hlo hd ε hε hsmall
  obtain ⟨γ, hγ, hWard⟩ := packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum
    (hi := hi) hlo
  let Rw : ℝ≥0 := ⟨min (γ * d) (δ / 2), (lt_min (mul_pos hγ hd) (half_pos hδ)).le⟩
  refine ⟨min Ruv Rw, lt_min hRuv (lt_min (mul_pos hγ hd) (half_pos hδ)), ?_⟩
  intro D hWidth hDisc g hg r J hJ
  have hgUV := hg.trans_le (min_le_left Ruv Rw)
  have hgW : ‖(g : ℂ)‖ < min (γ * d) (δ / 2) := hg.trans_le (min_le_right Ruv Rw)
  have hgδ : ‖(g : ℂ)‖ < δ / 2 := hgW.trans_le (min_le_right _ _)
  have hNorm : ‖((packet7C3Parameters D).discriminant : ℂ)‖ =
      (packet7C3Parameters D).discriminant :=
    Complex.norm_of_nonneg (hd.trans_le hDisc).le
  have hgγ : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    rw [norm_div, hNorm, div_lt_iff₀ (hd.trans_le hDisc)]
    exact (hgW.trans_le (min_le_left _ _)).trans_le (mul_le_mul_of_nonneg_left hDisc hγ.le)
  let L₀ := max 1 lo⁻¹
  have hVac (L : ℝ) (hL₀ : L₀ ≤ L) : ∀ᶠ N : ℤ in atTop, ∀ u ∈ ball (0 : ℂ) δ,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0 := by
    have hL : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL₀)
    have hSide : 1 ≤ (packet7InitialRadius D / 2) * L := by
      have hl : lo⁻¹ ≤ L := (le_max_right _ _).trans hL₀
      have h : 1 ≤ lo * L := by
        rw [mul_comm, ← div_le_iff₀ hlo, one_div]
        exact hl
      exact h.trans (mul_le_mul_of_nonneg_right hWidth.1 hL.le)
    obtain ⟨s, hs, B, hGuard, _⟩ :=
      HGerm D hWidth hDisc hL hSide (Fin.elim0 : Fin 0 → ℤˣ) (Fin.elim0 : Fin 0 → ℤ × ℤ)
    filter_upwards [hGuard] with N hN u hu
    let z : ℂ × (Fin 0 → ℂ) := (u, 0)
    have hz : z ∈ Metric.eball 0 (Rvac : ℝ≥0∞) := by
      apply mem_eball_zero_iff.mpr
      have hu' : ‖u‖₊ < Rvac := by exact mem_ball_zero_iff.mp hu
      simpa only [enorm_eq_nnnorm, ENNReal.coe_lt_coe, z, Prod.nnnorm_def,
        nnnorm_zero, max_eq_left zero_le] using hu'
    have hv := hN z hz
    simpa only [z, smul_zero, gmt20SignedUVWeight_zero] using hv
  have hVac' : ∀ᶠ L : ℝ in atTop, ∀ᶠ N : ℤ in atTop,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) L N) ≠ 0 :=
    (eventually_ge_atTop L₀).mono fun L hL =>
      (hVac L hL).mono fun N hN =>
        hN _ (mem_ball_zero_iff.mpr (hgδ.trans (half_lt_self hδ)))
  have hCut {J' : Fin 2 → Bool → Profile} (hJ' : Packet9FourierSupportedIn r J') :
      ∀ᶠ L : ℝ in atTop, Tendsto (packet9UVScalarDFAt D g J' L) atTop
        (𝓝 (packet9UVScalarDFLim D g J' L)) := by
    filter_upwards [hUV D hWidth hDisc hJ' g hgUV] with L h
    rw [packet9UVScalarDFLim, h.2.limUnder_eq]
    exact h.2
  have hLabel (a b : Bool) : Packet9FourierSupportedIn r (labels a b (J 0 a) (J 1 b)) := by
    apply packet9FourierSupportedIn_labelled (r := r) _ a b
    intro i w k hk
    fin_cases i
    · exact hJ 0 a k hk
    · exact hJ 1 b k hk
  have hEach (a b : Bool) : ∃ v : ℂ,
      Tendsto (packet9UVScalarDFLim D g (labels a b (J 0 a) (J 1 b))) atTop (𝓝 v) := by
    let P := packet7C3Parameters D
    let Jhat : Fin 2 → Momentum → ℂ := ![packet8ProfileFourier (J 0 a), packet8ProfileFourier (J 1 b)]
    let φ (p : Momentum) := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
    have hc (i : Fin 2) : HasCompactSupport (Jhat i) := by
      fin_cases i
      · exact profileFourier_compact hJ 0 a
      · exact profileFourier_compact hJ 1 b
    have hP : Continuous P.chart := by unfold GMT20Parameters.chart; fun_prop
    have hPi : Continuous P.chartInv := by unfold GMT20Parameters.chartInv; fun_prop
    have hφ : Continuous φ := by
      exact ((profileFourier_continuous _).comp (hP.comp continuous_neg)).mul
        ((profileFourier_continuous _).comp hP)
    have hφc : HasCompactSupport φ := by
      apply HasCompactSupport.of_support_subset_isCompact ((hc 1).image hPi)
      intro p hp
      have hne : Jhat 1 (P.chart p) ≠ 0 := by
        intro h
        exact hp (by simp [φ, h])
      exact ⟨P.chart p, subset_closure hne, P.chartInv_chart p⟩
    obtain ⟨v, hv⟩ := hWard D hWidth hVac ![packet8ChiralitySign a, packet8ChiralitySign b]
      (g : ℂ) hgγ hgδ Jhat hc hφ hφc
    exact ⟨v, derivativeFirstPeriod_of_wardLimit D g a b (J 0 a) (J 1 b) v
      (hCut (hLabel a b)) hVac' hv⟩
  choose v hv using hEach
  exact ⟨_, derivativeFirstPeriod_of_chiralityLimits D g J v
    (hCut hJ) (fun a b => hCut (hLabel a b)) hv⟩

end TiltedIsing.Impl.RG.Weak51.UVPairDraft

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Reference.Packet7R1

/-- The signed UV limit on the compact chart interval supplies the atomic
UV radius on the selected run. -/
theorem packet8_atomicUVRadiusSupply_of_p217Plane
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOn
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) := by
  intro hSelected I hCaps
  apply packet8_atomicUVRadiusSupply_of_p217DerivativeFirstPlaneLimits hBulk hL hksw hPrinted
  intro F hF
  let S := (I F hF).hRun.selection
  let lo := S.s.val / (4 * (1 + S.b * S.s.val))
  have hlo : 0 < lo :=
    div_pos S.s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg S.P.hb.le S.s.property.le)))
  have hd : 0 < S.s.val ^ 2 := pow_pos S.s.property 2
  obtain ⟨R,hR,H⟩ := UVPairDraft.derivativeFirstPeriod_on_compact (hi := 1/2) hlo hd
  refine ⟨R,hR,1,one_pos,?_⟩
  intro i g hg D J hJ
  exact H D (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
    (packet7W4_selectedChart_discriminant_ge S.P i) g hg hJ

end TiltedIsing.Impl.RG.Weak51
