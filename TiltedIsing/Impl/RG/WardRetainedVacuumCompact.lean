-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor
public import Mathlib.Analysis.Analytic.Basic
import all TiltedIsing.Impl.Reference.C3WardRetainedVacuumLimit
public import TiltedIsing.Impl.RG.WardOrdinaryRestartCompact
public import TiltedIsing.Impl.Reference.C3WardFamilyVacuumGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.C3WardVacuumGuard
import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import TiltedIsing.Impl.RG.SharpTwoEdgeWardHurwitz
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! # The retained zero-stop Ward vacuum on a shared coupling disc -/

public section

open Filter Metric Set
open scoped Topology NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

noncomputable local instance wardCompactVacuumFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance wardCompactVacuumRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardCompactVacuumAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardCompactVacuumAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance wardCompactVacuumSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  (IsBoundedSMul.of_norm_smul_le (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Alg m))).continuousSMul

/-- The finite exterior logarithms converge locally uniformly on the
same disc, so Hurwitz passes the actual zero-stop vacuum guard to the
UV-removed restart. -/
theorem packet8WardRetainedZero_vacuum_ne_zero_on_compact
    (G₀ : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters)
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (η : ℝ) (hη : 0 < η) (hsmall : Real.sqrt 1000 * η ≤ 1/64) :
    ∃ r > 0, ∀ (G : AdaptedInfraredCutoffData),
      (∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) →
      packet7InitialRadius G / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters G).discriminant →
      let A := packet7C3Parameters G
      let c := packet7InitialRadius G
      let vacuum (L : ℝ) (g : ℂ) := scalarPart (partialWick (packet7C3RetainedCovariance G L 0)
        (expTrunc (substitute (gmt20NativeUVRestart A packet7C3UVProfile c packet7Gaussian g L))))
      ∀ L ≥ max 1 lo⁻¹,
        (∀ᶠ N : ℤ in atTop, ∀ g ∈ ball (0 : ℂ) r,
          scalarPart (gmt20NativeUVWeight A packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        AnalyticOnNhd ℂ (vacuum L) (ball 0 r) ∧ ∀ g ∈ ball 0 r, vacuum L g ≠ 0 := by
  obtain ⟨R,hR,H⟩ := packet8WardUVWeight_ordinary_coord_tendstoUniformlyOn_compact
    (hi := hi) hlo hd₀ η hη hsmall
  obtain ⟨ε,hε,hFinite⟩ :=
    packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_family_disc G₀ hχ₀ P
  let r := min (R : ℝ) (d₀ * ε)
  have hr : 0 < r := lt_min (NNReal.coe_pos.mpr hR) (mul_pos hd₀ hε)
  have hrR : r ≤ (R : ℝ) := min_le_left _ _
  refine ⟨r, hr, ?_⟩
  intro G hχ hWidth hDisc A c vacuum L hL
  let U := ball (0 : ℂ) r
  let Δ := (A.discriminant : ℂ)
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr A.discriminant_pos.ne')
  have hrε : r ≤ ‖Δ‖ * ε := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right
      (by change d₀ ≤ ‖(A.discriminant : ℂ)‖
          have hpos : 0 < A.discriminant := A.discriminant_pos
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
          exact hDisc) hε.le)
  have h1L : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := zero_lt_one.trans_le h1L
  have hloL : 1 ≤ lo * L := by
    have h := (le_max_right (1 : ℝ) lo⁻¹).trans hL
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hlo).mp h
  have hsL : 1 ≤ (c / 2) * L :=
    hloL.trans (mul_le_mul_of_nonneg_right hWidth.1 hLpos.le)
  obtain ⟨hUV, hCoords⟩ := H G hWidth hDisc hLpos hsL
  refine ⟨hUV.mono (fun _ hN g hg => hN g (ball_subset_ball hrR hg)), ?_⟩
  obtain ⟨N₀, hVguard⟩ := eventually_atTop.mp hUV
  have hFinite := hFinite G hχ L h1L
  let k₀ := N₀.toNat
  let W (n : ℕ) (g : ℂ) :=
    gmt20NativeUVWeight A packet7C3UVProfile c packet7Gaussian g L ((n+k₀ : ℕ) : ℤ)
  let V n g := logNormalized (W n g)
  let v g := gmt20NativeUVRestart A packet7C3UVProfile c packet7Gaussian g L
  let F (X : Alg (irDim c L)) :=
    scalarPart (partialWick (packet7C3RetainedCovariance G L 0) (expTrunc (substitute X)))
  have hk₀ (n : ℕ) : N₀ ≤ ((n+k₀ : ℕ) : ℤ) := by
    change N₀ ≤ ((n + N₀.toNat : ℕ) : ℤ)
    omega
  have hW (n : ℕ) (g : ℂ) (hg : g ∈ U) : scalarPart (W n g) ≠ 0 :=
    hVguard _ (hk₀ n) g (ball_subset_ball hrR hg)
  have hD (n : ℕ) : DifferentiableOn ℂ (V n) U :=
    wardLogNormalized_differentiableOn
      (wardUVWeight_differentiable A packet7C3UVProfile c packet7Gaussian L _).differentiableOn
      (hW n)
  have hcut : Tendsto (fun n : ℕ => ((n+k₀ : ℕ) : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k₀)
  have hV : TendstoUniformlyOn V v atTop U := by
    apply wardUniformExterior_of_coordinates
    intro S
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    exact hcut.eventually (Metric.tendstoUniformlyOn_iff.mp
      ((hCoords S).mono (ball_subset_ball hrR)) δ hδ)
  have hv := hV.continuousOn (Eventually.of_forall fun n => (hD n).continuousOn).frequently
  have hF : Differentiable ℂ F := wardRetainedVacuum_differentiable _
  have hConv := wardLocallyUniform_comp isOpen_ball hV hv hF.continuous
  have hDiff (n : ℕ) : DifferentiableOn ℂ (fun g => F (V n g)) U :=
    hF.comp_differentiableOn (hD n)
  have hz : ∀ᶠ n : ℕ in atTop, ∀ g ∈ U, F (V n g) ≠ 0 := by
    have hshift : Tendsto (fun n : ℕ => n+k₀) atTop atTop :=
      tendsto_add_atTop_nat k₀
    filter_upwards [hshift.eventually hFinite] with n hn g hg
    have hg' : ‖g / Δ‖ ≤ ε := by
      rw [norm_div]
      exact (div_le_iff₀ hΔ).mpr
        (by simpa only [mul_comm] using (mem_ball_zero_iff.mp hg).le.trans hrε)
    exact hn g hg' 1 1 0 0 (hW n g hg)
  have hzero : F (v 0) ≠ 0 := by
    have hv0 : v 0 = 0 := congrFun
      (gmt20NativePotential_zero A packet7C3UVProfile c packet7Gaussian 0) L
    simp only [hv0, F, map_zero, expTrunc_zero, partialWick_one, scalarPart_one]
    exact one_ne_zero
  exact ⟨(hConv.differentiableOn (Eventually.of_forall hDiff) isOpen_ball).analyticOnNhd isOpen_ball,
    hurwitz_ne_zero isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      hDiff hConv hz (mem_ball_self hr) hzero⟩

end TiltedIsing.Impl.Reference
