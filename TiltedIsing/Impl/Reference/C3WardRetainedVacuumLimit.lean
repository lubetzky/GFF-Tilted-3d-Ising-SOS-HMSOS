-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor
public import Mathlib.Analysis.Analytic.Basic
import TiltedIsing.Impl.Reference.C3WardOrdinaryUniformCutoff
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.C3WardVacuumGuard
import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import TiltedIsing.Impl.RG.SharpTwoEdgeWardHurwitz
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! # Locally uniform convergence of the retained Ward vacuum at zero stop

The finite retained Gaussian scalar is a polynomial of the normalized
ordinary action on a fixed exterior carrier. Its argument converges
coordinatewise and uniformly on the coupling disc.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

noncomputable local instance wardVacuumFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance wardVacuumRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardVacuumAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardVacuumAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance wardVacuumSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  (IsBoundedSMul.of_norm_smul_le (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Alg m))).continuousSMul

private theorem wardExpTrunc_differentiable {m : ℕ} :
    Differentiable ℂ (expTrunc (m := m)) := by
  unfold expTrunc
  apply Differentiable.fun_sum
  intro n _
  simp only [Algebra.smul_def]
  exact Differentiable.fun_mul (differentiable_const _)
    ((differentiable_id (𝕜 := ℂ) (E := Alg m)).fun_pow n)

private theorem wardBareVertex_differentiable {m : ℕ} (L : ℝ) (X : Alg m) :
    Differentiable ℂ (fun g : ℂ => (g / (L : ℂ)^6) • X) := by
  let a := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
  have ha := a.differentiable.comp (differentiable_id.div_const ((L : ℂ)^6))
  simp only [Algebra.smul_def]
  exact ha.mul_const X

private theorem wardUVWeight_differentiable (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (L : ℝ) (N : ℤ) :
    Differentiable ℂ (fun g => gmt20NativeUVWeight P χ c v g L N) := by
  let b := gmt20NativeUVRadius N
  let E := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P χ c L N))
  have hVertex : Differentiable ℂ (fun g => gmt20NativeUVVertex P χ v g L N) := by
    unfold gmt20NativeUVVertex
    exact wardBareVertex_differentiable L _
  have hSub := (substitute (m := irDim b L)).toLinearMap.toContinuousLinearMap.differentiable
  have hE := E.toContinuousLinearMap.differentiable
  exact hE.comp (wardExpTrunc_differentiable.comp (hSub.comp hVertex))

private theorem wardLogNormalized_differentiableOn {m : ℕ} {W : ℂ → Alg m} {U : Set ℂ}
    (hW : DifferentiableOn ℂ W U) (hVac : ∀ g ∈ U, scalarPart (W g) ≠ 0) :
    DifferentiableOn ℂ (fun g => logNormalized (W g)) U := by
  have hScalar : DifferentiableOn ℂ (fun g => scalarPart (W g)) U :=
    (scalarPart (m := m)).toContinuousLinearMap.differentiable.comp_differentiableOn hW
  let a := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
  have ha : DifferentiableOn ℂ (fun g => a ((scalarPart (W g))⁻¹)) U :=
    a.differentiable.comp_differentiableOn (hScalar.inv hVac)
  have hNormalized : DifferentiableOn ℂ (fun g => (scalarPart (W g))⁻¹ • W g - 1) U := by
    simp only [Algebra.smul_def]
    exact (ha.fun_mul hW).fun_sub (differentiableOn_const 1)
  unfold logNormalized
  apply DifferentiableOn.fun_sum
  intro n _
  simp only [Algebra.smul_def]
  exact DifferentiableOn.fun_mul (differentiableOn_const _) (hNormalized.fun_pow (n + 1))

private theorem wardRetainedVacuum_differentiable {m : ℕ} (C : Fin m → ℂ) :
    Differentiable ℂ (fun V : Alg m =>
      scalarPart (partialWick C (expTrunc (substitute V)))) := by
  let E := (scalarPart (m := m)).comp (partialWick C)
  exact E.toContinuousLinearMap.differentiable.comp
    (wardExpTrunc_differentiable.comp
      (substitute (m := m)).toLinearMap.toContinuousLinearMap.differentiable)

private theorem wardUniformExterior_of_coordinates {m : ℕ} {V : ℕ → ℂ → Alg m}
    {v : ℂ → Alg m} {U : Set ℂ}
    (h : ∀ S, TendstoUniformlyOn (fun n g => (basis m).coord S (V n g))
      (fun g => (basis m).coord S (v g)) atTop U) :
    TendstoUniformlyOn V v atTop U := by
  have hBasis (S : Finset (Fin (4*m))) :
      TendstoUniformlyOn (fun n g => (basis m).coord S (V n g) • basis m S)
        (fun g => (basis m).coord S (v g) • basis m S) atTop U :=
    ((1 : ℂ →L[ℂ] ℂ).smulRight (basis m S)).lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn (h S)
  have hSum (T : Finset (Finset (Fin (4*m)))) :
      TendstoUniformlyOn (fun n g => ∑ S ∈ T, (basis m).coord S (V n g) • basis m S)
        (fun g => ∑ S ∈ T, (basis m).coord S (v g) • basis m S) atTop U := by
    classical
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds.tendstoUniformlyOn_const U
    | insert S T hS ih =>
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hBasis S) (ε/2) (half_pos hε),
        Metric.tendstoUniformlyOn_iff.mp ih (ε/2) (half_pos hε)] with n hn hT g hg
      rw [Finset.sum_insert hS, Finset.sum_insert hS]
      exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [hn g hg, hT g hg])
  simpa only [Module.Basis.coord_apply, Module.Basis.sum_repr] using hSum Finset.univ

private theorem wardLocallyUniform_comp {m : ℕ} {V : ℕ → ℂ → Alg m} {v : ℂ → Alg m}
    {U : Set ℂ} (hU : IsOpen U) (h : TendstoUniformlyOn V v atTop U)
    (hv : ContinuousOn v U) {F : Alg m → ℂ} (hF : Continuous F) :
    TendstoLocallyUniformlyOn (fun n g => F (V n g)) (fun g => F (v g)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hK hc u hu
  have hc' := hc.image_of_continuousOn (hv.mono hK)
  have hClose := hc'.uniformContinuousAt_of_continuousAt F (fun _ _ => hF.continuousAt) hu
  exact (h _ hClose).mono fun n hn g hg => hn g (hK hg) ⟨g,hg,rfl⟩

/-- The UV-removed retained vacuum on the selected chart is holomorphic and
nonzero on a common zero-stop disc. The disc and lower period threshold are
chosen before the two labelled insertions. -/
theorem packet7C3WardRetainedZero_vacuum_ne_zero_on_disc
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let A := packet7C3Parameters G
    let c := packet7InitialRadius G
    let vacuum (L : ℝ) (g : ℂ) := scalarPart (partialWick (packet7C3RetainedCovariance G L 0)
      (expTrunc (substitute (gmt20NativeUVRestart A packet7C3UVProfile c packet7Gaussian g L))))
    ∃ r > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀,
      AnalyticOnNhd ℂ (vacuum L) (ball 0 r) ∧ ∀ g ∈ ball 0 r, vacuum L g ≠ 0 := by
  intro A c vacuum
  let s := c / 2
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  let Δ := (A.discriminant : ℂ)
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr A.discriminant_pos.ne')
  obtain ⟨R,hR,H⟩ := packet7C3WardUVWeight_ordinary_coord_tendstoUniformlyOn G
  obtain ⟨rUV,hrUV,LUV,N₀,hUV⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  obtain ⟨ε,hε,hFinite⟩ :=
    packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_disc_of_uvGuard G hχ P
  let r := min R (min rUV (‖Δ‖ * ε))
  let U := ball (0 : ℂ) r
  have hr : 0 < r := lt_min hR (lt_min hrUV (mul_pos hΔ hε))
  have hrR : r ≤ R := min_le_left _ _
  have hrUV' : r ≤ rUV := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ‖Δ‖ * ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,max LUV (max 1 s⁻¹),?_⟩
  intro L hL
  have hLUV := (le_max_left LUV (max 1 s⁻¹)).trans hL
  have hside := (le_max_right LUV (max 1 s⁻¹)).trans hL
  have h1L : 1 ≤ L := (le_max_left (1 : ℝ) s⁻¹).trans hside
  have hLpos : 0 < L := zero_lt_one.trans_le h1L
  have hsL : 1 ≤ s * L := by
    have h := (le_max_right (1 : ℝ) s⁻¹).trans hside
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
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
    hUV L hLUV _ (hk₀ n) g (ball_subset_ball hrUV' hg)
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
      ((H L hLpos hsL S).mono (ball_subset_ball hrR)) δ hδ)
  have hv := hV.continuousOn (Eventually.of_forall fun n => (hD n).continuousOn).frequently
  have hF : Differentiable ℂ F := wardRetainedVacuum_differentiable _
  have hConv := wardLocallyUniform_comp isOpen_ball hV hv hF.continuous
  have hDiff (n : ℕ) : DifferentiableOn ℂ (fun g => F (V n g)) U :=
    hF.comp_differentiableOn (hD n)
  have hz : ∀ᶠ n : ℕ in atTop, ∀ g ∈ U, F (V n g) ≠ 0 := by
    have hshift : Tendsto (fun n : ℕ => n+k₀) atTop atTop :=
      tendsto_add_atTop_nat k₀
    filter_upwards [hshift.eventually (hFinite L h1L)] with n hn g hg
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

/-- On a common disc the UV and zero-stop vacuum guards hold on the
selected history. The remaining shell guards propagate the retained
vacua through every supplied stop. -/
theorem packet7C3WardRetainedGuards_of_shellGuards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let A := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ r > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g ∈ ball (0 : ℂ) r,
      ∀ (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ),
        let V := gmt20NativePotential A packet7C3UVProfile c packet7Gaussian g
        let B := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
        (∀ k < H, ‖A.scalarRatio (limitLocalValues c (V k))‖ < 1 ∧
          scalarPart (packet7C3WardAbsorbedWeight G g L k (B k)).ordinary ≠ 0) →
        Packet7C3WardRetainedGuards G g L ω₁ ω₂ a₁ a₂ H := by
  intro A c
  obtain ⟨r, hr, L₀, hZero⟩ := packet7C3WardRetainedZero_vacuum_ne_zero_on_disc G hχ P
  obtain ⟨rUV, hrUV, LUV, NUV, hUV⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  refine ⟨min r rUV, lt_min hr hrUV, max 1 (max L₀ LUV), ?_⟩
  intro L hL g hg ω₁ ω₂ a₁ a₂ H V B hShell
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLUV : LUV ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hzero := (hZero L hL₀).2 g (ball_subset_ball (min_le_left _ _) hg)
  refine packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards
    G g L hLpos ω₁ ω₂ a₁ a₂ H ?_ hzero hShell
  exact (eventually_ge_atTop NUV).mono fun N hN =>
    hUV L hLUV N hN g (ball_subset_ball (min_le_right _ _) hg)

/-- In original length units each retained exterior coordinate of the
selected restart is holomorphic on a disc chosen before the period and
the exterior word. -/
theorem packet7C3WardUVRestart_coord_analytic_on_disc (G : AdaptedInfraredCutoffData) :
    let A := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ r > 0, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ S : Finset (Fin (4*irDim c L)),
      AnalyticOnNhd ℂ (fun g => (basis _).coord S
        (gmt20NativeUVRestart A packet7C3UVProfile c packet7Gaussian g L)) (ball 0 r) := by
  intro A c
  have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  obtain ⟨R,hR,H⟩ := packet7C3WardUVWeight_ordinary_coord_tendstoUniformlyOn G
  obtain ⟨rUV,hrUV,LUV,N₀,hUV⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  let r := min R rUV
  refine ⟨r, lt_min hR hrUV, max LUV (max 1 (c/2)⁻¹), ?_⟩
  intro L hL S
  have hLUV := (le_max_left LUV (max 1 (c/2)⁻¹)).trans hL
  have hside := (le_max_right LUV (max 1 (c/2)⁻¹)).trans hL
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hside)
  have hsL : 1 ≤ (c/2)*L := by
    have h := (le_max_right (1 : ℝ) (c/2)⁻¹).trans hside
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  have hCoord := ((basis (irDim c L)).coord S).toContinuousLinearMap.differentiable
  have hDiff : ∀ᶠ N : ℤ in atTop, DifferentiableOn ℂ (fun g => (basis _).coord S
      (logNormalized (gmt20NativeUVWeight A packet7C3UVProfile c packet7Gaussian g L N))) (ball 0 r) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hW : DifferentiableOn ℂ
        (fun g => gmt20NativeUVWeight A packet7C3UVProfile c packet7Gaussian g L N) (ball 0 r) :=
      (wardUVWeight_differentiable A packet7C3UVProfile c packet7Gaussian L N).differentiableOn
    exact hCoord.comp_differentiableOn (wardLogNormalized_differentiableOn hW
      (fun g hg => hUV L hLUV N hN g (ball_subset_ball (min_le_right _ _) hg)))
  have hConv := ((H L hLpos hsL S).mono (ball_subset_ball (min_le_left R rUV))).tendstoLocallyUniformlyOn
  exact (hConv.differentiableOn hDiff isOpen_ball).analyticOnNhd isOpen_ball

end TiltedIsing.Impl.Reference
