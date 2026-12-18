-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import TiltedIsing.Impl.Reference.C3WardVacuumIncomingSeries
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Finite action and plane kinetic holomorphy at the C.3 restart -/

public section

open Filter MeasureTheory Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private noncomputable local instance restartHolomorphyFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

private noncomputable local instance restartHolomorphyRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

private noncomputable local instance restartHolomorphyAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

private local instance restartHolomorphyAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

private local instance restartHolomorphySMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  (IsBoundedSMul.of_norm_smul_le (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Alg m))).continuousSMul

private theorem restartHolomorphy_of_hasSum {R : ℝ} (hR : 0 < R)
    {d : ℂ} (x : ℕ → ℂ) (F : ℂ → ℂ)
    (hF : ∀ t ∈ ball (0 : ℂ) R, HasSum (fun r => (t / d) ^ (r + 1) * x r) (F t)) :
    AnalyticOnNhd ℂ F (ball 0 (R / 2)) := by
  let t₀ : ℂ := (R / 2 : ℝ)
  have ht : ‖t₀‖ = R / 2 := Complex.norm_of_nonneg (half_pos hR).le
  have ht₀ : t₀ ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr (ht.trans_lt (half_lt_self hR))
  let G (r : ℕ) (t : ℂ) := (t / d) ^ (r + 1) * x r
  have hA (r : ℕ) : AnalyticOnNhd ℂ (G r) (ball 0 (R / 2)) := fun _ _ =>
    ((analyticAt_id.div_const (c := d)).pow _).mul analyticAt_const
  have hDom (r : ℕ) (t : ℂ) (ht' : t ∈ ball (0 : ℂ) (R / 2)) : ‖G r t‖ ≤ ‖G r t₀‖ := by
    simp only [G, norm_mul, norm_pow, norm_div]
    have hNorm : ‖t‖ ≤ ‖t₀‖ := (mem_ball_zero_iff.mp ht').le.trans_eq ht.symm
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hNorm (norm_nonneg _)) _)
      (norm_nonneg _)
  have hSum := (tendstoUniformlyOn_tsum_nat (f := G) ((hF t₀ ht₀).summable.norm)
    hDom).tendstoLocallyUniformlyOn
  have hDiff : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun t => ∑ r ∈ Finset.range n, G r t) (ball 0 (R / 2)) :=
    Eventually.of_forall fun n =>
      ((Finset.range n).analyticOnNhd_fun_sum fun r _ => hA r).differentiableOn
  have hH := (hSum.differentiableOn hDiff isOpen_ball).analyticOnNhd isOpen_ball
  apply hH.congr isOpen_ball
  intro t ht
  exact (hF t (ball_subset_ball (half_lt_self hR).le ht)).tsum_eq

/-- On the actual scale-zero ordinary action, every finite exterior readout
is holomorphic on one disc chosen before the period or readout. -/
theorem packet7C3WardUVRestart_readout_analyticOnNhd (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ R > 0, ∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => l (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))
        (ball 0 R) := by
  classical
  intro P c
  let s := c / 2
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨R, κ, C, L₀, hR, hκ, hC, H⟩ :=
    packet7C3WardUVRestart_hasSum_incoming_of_restoredOrders G 1 one_pos
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (1 / s),
    eventually_gt_atTop (0 : ℝ)] with L hL hSide hLpos
  have hT : 0 < s * L := mul_pos hs hLpos
  letI positivePeriod : Fact (0 < s * L) := ⟨hT⟩
  have hSide' : 1 ≤ s * L := by simpa only [mul_comm s L] using (div_le_iff₀ hs).mp hSide
  obtain ⟨U, hU⟩ := H L hT hL hSide'
  intro l
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let B (r : ℕ) : Alg (irDim c L) := ∑ u : Finset (Fin (4 * irDim c L)),
    if hu : 2 ≤ u.card then
      (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L (s * L) a u β Fin.elim0 x
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoreCoefficient (s * L) (U u.card hu β r)]) • basis _ u
    else 0
  refine restartHolomorphy_of_hasSum hR (d := P.discriminant)
    (fun r => l (B r)) _ fun t ht => ?_
  have h := (hU t ht).2.1.map l l.toContinuousLinearMap.continuous
  have hRead : HasSum (fun r => l ((t / (P.discriminant : ℂ))^(r+1) • B r))
      (l (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian t L)) := h
  refine hRead.congr_fun fun r => ?_
  simp only [map_smul, smul_eq_mul]

/-- The actual plane kinetic ratio at the UV restart is holomorphic and
has modulus at most one half on a coupling disc chosen before the chart.
The widths range over a compact subset of positive lengths and the
chart discriminant has a positive lower bound. -/
theorem packet7C3WardUVRestart_kinetic_analyticOnNhd_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) (d : ℝ) (hd : 0 < d) :
    ∃ R > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let z (g : ℂ) := P.scalarRatio (limitLocalValues c
        (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
      d ≤ P.discriminant →
        AnalyticOnNhd ℂ z (ball 0 R) ∧ ∀ g ∈ ball (0 : ℂ) R, ‖z g‖ ≤ 1/2 := by
  obtain ⟨R, _, hR, _, H⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_compact K hK hpos d hd
  refine ⟨R, hR, ?_⟩
  intro G hWidth P c z hDet
  obtain ⟨J, _, hJ, hJet⟩ := H G hWidth hDet
  refine ⟨?_, fun g hg => (hJet g hg).2.2⟩
  have he (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) : z g = -J g / (P.sqrtDisc : ℂ) := by
    change -(limUnder atTop fun L => ((finiteLocalValues c L
      (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).grad 1).2) /
        (P.sqrtDisc : ℂ) = _
    rw [(hJet g hg).1.limUnder_eq]
  exact ((hJ.neg).div_const (c := (P.sqrtDisc : ℂ))).congr isOpen_ball
    (fun g hg => (he g hg).symm)

/-- The actual plane kinetic ratio at the UV restart is holomorphic and
has modulus at most one half on one coupling disc at a supplied chart. -/
theorem packet7C3WardUVRestart_kinetic_analyticOnNhd (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let z (g : ℂ) := P.scalarRatio (limitLocalValues c
      (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
    ∃ R > 0, AnalyticOnNhd ℂ z (ball 0 R) ∧ ∀ g ∈ ball (0 : ℂ) R, ‖z g‖ ≤ 1/2 := by
  intro P c z
  have hs : 0 < c / 2 := (packet7C3_selectedTopCarrier G).1
  obtain ⟨R, hR, H⟩ := packet7C3WardUVRestart_kinetic_analyticOnNhd_on_compact
    {c / 2} isCompact_singleton (Set.singleton_subset_iff.mpr hs) P.discriminant P.discriminant_pos
  exact ⟨R, hR, H G rfl le_rfl⟩

end TiltedIsing.Impl.Reference
