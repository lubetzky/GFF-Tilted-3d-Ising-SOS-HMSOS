-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProjectedSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoff
import TiltedIsing.Impl.Reference.C3AnnularVacuumGuard
import Mathlib.Tactic

/-! # Absolute convergence of the separate pure-coupling vacuum series -/

public section

open Filter Set
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

private theorem vacuum_comp_norm_le {m n : ℕ}
    (p : (ℂ × (Fin m → ℂ)) [×n]→L[ℂ] ℂ) :
    let drop : (ℂ × (Fin m → ℂ)) →L[ℂ] (ℂ × (Fin m → ℂ)) :=
      (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod 0
    ‖p.compContinuousLinearMap (fun _ => drop)‖ ≤ ‖p (fun _ => (1, 0))‖ := by
  intro drop
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv (i : Fin n) : drop (v i) = (v i).1 • ((1, 0) : ℂ × (Fin m → ℂ)) := by
    ext <;> simp [drop]
  simp_rw [hv]
  change ‖p.toMultilinearMap (fun i => (v i).1 • ((1, 0) : ℂ × (Fin m → ℂ)))‖ ≤ _
  rw [MultilinearMap.map_smul_univ, norm_smul, norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (norm_nonneg _)
  intro i _
  exact norm_fst_le _

/-- The scalar series with all source slots set to zero is summable at
each cutoff on one common physical coupling radius. No convergence in
cutoff is required for this vacuum series. -/
theorem packet9UV_pureCouplingSeries_summable_of_selectedBand
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (htop : ∀ M : ℕ, ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) {m : ℕ} :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let N (M : ℕ) : ℤ := (M : ℤ)+k+1
    let E := ℂ × (Fin m → ℂ)
    let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod 0
    ∃ R : ℝ≥0, 0 < R ∧ ∀ M : ℕ, 1 ≤ M → ∀ p : FormalMultilinearSeries ℂ E ℂ,
      (∀ n (g : ℝ), p n (fun _ => ((g : ℂ), 0)) = scalarPart
        (gmt20NativeRestrictModes (gmt20NativeUVRadius (N M)) c L
          (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L (N M))
            (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L (N M))) n))) →
      Summable (fun n => ‖(p n).compContinuousLinearMap (fun _ => drop)‖ * (R : ℝ)^n) := by
  intro c P N E drop
  let s := c/2
  let T := s*L
  let K : Set ℝ := {s}
  have hK : K ⊆ Ioi 0 := fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hs
  obtain ⟨γ, hγ, H⟩ := nativeUVC3TopVacuumSeries_summable_on_compact
    K isCompact_singleton hK ε hε hsmall
  let R : ℝ≥0 := Real.toNNReal (γ * P.discriminant / 2)
  have hD : 0 < P.discriminant := P.discriminant_pos
  have hR : 0 < R := Real.toNNReal_pos.mpr (div_pos (mul_pos hγ hD) (by norm_num))
  have hP : ‖((R : ℝ) : ℂ)/(P.discriminant : ℂ)‖ ≤ γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg R.coe_nonneg,
      show ‖P.discriminant‖ = P.discriminant from Real.norm_of_nonneg hD.le,
      div_le_iff₀ hD]
    change (Real.toNNReal (γ * P.discriminant / 2) : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
    exact div_le_self (mul_pos hγ hD).le (by norm_num)
  refine ⟨R, hR, fun M hM p hDiag => ?_⟩
  have hSeries : Summable fun n => ‖p n (fun _ => (((R : ℝ) : ℂ), (0 : Fin m → ℂ)))‖ := by
    have hn := (H T s (mul_pos hs hL) (Set.mem_singleton s) hT₁ top 0 M (Nat.zero_le _)
      (((R : ℝ) : ℂ)/(P.discriminant : ℂ)) hP).mul_left ‖(T : ℂ)^2‖
    refine hn.congr fun n => ?_
    rw [hDiag n (R : ℝ)]
    have hRead := packet7C3UVVacuumOrder_eq_topVacuum D (R : ℝ) L hL k hs hk top M hM (htop M) n
    rw [hRead]
    exact (norm_mul _ _).symm
  refine hSeries.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hEval : ‖p n (fun _ => (((R : ℝ) : ℂ), (0 : Fin m → ℂ)))‖ =
      ‖p n (fun _ => (1, 0))‖ * (R : ℝ)^n := by
    have htuple : (fun _ : Fin n => (((R : ℝ) : ℂ), (0 : Fin m → ℂ))) =
        fun _ => ((R : ℝ) : ℂ) • ((1, 0) : E) := by
      funext i
      ext <;> simp
    rw [htuple]
    change ‖(p n).toMultilinearMap (fun _ => ((R : ℝ) : ℂ) • ((1, 0) : E))‖ = _
    rw [MultilinearMap.map_smul_univ, norm_smul, Fin.prod_const, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg R.coe_nonneg, mul_comm]
    rfl
  rw [hEval]
  exact mul_le_mul_of_nonneg_right (vacuum_comp_norm_le (p n)) (by positivity)

end TiltedIsing.Impl.RG.Weak51
