-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticBound
public import TiltedIsing.Impl.Reference.GMT17PrintedTopJetTerms
import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticTable
import TiltedIsing.Impl.Reference.GMT17NativeChartMeasuredKineticGain
import Mathlib.Tactic

/-! # Selected one-plaquette kinetic coefficient with the measured input ratio -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17Printed

private theorem secondKineticFlat_term {z : ℂ} (hz : ‖z‖ < 1) (e : Fin 2 ↪ Fin 4) :
    (planeTopFlatSign e : ℂ) * ((kineticFlatExternal e).1 : ℂ) *
      planeSecondPhysicalLine z (kineticFlatFast e) =
      (kineticFlatCount e : ℂ) * planeSecondPhysicalLine z e₁ := by
  unfold kineticFlatCount
  rcases kineticFlat_cases e with h | h | h | h
  · simp [h]
  · have hz₀ : planeSecondPhysicalLine z (kineticFlatFast e) = 0 := by
      rw [planeSecondPhysicalLine_eq_chiral_pair]
      have hf : ¬ ((kineticFlatFast e).1 % 2 = 1 ∧ (kineticFlatFast e).2 % 2 = 0) := by omega
      have hg : ¬ ((kineticFlatFast e).1 % 2 = 0 ∧ (kineticFlatFast e).2 % 2 = 1) := by omega
      rw [ite_eq_right hf, ite_eq_right hg]
    simp [h, hz₀]
  · have hp : e₁.1 % 2 ≠ e₁.2 % 2 := by decide
    rw [h, ite_eq_right hp]
    simp [e₁]
  · have hp : (-e₁).1 % 2 ≠ (-e₁).2 % 2 := by decide
    rw [h, ite_eq_right hp, planeSecondPhysicalLine_neg hz]
    push_cast
    norm_num [e₁]

/-- Sum the retained and fast occurrences together in the native
one-plaquette quadratic readout. The ordered shuffles give the signed
displacement table, including the bare prefactor and the square field
rescaling at the second preparation. -/
theorem secondPreparedKineticTable_eq_signed_selections {z : ℂ} (hz : ‖z‖ < 1) :
    secondPreparedKineticTable z =
      ((-1 / 32 : ℂ) * ∑ e : Fin 2 ↪ Fin 4, (planeTopFlatSign e : ℂ) *
        ((plaquetteOffset (e 0) - plaquetteOffset (e 1)).1 : ℂ) *
        planeSecondPhysicalLine z (plaquetteOffset ((planeTopFlatFast e).getD 0 0) -
          plaquetteOffset ((planeTopFlatFast e).getD 1 0))) / (1 + z)^2 := by
  classical
  have hc : (∑ e : Fin 2 ↪ Fin 4, kineticFlatCount e) = 4 := by
    calc
      _ = ∑ e : {f : Fin 2 → Fin 4 // Function.Injective f}, kineticFlatCount e.val :=
        Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _).symm _ _ (fun _ => rfl)
      _ = ∑ e ∈ Finset.univ.filter Function.Injective, kineticFlatCount e :=
        (Finset.sum_subtype _ (by simp) _).symm
      _ = _ := by rw [Finset.sum_filter]; exact kineticFlatCount_sum
  unfold secondPreparedKineticTable
  change _ = ((-1 / 32 : ℂ) * ∑ e : Fin 2 ↪ Fin 4, (planeTopFlatSign e : ℂ) *
    ((kineticFlatExternal e).1 : ℂ) * planeSecondPhysicalLine z (kineticFlatFast e)) / (1 + z)^2
  simp_rw [secondKineticFlat_term hz]
  rw [← Finset.sum_mul, ← Int.cast_sum, hc]
  push_cast
  ring

/-- The first inner covariance of two phased original fields is
the signed physical line used in the displacement table. -/
theorem secondCovariance_bareFieldAt (z : ℂ) (x y : Position) :
    planeFieldCovariance (planeCovariance 1 z) (bareFieldAt x) (bareFieldAt y) =
      planeSecondPhysicalLine z (x - y) := by
  classical
  simp only [bareFieldAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    planeFieldCovariance_at, smul_eq_mul, planeSecondPhysicalLine]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · have hC : planeCovariance 1 z (x, c) (y, c) =
        planeCovariance 1 z (x - y, c) (0, c) := by
      simp [planeCovariance]
    have hphase : fermiPhase c x * fermiPhase c y = fermiPhase c (x - y) := by
      calc
        _ = fermiPhase c ((x - y) + y) * fermiPhase c y := by rw [sub_add_cancel]
        _ = _ := by rw [fermiPhase_add, mul_assoc, ← pow_two, fermiPhase_sq, mul_one]
    rw [hC]
    linear_combination fermiPrefactor c ^ 2 * planeCovariance 1 z (x - y, c) (0, c) * hphase
  · intro i _ hi
    simp [planeCovariance, hi]

/-- The conserving diagonal of the finite, signed one-plaquette
contraction has the stated horizontal jet. The inverse two in the
external test is the convention of (6.17), p. 49. The ordered fast
complement and the outgoing exterior permutation share the sign. -/
theorem secondPlaquette_signedSelection_horizontal_hasDerivAt (v : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasDerivAt (fun t : ℝ => ((-v / 32) / (1 + z)^2) *
      ∑ e : Fin 2 ↪ Fin 4,
        ((planeTopFlatSign e : ℂ) * planeFieldCovariance (planeCovariance 1 z)
          (bareFieldAt (plaquetteOffset ((planeTopFlatFast e).getD 0 0)))
          (bareFieldAt (plaquetteOffset ((planeTopFlatFast e).getD 1 0)))) *
          ((2 : ℂ)⁻¹ * wordSymbol
            ![bareFieldAt (plaquetteOffset (e 0)), bareFieldAt (plaquetteOffset (e 1))]
            (fun _ => 0) (conservingMomenta (horizontal t))))
      (Complex.I * (v * secondPreparedKineticTable z)) 0 := by
  let x (e : Fin 2 ↪ Fin 4) := plaquetteOffset (e 0)
  let y (e : Fin 2 ↪ Fin 4) := plaquetteOffset (e 1)
  let g (e : Fin 2 ↪ Fin 4) := (planeTopFlatSign e : ℂ) *
    planeFieldCovariance (planeCovariance 1 z)
      (bareFieldAt (plaquetteOffset ((planeTopFlatFast e).getD 0 0)))
      (bareFieldAt (plaquetteOffset ((planeTopFlatFast e).getD 1 0)))
  have hd (e : Fin 2 ↪ Fin 4) := (bareDiagonalWord_hasDerivAt (x e) (y e)).const_mul (g e)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun e _ => hd e)
  have h := hs.const_mul ((-v / 32) / (1 + z)^2)
  apply h.congr_deriv
  rw [secondPreparedKineticTable_eq_signed_selections hz]
  have hnorm (e : Fin 2 ↪ Fin 4) :
      g e * (Complex.I * ((x e - y e).1 : ℂ)) =
        Complex.I * ((planeTopFlatSign e : ℂ) * ((x e - y e).1 : ℂ) *
          planeSecondPhysicalLine z (plaquetteOffset ((planeTopFlatFast e).getD 0 0) -
            plaquetteOffset ((planeTopFlatFast e).getD 1 0))) := by
    dsimp only [g]
    rw [secondCovariance_bareFieldAt]
    ring
  simp_rw [hnorm]
  rw [← Finset.mul_sum]
  dsimp only [x, y]
  ring

/-- The dressed one-plaquette table on a linear prefix has a
quadratic error in the canonical physical-site activity `u=v/4`.
The linear term is exactly `-u * secondShellMass / 2`. -/
theorem secondPreparedKineticTable_activity_sub_norm_le (v : ℂ) {z : ℂ}
    {η B : ℝ} (hv : ‖v‖ / 4 ≤ η) (hz : ‖z‖ ≤ 1 / 2) (hB : ‖z‖ ≤ B * η) :
    ‖v * secondPreparedKineticTable z - (-(v / 4) * (secondShellMass : ℂ) / 2)‖ ≤
      (12 * secondShellMass * B) * η^2 := by
  have hLin : -(v / 4) * (secondShellMass : ℂ) / 2 = v * secondPreparedKineticTable 0 := by
    rw [secondPreparedKineticTable_zero]
    ring
  have hv₄ : ‖v‖ ≤ 4 * η := by linarith
  have hE := secondPreparedKineticTable_sub_norm_le hz
  rw [hLin, ← mul_sub, norm_mul]
  calc
    _ ≤ (4 * η) * (3 * secondShellMass * (B * η)) := by
      have hM : 0 ≤ secondShellMass := secondShellMass_pos.le
      exact mul_le_mul hv₄ (hE.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
        (norm_nonneg _) ((norm_nonneg _).trans hv₄)
    _ = _ := by ring

/-- The same quadratic error on the first ratio actually generated
by the printed top shell. Here the smallness variable is the paper's
plaquette parameter rather than the normalized bare activity. -/
theorem secondPreparedKineticTable_generated_incoming_bound :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      let v : ℂ := bareCoordinate a
      let z := planeRatio (planeFastContribution 0 (planeBare a))
      ‖v * secondPreparedKineticTable z - (-(v / 4) * (secondShellMass : ℂ) / 2)‖ ≤
        (192 * secondShellMass * B) * |a|^2 := by
  obtain ⟨r, B, hr, hB, h⟩ := chartFirstGeneratedRatio_norm_le
  refine ⟨min r (min 1 (1 / (2 * B))), B, lt_min hr (lt_min one_pos (by positivity)), hB, ?_⟩
  intro a ha har v z
  have ha₁ : |a| ≤ 1 := har.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hz : ‖z‖ ≤ B * |a| := h a ha (har.trans_le (min_le_left _ _))
  have hhalf : ‖z‖ ≤ 1 / 2 := hz.trans (by
    have hp := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp
      (har.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hp])
  have hv : ‖v‖ / 4 ≤ 16 * |a| := by
    dsimp only [v]
    rw [Complex.norm_real, Real.norm_eq_abs, bareCoordinate, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
    linarith [Real.abs_exp_sub_one_le ha₁]
  have he : ‖z‖ ≤ (B / 16) * (16 * |a|) := hz.trans_eq (by ring)
  exact (secondPreparedKineticTable_activity_sub_norm_le v hv hhalf he).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Native
