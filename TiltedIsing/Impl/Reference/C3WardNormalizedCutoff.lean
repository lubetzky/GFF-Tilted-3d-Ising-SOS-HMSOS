-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVAbsolute
import all TiltedIsing.Impl.Reference.C3AnnularNativeResummation
import all TiltedIsing.Impl.Reference.C3AnnularLogResummation
import TiltedIsing.Impl.Reference.C3WardPositiveCutoff
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # Removing the upper cutoff in the actual normalized Ward marks -/

public section

open Filter Metric MvPowerSeries
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

attribute [local instance] markedFinite markedNormedRing markedComplete
attribute [local instance] resummationNormedAlgebra resummationAddGroup resummationContinuousSMul

private theorem wardUVWeight_single_coord_hasSum_of_summable
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (hu : u.Nonempty) (i : Fin 2) :
    let Z := packet7C3WardUVPartition G g L N ω a
    let R := packet7C3UVMarkedReadout G L N
    let W := packet7C3WardUVWeight G g L N (ω 0) (ω 1) (a 0) (a 1)
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    scalarPart W.ordinary ≠ 0 →
    (Summable fun r => ‖PowerSeries.coeff r (read (D i S))‖) →
    HasSum (fun r => packet7C3WardUVOrder G g L N r (fun _ : Fin 1 => ω i) (fun _ => a i) u)
      ((basis _).coord u (if i = 0 then W.normalizedMarks.1 else W.normalizedMarks.2.1)) := by
  intro Z R W read D S hW hS
  obtain ⟨hn, hZ₀, hZ₁, hZ₂, _⟩ := packet7C3WardUVPartition_eval G g L N ω a
  let M := if i = 0 then W.left else W.right
  have hM : HasSum (fun r => PowerSeries.coeff r (read (D i Z))) M := by
    fin_cases i
    · change HasSum (fun r => PowerSeries.coeff r (read (D 0 Z))) W.left
      exact hZ₁
    · change HasSum (fun r => PowerSeries.coeff r (read (D 1 Z))) W.right
      exact hZ₂
  have hC : Z.constantCoeff = 1 := packet7C3WardUVPartition_constant G g L N ω a
  obtain ⟨z, hz⟩ := (isUnit_iff_constantCoeff.mpr (hC ▸ isUnit_one) : IsUnit Z)
  have hproduct : read (D i Z) = read Z * read (D i S) := by
    have h := referenceUV_sourceDerivative_killCompl_eq_logProduct
      (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option (Fin 2))
      z (hz ▸ hC) (some i)
    simpa only [hz, referenceUV_couplingRestriction, D, S, read, map_mul] using
      congrArg (PowerSeries.map R.toRingHom) h
  have hEval : M = W.ordinary * ∑' r, PowerSeries.coeff r (read (D i S)) := by
    let evaluate (U : PowerSeries (Alg (irDim (packet7InitialRadius G) L))) :=
      ∑' r, PowerSeries.coeff r U
    calc
      M = evaluate (read (D i Z)) := hM.tsum_eq.symm
      _ = evaluate (read Z * read (D i S)) := congrArg evaluate hproduct
      _ = evaluate (read Z) * evaluate (read (D i S)) :=
        (tsum_coeff_mul_of_norm_summable (read Z) (read (D i S)) hn hS).2
      _ = _ := congrArg (· * evaluate (read (D i S))) hZ₀.tsum_eq
  let t := scalarPart W.ordinary
  let I := t⁻¹ • ∑ k ∈ Finset.range (4*(irDim (packet7InitialRadius G) L)+1), (1-t⁻¹ • W.ordinary)^k
  have hI : I * W.ordinary = 1 := left_inverse_markedOrdinary W hW
  have hval : I * M = ∑' r, PowerSeries.coeff r (read (D i S)) := by
    rw [hEval, ← mul_assoc, hI, one_mul]
  let Q := (basis (irDim (packet7InitialRadius G) L)).coord u
  have hcoord : Q (if i = 0 then W.normalizedMarks.1 else W.normalizedMarks.2.1) = Q (I * M) := by
    have h (X : Alg (irDim (packet7InitialRadius G) L)) :
        Q (gmt20NativeLogInsertion W.ordinary X) = Q (I * X) := by
      change Q (I * X - algebraMap ℂ _ (scalarPart (I * X))) = Q (I * X)
      rw [map_sub, show Q (algebraMap ℂ _ (scalarPart (I * X))) = 0 from
        coord_algebraMap_of_nonempty hu _, sub_zero]
    rcases eq_or_ne i 0 with hi | hi
    · simpa only [hi, ite_true, M, Packet7C3MarkedWeight.normalizedMarks] using h W.left
    · simpa only [if_neg hi, M, Packet7C3MarkedWeight.normalizedMarks] using h W.right
  change HasSum _ (Q _)
  rw [hcoord, hval]
  refine (hS.of_norm.hasSum.map Q Q.continuous_of_finiteDimensional).congr_fun ?_
  intro r
  simpa only [Function.comp_apply, Q, read, D, S, R, Z, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    referenceUV_restrictedSourceDerivative] using (packet7C3WardUVPartition_single_coord G g L N ω a i u r).symm

/-- On a fixed sufficiently large period, the two singleton marked
actions and mixed marked action have the UV cutoff limits of their
signed series on the same complex coupling disc. The periodized Fourier
profiles and the two chirality labels are independent. -/
theorem packet7C3WardUVWeight_normalizedMarks_coord_tendsto
    (G : AdaptedInfraredCutoffData) :
    ∃ ε > (0 : ℝ), ∃ L₀ : ℝ, ∀ L ≥ L₀,
      ∀ (ω : Fin 2 → ℤˣ) (Jhat : Fin 2 → (ℝ × ℝ) → ℂ)
        (_hJhat : ∀ i, HasCompactSupport (Jhat i))
        (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (_ : 2 ≤ u.card)
        (g : ℂ), g ∈ ball 0 ε →
      let a (i : Fin 2) := packet7C3WardPeriodizedFourier G L (Jhat i)
      let W (N : ℤ) := packet7C3WardUVWeight G g L N (ω 0) (ω 1) (a 0) (a 1)
      (∀ i : Fin 2, ∃ d, Tendsto (fun N => (basis _).coord u
        (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1)) atTop (𝓝 d)) ∧
      (∃ d, Tendsto (fun N => (basis _).coord u (W N).normalizedMarks.2.2) atTop (𝓝 d)) := by
  let P := packet7C3Parameters G
  let s := packet7InitialRadius G / 2
  obtain ⟨hs, _, _, _, _⟩ := packet7C3_selectedTopCarrier G
  obtain ⟨r, hr, T, N₀, hGuard⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVOrder_positiveSeries_tendsto G
  let δ := ‖(P.discriminant : ℂ)‖
  have hδ : 0 < δ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  let ε := min (r/2) (γ*δ)
  refine ⟨ε, lt_min (half_pos hr) (mul_pos hγ hδ),
    max (max 1 s⁻¹) T, ?_⟩
  intro L hL₀ ω Jhat hJhat u hu g hg a W
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left (1 : ℝ) s⁻¹).trans
    ((le_max_left _ _).trans hL₀))
  have hside : 1 ≤ s*L := by
    have h := (le_max_right (1 : ℝ) s⁻¹).trans ((le_max_left _ _).trans hL₀)
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  have hg' := mem_ball_zero_iff.mp hg
  have hz : ‖g / (P.discriminant : ℂ)‖ < γ := by
    rw [norm_div]
    exact (div_lt_iff₀ hδ).mpr (hg'.trans_le (min_le_right _ _))
  have hu' : u.Nonempty := Finset.card_pos.mp (by omega)
  have hVac (N : ℤ) (hN : N₀ ≤ N) (x : ℂ) (hx : x ∈ closedBall 0 (3/2 : ℝ)) :
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian (x*g) L N) ≠ 0 := by
    apply hGuard L ((le_max_right _ _).trans hL₀) N hN
    rw [mem_ball_zero_iff, norm_mul]
    have hx' := mem_closedBall_zero_iff.mp hx
    calc
      _ ≤ (3/2 : ℝ) * ‖g‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
      _ < r := by linarith [hg'.trans_le (min_le_left _ _)]
  have hsum : ∀ᶠ N : ℤ in atTop,
      (∀ i : Fin 2,
        HasSum (fun n => packet7C3WardUVOrder G g L N n
          (fun _ : Fin 1 => ω i) (fun _ => a i) u)
          ((basis _).coord u (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1))) ∧
      HasSum (fun n => packet7C3WardUVOrder G g L N n ω a u) ((basis _).coord u (W N).normalizedMarks.2.2) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hW : scalarPart (W N).ordinary ≠ 0 := by
      change scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian g L N) ≠ 0
      have hv := hVac N hN 1 (by norm_num [mem_closedBall_zero_iff])
      rw [one_mul] at hv
      exact hv
    obtain ⟨h₁, h₂⟩ := packet7C3WardUVPartition_summable_of_vacuum G g L N ω a (hVac N hN)
    refine ⟨fun i => wardUVWeight_single_coord_hasSum_of_summable G g L N ω a u hu' i hW (h₁ i), ?_⟩
    have h := packet7C3WardUVWeight_mixedLog_hasSum_of_summable G g L N ω a hW h₁ h₂ u
    have he : (basis _).coord u (W N).normalizedMarks.2.2 = (basis _).coord u (W N).mixedLog := by
      change (basis _).coord u ((W N).mixedLog - algebraMap ℂ _ (scalarPart (W N).mixedLog)) = _
      rw [map_sub, coord_algebraMap_of_nonempty hu', sub_zero]
    rwa [he]
  constructor
  · intro i
    obtain ⟨_, d, hd⟩ := H L hL hside (fun _ : Fin 1 => ω i)
      (fun _ => Jhat i) (fun _ => hJhat i) u hu g hz
    exact ⟨d, hd.congr' (hsum.mono fun N hN => (hN.1 i).tsum_eq)⟩
  · obtain ⟨_, d, hd⟩ := H L hL hside ω Jhat hJhat u hu g hz
    exact ⟨d, hd.congr' (hsum.mono fun N hN => hN.2.tsum_eq)⟩

end TiltedIsing.Impl.Reference
