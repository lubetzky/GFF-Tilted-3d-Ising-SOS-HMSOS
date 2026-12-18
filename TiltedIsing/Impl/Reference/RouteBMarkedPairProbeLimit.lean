-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVProbeWord
public import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import TiltedIsing.Impl.Reference.PlaneTrimLeaf
import all TiltedIsing.Impl.Reference.FreeRun

/-! # Signed period limit of an untrimmed marked quadratic word -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem variation_real_univ_le_of_etvDist_le_one {X : Type*} [MeasurableSpace X]
    (U V : VectorMeasure X ℂ) [IsFiniteMeasure V.variation]
    (hUV : VectorMeasure.etvDist U V ≤ 1) :
    U.variation.real univ ≤ (V.variation univ + 1).toReal := by
  have hDiff : (U - V).variation univ ≤ 1 := hUV
  have hTriangle : U.variation univ ≤ (U - V).variation univ + V.variation univ := by
    have h := Measure.le_iff.mp (VectorMeasure.variation_add_le
      (μ := U - V) (ν := V)) univ MeasurableSet.univ
    rwa [sub_add_cancel, Measure.add_apply] at h
  have hBound : U.variation univ ≤ V.variation univ + 1 :=
    hTriangle.trans ((add_le_add hDiff le_rfl).trans_eq (add_comm _ _))
  have hFinite : V.variation univ + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top V.variation univ, ENNReal.one_ne_top⟩
  change (U.variation univ).toReal ≤ _
  exact ENNReal.toReal_mono hFinite hBound

/-- The native probe of an untrimmed marked word keeps its signed lowest
mode in the plane limit. The branches with positive retained derivative
order tend to zero by the retained mesh factor. The measures may vary in
total variation along the period limit. -/
theorem routeB_nativeOutgoingProbe_pair_tendsto_of_variation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (L : ι → {x : ℝ // 0 < x}) (hL : Tendsto (fun i => (L i).val) l atTop)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (a : ℂ)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (U : ι → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [IsFiniteMeasure V.variation]
    (hvar : Tendsto (fun i => VectorMeasure.etvDist (U i) V) l (𝓝 0)) :
    let c := packet7InitialRadius D
    let s := c/2
    let B := (nativeDivisor D g j)⁻¹ * ((s : ℂ)⁻¹)^2 * a⁻¹^2
    Tendsto (fun i =>
      letI : Fact (0 < s * (L i).val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) (L i).property⟩
      nativeOutgoingProbe D g w (L i).val j
        (nativeSuccessorPairedJetWord c (L i).val (s * (L i).val) a β dirs (U i))) l
      (𝓝 (if ordinaryJetOrder dirs = 0 then
        B * (∫ᵛ y, nativeUVLowestModeTest 0 w β y ∂[ContinuousLinearMap.mul ℝ ℂ; V])
        else 0)) := by
  intro c s B
  let T i := s * (L i).val
  have hs : 0 < s := half_pos (packet7InitialRadius_pos D)
  have hT : Tendsto T l atTop := (tendsto_const_mul_atTop_of_pos hs).mpr hL
  have hMode := hL.eventually (eventually_zeroMode_mem D)
  by_cases hdirs : ordinaryJetOrder dirs = 0
  · rw [if_pos hdirs]
    have hd : dirs = fun _ => [] := funext ((ordinaryJetOrder_eq_zero_iff dirs).mp hdirs)
    subst dirs
    refine ((nativeUVLowestModePairing_tendsto_of_variation T hT w β U V hvar).const_mul B).congr' ?_
    filter_upwards [hMode] with i hi
    letI : Fact (0 < T i) := ⟨mul_pos hs (L i).property⟩
    change B * (∫ᵛ y, nativeUVLowestModeTest (T i) w β y
        ∂[ContinuousLinearMap.mul ℝ ℂ; U i]) = _
    have hRatio : ((L i).val : ℂ) / (T i : ℂ) = (s : ℂ)⁻¹ := by
      dsimp only [T]
      rw [Complex.ofReal_mul, div_mul_eq_div_div_swap, div_self
        (Complex.ofReal_ne_zero.mpr (L i).property.ne'), one_div]
    rw [nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul,
      nativeUVLowestModeProbe_word_eq c (L i).val (T i) hi a w β (U i), hRatio]
    simp only [B, mul_assoc]
  · rw [if_neg hdirs]
    have hBound : ∀ᶠ i in l, (U i).variation.real univ ≤ (V.variation univ + 1).toReal :=
      (hvar.eventually_le_const (show (0 : ℝ≥0∞) < 1 by simp)).mono fun i hi =>
        variation_real_univ_le_of_etvDist_le_one (U i) V hi
    let C : ℝ := 2 * ‖nativeDivisor D g j‖⁻¹ * s⁻¹^2 * ‖a‖⁻¹^2
    have hπ : Tendsto (fun i => Real.pi / T i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT
    have hLimit : Tendsto (fun i => C * (Real.pi / T i)^ordinaryJetOrder dirs *
        (V.variation univ + 1).toReal) l (𝓝 0) := by
      simpa only [zero_pow hdirs, mul_zero, zero_mul] using
        ((hπ.pow (ordinaryJetOrder dirs)).const_mul C).mul_const (V.variation univ + 1).toReal
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
    filter_upwards [hMode, hBound] with i hi hb
    letI : Fact (0 < T i) := ⟨mul_pos hs (L i).property⟩
    have h := nativeOutgoingProbe_pairedJetWord_norm_le D g w (L i).val (T i) hi j a β dirs (U i)
    have hRatio : (L i).val / T i = s⁻¹ := by
      dsimp only [T]
      rw [div_mul_eq_div_div_swap, div_self (L i).property.ne', one_div]
    rw [hRatio] at h
    have hPow : 0 ≤ (Real.pi / T i)^ordinaryJetOrder dirs :=
      pow_nonneg (div_nonneg Real.pi_pos.le (mul_pos hs (L i).property).le) _
    have hC : 0 ≤ C := by dsimp [C]; positivity
    exact h.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hC hPow))

end TiltedIsing.Impl.Reference.Packet7R1
