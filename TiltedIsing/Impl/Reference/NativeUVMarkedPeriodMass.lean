-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.UVSourceBudget
public import TiltedIsing.Impl.Reference.NativeUVRawOrders
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVPeriod
import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformWeightLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCoefficientLimit
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Weighted mass of the fixed-period pinned source endpoint -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The positive-order, positive-even-degree C.3 coefficients pinned at the
source have a weighted fixed-period limit of joint mass (O(‖u‖)). The
limit family and cutoff comparison are independent of the coupling. -/
theorem nativeUV_markedPeriodMass_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
      ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∃ U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin 1 → Bool) → (Fin f → Bool × Bool) →
          ℕ → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ,
        (∀ f hf χ α r top, Tendsto (fun M : ℕ =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
            (U f hf χ α r - nativeUVC3TopCoefficient L w hL (hpos w.property)
              top 0 M r χ α (.inr 0)).variation) atTop (𝓝 0)) ∧
        ∀ u : ℂ, ‖u‖ ≤ d →
          (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
            ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
              ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
                nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf χ α (r+1)).variation
            else 0) ≤ ENNReal.ofReal (C * ‖u‖) := by
  classical
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000*ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ₀, hκ₀, γ, hγ, H⟩ :=
    nativeUVC3Top_positiveSeries_uniformWeight_limit_on_compact K hK hpos ε hε hsmall
  obtain ⟨κ₁, d, C, hκ₁, hd, hC, hmass⟩ := nativeC3SourcePinnedMass_positive_on_compact K hK hpos a ha
  let κ := min κ₀ κ₁
  refine ⟨κ, d, C, lt_min hκ₀ hκ₁, hd, hC, ?_⟩
  intro w L _ hL hside
  choose A hA hA' using H
  have hFamily (f : ℕ) (hf : 2 ≤ f ∧ Even f) (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :=
    hA' 0 1 f hf.1 w w.property L hL hside χ α (.inr 0)
  choose U hU using hFamily
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hconv (f : ℕ) (hf : 2 ≤ f ∧ Even f) (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool)
      (r : ℕ) (top : NativeUVC3TopDilation) :
      Tendsto (fun M : ℕ => ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
        (U f hf χ α r - nativeUVC3TopCoefficient L w hL (hpos w.property)
          top 0 M r χ α (.inr 0)).variation) atTop (𝓝 0) := by
    let Q := (ENNReal.ofReal γ)^r
    have hQ : Q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
    have hQt : Q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    let B := Q⁻¹ * A 0 1 f hf.1
    have hB : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hQ) (hA 0 1 f hf.1)
    have hlim : Tendsto (fun M : ℕ => B * (3/4 : ℝ≥0∞)^M) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hB)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun M => ?_)
    have hM := (ENNReal.le_tsum r).trans (hU f hf χ α top M (Nat.zero_le M))
    simp only [Nat.sub_zero] at hM
    have hm := mul_le_mul' (le_refl Q⁻¹) hM
    change Q⁻¹ * (Q * ∫⁻ x, nativeUVWeight κ₀ (referenceUV_toSquareTorus L ∘ x) ∂
      (U f hf χ α r - nativeUVC3TopCoefficient L w hL (hpos w.property)
        top 0 M r χ α (.inr 0)).variation) ≤ _ at hm
    rw [← mul_assoc, ENNReal.inv_mul_cancel hQ hQt, one_mul, ← mul_assoc] at hm
    exact (lintegral_mono fun _ => nativeUVWeight_exp_mono (min_le_left _ _) _).trans hm
  refine ⟨U, hconv, ?_⟩
  · intro u hu
    let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    let mass (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f ∧ Even f then
      ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
        nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf χ α r).variation
      else 0
    let T (M f r : ℕ) := nativeC3SourcePinnedMass L w hL (hpos w.property) t M κ₁ a r f
    have hFatou (f r : ℕ) : mass f r ≤ liminf (fun M => T M f r) atTop := by
      by_cases hf : 2 ≤ f ∧ Even f
      · let F (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) (M : ℕ) :=
          nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ α (.inr 0)
        let G χ α M := ∫⁻ x, nativeUVWeight κ₁ (referenceUV_toSquareTorus L ∘ x) ∂(F χ α M).variation
        have hsub (χ : Fin 1 → Bool) (α : Fin f → Bool × Bool) :
            (∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf χ α r).variation) ≤
              liminf (G χ α) atTop := by
          refine (weighted_variation_liminf_of_error _ _ _ (hconv f hf χ α r t)).trans ?_
          exact liminf_le_liminf (Eventually.of_forall fun M => lintegral_mono
            fun _ => nativeUVWeight_exp_mono (min_le_right _ _) _) (by isBoundedDefault)
            (by isBoundedDefault)
        simp only [mass, T, nativeC3SourcePinnedMass, dite_eq_left hf, ite_eq_left hf]
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        refine (Finset.sum_le_sum fun χ _ => (Finset.sum_le_sum fun α _ => hsub χ α).trans
          (referencePlanar_fintypeSum_liminf_le _)).trans ?_
        exact referencePlanar_fintypeSum_liminf_le _
      · simp [mass, hf]
    let q r := ENNReal.ofReal (‖u‖^(r+1))
    change (∑' r, q r * ∑' f, mass f (r+1)) ≤ _
    calc
      _ = ∑' r, ∑' f, q r * mass f (r+1) := by simp only [ENNReal.tsum_mul_left]
      _ ≤ ∑' r, ∑' f, liminf (fun M => q r * T M f (r+1)) atTop := by
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (hFatou f (r+1))
      _ ≤ ∑' r, liminf (fun M => ∑' f, q r * T M f (r+1)) atTop :=
        ENNReal.tsum_le_tsum fun _ => referencePlanar_tsum_liminf_le _
      _ ≤ liminf (fun M => ∑' r, ∑' f, q r * T M f (r+1)) atTop :=
        referencePlanar_tsum_liminf_le _
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        refine (Eventually.of_forall fun M => ?_).frequently
        simpa only [ENNReal.tsum_mul_left, T, q] using hmass w w.property L hL hside t M u hu

/-- Pairing the pinned one-source limit with the restored spatial test gives
the cutoff limit of the actual uncalibrated order in the native chart. -/
theorem nativeUVRawOrder_tendsto_of_pinnedLimits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hSide : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (hTop : ∀ (M : ℕ) n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : ℤˣ) (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ)
    (ha : ∀ p ∉ S, a p = 0) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let P := packet7C3Parameters D
    let hT := mul_pos hs hL
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let J : Fin 1 → ReferenceUVSquareTorus T → ℂ := fun _ => packet7C3WardSpatialProfile T S a
    ∀ (U : (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 1) → ℝ × ℝ) ℂ),
      (∀ β, IsFiniteMeasure (U β).variation) →
      (∀ β, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β)
        (nativeUVC3TopCoefficient T s hT hs top 0 M r χ β (.inr 0))) atTop (𝓝 0)) →
      Tendsto (fun M : ℕ => nativeUVRawOrder D g L ((M : ℤ)+k+1) r (fun _ : Fin 1 => w)
        (fun _ => a) u) atTop
        (𝓝 (((g / (P.discriminant : ℂ))^r *
          ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2))) *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β)])) := by
  intro c s T P hT χ d J U hU hLim
  obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := Hpot T hT hSide
  let v := nativeUVTorusPotential T s hT hs
  let F β := packet7C3WardRetainedTest c L T d u β J
  let B := ContinuousLinearMap.mul ℝ ℂ
  let j : Fin u.card ⊕ Fin 1 := .inr 0
  let W (β : Fin u.card → Bool × Bool) (M : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M r χ β j
  let labelsNonempty : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
  have hAll (β : Fin u.card → Bool × Bool) :
      Tendsto (fun M : ℕ => ∫ᵛ y, F β y ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M χ β j])
        atTop (𝓝 (∫ᵛ y, F β y ∂[B; referenceUV_restoreCoefficient T (U β)])) := by
    have finiteInput := hU β
    have hfin (M : ℕ) : IsFiniteMeasure (W β M).variation :=
      topCoefficient_finiteVariation (r := r) T hT s hs hv.continuous top 0 M χ β j
    obtain ⟨hm, A, hA⟩ := packet7C3WardRetainedTest_measurable_bounded
      c L T d u β J (fun _ => packet7C3WardSpatialProfile_continuous T S a)
    let test (y : (Fin u.card ⊕ Fin 1) → ℝ × ℝ) := ∫ z : ReferenceUVSquareTorus T,
      F β (referenceUV_restoreLift T (z,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (z,y))
    obtain ⟨htm, htb⟩ := c3RestoredTest_measurable_bounded T (F β) hm A hA
    have hp := pair_tendsto_of_variation (U β) (fun M => W β M) hfin (hLim β) test htm _ htb
    rw [referenceUV_restoreCoefficient_complexPair T _ (F β) hm A hA]
    refine hp.congr fun M => ?_
    have finiteCutoff := hfin M
    have h := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
      T hT s hs hv.continuous top 0 M χ β j
    simp only [Nat.cast_zero] at h
    rw [h, referenceUV_restoreCoefficient_complexPair T _ (F β) hm A hA]
  refine ((tendsto_finsetSum Finset.univ fun β _ => hAll β).const_mul
    ((g / (P.discriminant : ℂ))^r * ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)))).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have h := nativeUVRawOrder_eq_restoredPairings (r := r) D g L hL k hs hk top M hM
    (hTop M) (fun _ : Fin 1 => w) (fun _ => S) (fun _ => a) (fun _ => ha) u j hv.continuous hv.even
  simpa only [Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, mul_one] using h.symm

end TiltedIsing.Impl.Reference.Packet7R1
