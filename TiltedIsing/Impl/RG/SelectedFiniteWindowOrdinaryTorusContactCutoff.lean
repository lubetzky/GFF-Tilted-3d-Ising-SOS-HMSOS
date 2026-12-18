-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedPeriodContactLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Signed ordinary contact sums through the physical UV cutoff -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The same raw retained-cut price pays the ordered ordinary contact
on a guarded outgoing divisor. All constants here are at a fixed depth. -/
theorem ordinaryTorusContact_enorm_le_of_rawPrice
    {f : ℕ} {d : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 d)
    (T κ R a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (μ : VM f 0) (l : NativePositionLocalLabel 0)
    (C : ℝ≥0∞) (hC : max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ ≤ C) :
    let p := min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ μ l‖ₑ ≤
      ((C * (24 * (1 + 2 * ENNReal.ofReal (1/R))) * ENNReal.ofReal p⁻¹) * ENNReal.ofReal (R^2)) *
        nativeJetMass T κ a R R d μ := by
  intro p
  have h := nativePositionContactAmplitudeT_enorm_le_engineeringMass (m := 0)
    trim T κ R a hR hκ ha β ζ μ l
  refine h.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl) le_rfl).trans_eq ?_)
  let W := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation
  have hScale : ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder d)) =
      ENNReal.ofReal (R^2) * ENNReal.ofReal
        (a^f * (Real.sqrt R)^f * R^(ordinaryJetOrder d) / R^2) := by
    rw [← ENNReal.ofReal_mul (by positivity),mul_pow]
    congr 1
    rw [mul_div_left_comm, div_self (pow_ne_zero _ hR.ne'), mul_one]
  have hx : nativeJetMass T κ a R R d μ =
      ENNReal.ofReal (a^f * (Real.sqrt R)^f * R^(ordinaryJetOrder d) / R^2) * W := by
    simp only [nativeJetMass,add_zero,W]
    rfl
  rw [hScale,hx]
  dsimp only [W,p]
  ac_rfl

/-- A summable raw price and the individual fixed-period cut limits give
the actual signed aggregate contact limit at the moving outgoing ratio. -/
theorem ordinaryTorusContact_cutoff_tendsto_of_pricedCuts
    {I : Type*} {f : I → ℕ} {d : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) 0 (d i))
    (hf : ∀ i, 0 < f i) (β : ∀ i, Fin (f i) → Bool × Bool)
    (T κ R a : ℝ) (hT : 0 < T) (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a)
    (ζ : ℕ → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ atTop (𝓝 ζ₀)) (hζ₀ : ζ₀ ≠ 0)
    (u : ℕ → ∀ i, VM (f i) 0) (v : ∀ i, VM (f i) 0)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let G := nativePositionTrimGeometryT T R hR
    (∀ᶠ N : ℕ in atTop, ∀ i, nativeJetMass T κ a R R (d i) (u N i) ≤ e i) →
    (∀ i, Tendsto (fun N => VectorMeasure.etvDist (u N i) (v i)) atTop (𝓝 0)) →
    ∀ l : NativePositionLocalLabel 0,
      Tendsto (fun N => ∑' i, nativePositionContactAmplitude (trim i) G (β i) (ζ N) (u N i) l)
        atTop (𝓝 (∑' i, nativePositionContactAmplitude (trim i) G (β i) ζ₀ (v i) l)) := by
  classical
  intro G hRaw hLim l
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hGood (i : I) : ∀ᶠ N : ℕ in atTop, IsFiniteMeasure (u N i).variation :=
    hRaw.mono fun N hN => isFiniteMeasure_variation_of_nativeJetMass_lt_top
      T κ a R R hκ.le ha hR (hf i) (d i) (u N i) ((hN i).trans_lt ((ENNReal.le_tsum i).trans_lt he))
  have hV (i : I) : IsFiniteMeasure (v i).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR (hf i) (d i) (v i)
      ((nativeJetMass_limit_le_of_fixedTorus_etvDist (hf i) T κ a R (d i)
        (fun N => u N i) (v i) (e i) (hRaw.mono fun N hN => hN i) (hLim i)).trans_lt
          ((ENNReal.le_tsum i).trans_lt he))
  have hEach (i : I) :
      Tendsto (fun N => nativePositionContactAmplitude (trim i) G (β i) (ζ N) (u N i) l)
        atTop (𝓝 (nativePositionContactAmplitude (trim i) G (β i) ζ₀ (v i) l)) := by
    let u' (N : ℕ) := if IsFiniteMeasure (u N i).variation then u N i else v i
    letI : IsFiniteMeasure (v i).variation := hV i
    letI (N : ℕ) : IsFiniteMeasure (u' N).variation := by
      by_cases hN : IsFiniteMeasure (u N i).variation
      · simpa only [u',if_pos hN] using hN
      · simp only [u',if_neg hN]; infer_instance
    have hEq : ∀ᶠ N : ℕ in atTop, u N i = u' N :=
      (hGood i).mono fun _ hN => (ite_eq_left hN).symm
    have ht := nativePositionContactAmplitudeT_cutoff_tendsto_of_etvDist (trim i) (hf i) (β i) l
      T R κ hT hR hκ u' (v i) ((hLim i).congr'
        (hEq.mono fun _ hN => congrArg (fun μ => VectorMeasure.etvDist μ (v i)) hN)) ζ ζ₀ hζ hζ₀
    exact ht.congr' (hEq.mono fun N hN => congrArg
      (fun μ => nativePositionContactAmplitude (trim i) G (β i) (ζ N) μ l) hN.symm)
  let b := max 1 (‖ζ₀⁻¹‖+1)
  have hb : 1 ≤ b := le_max_left ..
  have hInv : ∀ᶠ N : ℕ in atTop, ‖(ζ N)⁻¹‖ ≤ b :=
    ((hζ.inv₀ hζ₀).norm.eventually_lt_const (lt_add_one _)).mono
      fun N hN => hN.le.trans (le_max_right ..)
  let p := min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R
  let C := (ENNReal.ofReal (b^2) * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
    ENNReal.ofReal p⁻¹) * ENNReal.ofReal (R^2)
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  have hBound : ∀ᶠ N : ℕ in atTop, ∀ i,
      ‖nativePositionContactAmplitude (trim i) G (β i) (ζ N) (u N i) l‖ ≤ (C*e i).toReal := by
    filter_upwards [hRaw,hInv] with N hN hInvN i
    have hB : max ‖(ζ N)⁻¹‖ₑ ‖(ζ N)⁻¹ ^ (2 : ℕ)‖ₑ ≤ ENNReal.ofReal (b^2) := by
      rw [← ofReal_norm,← ofReal_norm,norm_pow,max_le_iff]
      exact ⟨ENNReal.ofReal_le_ofReal (hInvN.trans (le_self_pow₀ hb (by decide))),
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hInvN 2)⟩
    have hPrice := (ordinaryTorusContact_enorm_le_of_rawPrice (trim i) T κ R a hR hκ ha
      (β i) (ζ N) (u N i) l _ hB).trans (mul_le_mul' le_rfl (hN i))
    simpa only [toReal_enorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne ((ENNReal.le_tsum i).trans_lt he).ne) hPrice
  apply tendsto_tsum_of_dominated_convergence _ hEach hBound
  exact ENNReal.summable_toReal (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top hC.ne he.ne)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
