-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
public import TiltedIsing.Impl.Reference.UVSourceBudget
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

/-! # Uniform plane mass of the source-pinned marked UV rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The diagonal finite-period limits of all marked UV orders retain the
uniform source-pinned joint plane-mass bound with an exponential price
in the field degree. -/
theorem markedUVOrders_jointPlaneMass_degreePriced_on_compact
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (a : ℝ) (ha : 1 ≤ a) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
      ∀ u : ℂ, ‖u‖ ≤ d →
        (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
                (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) ≤ ENNReal.ofReal (C * ‖u‖) := by
  let s := packet7InitialRadius G / 2
  let K := Set.Icc s s
  have hs : 0 < s := by
    dsimp [s]
    exact half_pos (packet7InitialRadius_pos G)
  have hKpos : K ⊆ Ioi 0 := fun _ hx => hs.trans_le hx.1
  obtain ⟨κ₀, d, C, hκ₀, hd, hC, hMass⟩ :=
    nativeC3SourcePinnedMass_positive_on_compact K isCompact_Icc hKpos a (by linarith)
  let κ := κ₀
  refine ⟨κ, d, C, hκ₀, hd, hC, ?_⟩
  intro u hu
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let T (k : ℕ) := referencePlanar_side k
  letI instTpos (k : ℕ) : Fact (0 < T k) := by
    refine ⟨?_⟩
    simpa [T] using referencePlanar_side_pos k
  let FiniteMass (k r f : ℕ) : ℝ≥0∞ :=
    nativeC3SourcePinnedMass (T k) s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos G) top k κ a (r+1) f
  have hFiniteMass_condition (k r f : ℕ) :
      (if hf : 2 ≤ f ∧ Even f then FiniteMass k r f else 0) = FiniteMass k r f := by
    by_cases hf : 2 ≤ f ∧ Even f <;>
      simp [hf, FiniteMass, nativeC3SourcePinnedMass]
  have hplane (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
      (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
        (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => ∫⁻ x, nativeUVWeight κ
          (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1)
              (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop := by
    have hlim := markedUVPositionSeed_finitePeriodCoordinate_tendsto
      G w f hf.1 β r
    letI : Nonempty (Fin f ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have h := nativeUVC3_planeSteinerMass_le_liminf (κ/2)
      (by positivity) (fun k => nativeUVC3TopCoefficient (T k) s
        (referencePlanar_side_pos k) (packet7C3PositionScale_pos G) top 0 k
        (r+1) (fun _ : Fin 1 => decide (w = 1)) β (.inr 0))
      (markedUVOrders G w f hf.1 β (r+1)) hlim
    simpa only [T, mul_div_cancel₀ κ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hrow (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
      (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
        (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => FiniteMass k r f) atTop := by
    refine le_trans (hplane r f hf β) ?_
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    dsimp only [FiniteMass]
    rw [nativeC3SourcePinnedMass, if_pos hf]
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    have hpricef : 1 ≤ ENNReal.ofReal (a^f) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ha)
    calc
      _ ≤ ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1) χ α (.inr 0)).variation :=
        Finset.single_le_sum (f := fun α : Fin f → Bool × Bool =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1) χ α (.inr 0)).variation)
          (fun _ _ => zero_le) (Finset.mem_univ β)
      _ ≤ ∑ χ' : Fin 1 → Bool, ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1) χ' α (.inr 0)).variation :=
        Finset.single_le_sum (f := fun χ' : Fin 1 → Bool =>
          ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
              (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                (packet7C3PositionScale_pos G) top 0 k (r+1) χ' α (.inr 0)).variation)
          (fun χ' _ => Finset.sum_nonneg fun _ _ => zero_le)
          (Finset.mem_univ χ)
      _ ≤ ENNReal.ofReal (a^f) *
          (∑ χ' : Fin 1 → Bool, ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
              (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                (packet7C3PositionScale_pos G) top 0 k (r+1) χ' α (.inr 0)).variation) :=
        le_mul_of_one_le_left' hpricef
  have hsumRow (r f : ℕ) (hf : 2 ≤ f ∧ Even f) :
      (∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
          (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => Finset.univ.sum fun β : Fin f → Bool × Bool =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1)
              (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop := by
    calc
      _ ≤ ∑ β : Fin f → Bool × Bool, liminf (fun k =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1)
              (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop := by
        exact Finset.sum_le_sum fun β _ => hplane r f hf β
      _ ≤ _ := referencePlanar_fintypeSum_liminf_le _
  have hterm (r f : ℕ) (hf : 2 ≤ f ∧ Even f) :
      ENNReal.ofReal (‖u‖^(r+1)) *
        (ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
            (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
      liminf (fun k => ENNReal.ofReal (‖u‖^(r+1)) * FiniteMass k r f) atTop := by
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    have hpricedRow : ENNReal.ofReal (a^f) *
        (∑ β : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
            (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => FiniteMass k r f) atTop := by
      calc
        _ ≤ ENNReal.ofReal (a^f) * liminf (fun k =>
            Finset.univ.sum fun β : Fin f → Bool × Bool =>
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
                (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                  (packet7C3PositionScale_pos G) top 0 k (r+1)
                  (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop :=
          mul_le_mul' le_rfl (hsumRow r f hf)
        _ = liminf (fun k => ENNReal.ofReal (a^f) *
            (Finset.univ.sum fun β : Fin f → Bool × Bool =>
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
                (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                  (packet7C3PositionScale_pos G) top 0 k (r+1)
                  (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation)) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
        _ ≤ liminf (fun k => FiniteMass k r f) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
            (by isBoundedDefault) (by isBoundedDefault)
          dsimp only [FiniteMass]
          rw [nativeC3SourcePinnedMass, if_pos hf]
          exact mul_le_mul' le_rfl (Finset.single_le_sum
            (f := fun χ' : Fin 1 → Bool => ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
                (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                  (packet7C3PositionScale_pos G) top 0 k (r+1) χ' β (.inr 0)).variation)
            (fun χ' _ => Finset.sum_nonneg fun _ _ => zero_le)
            (Finset.mem_univ (fun _ : Fin 1 => decide (w = 1))))
    exact hpricedRow
  have hbound : ∀ k, (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
        ∑' f : ℕ, FiniteMass k r f) ≤ ENNReal.ofReal (C * ‖u‖) := by
    intro k
    simpa only [FiniteMass, nativeC3SourcePinnedMass] using
      hMass s (by simp [K]) (T k) (referencePlanar_side_pos k) (by
        dsimp [T, referencePlanar_side]
        simpa using (add_le_add_right (Nat.cast_nonneg k) (1 : ℝ))
        ) top k u hu
  calc
    _ = ∑' r : ℕ, ∑' f : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
        (if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
              (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) := by simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' r : ℕ, ∑' f : ℕ, liminf (fun k =>
        ENNReal.ofReal (‖u‖^(r+1)) *
          (if hf : 2 ≤ f ∧ Even f then
            FiniteMass k r f
          else 0)) atTop := by
      refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
      by_cases hf : 2 ≤ f ∧ Even f
      · simpa only [dif_pos hf] using hterm r f hf
      · simp only [dif_neg hf, mul_zero]
        exact bot_le
    _ ≤ liminf (fun k => ∑' r : ℕ, ∑' f : ℕ,
        ENNReal.ofReal (‖u‖^(r+1)) *
          (if hf : 2 ≤ f ∧ Even f then FiniteMass k r f else 0)) atTop := by
      exact (ENNReal.tsum_le_tsum fun r => referencePlanar_tsum_liminf_le _).trans
        (referencePlanar_tsum_liminf_le _)
    _ ≤ ENNReal.ofReal (C * ‖u‖) := by
      refine liminf_le_of_frequently_le' (f := atTop)
        ((Eventually.of_forall fun k => ?_).frequently)
      simpa only [ENNReal.tsum_mul_left, hFiniteMass_condition] using hbound k

end TiltedIsing.Impl.Reference.Packet7R1
