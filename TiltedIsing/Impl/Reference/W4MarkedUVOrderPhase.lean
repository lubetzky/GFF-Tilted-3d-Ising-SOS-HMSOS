-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
public import TiltedIsing.Impl.Reference.W4UVIteratedQuarterTurn
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # Quarter-turn of the chosen marked UV orders -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The actual chosen marked coefficient inherits the character of the
finite-cutoff coefficients on the same Gaussian width and source pin. -/
theorem markedUVOrders_quarterTurn
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ) (hf : 2 ≤ f)
    (β : Fin f → Bool × Bool) (r : ℕ) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := c (decide (w = 1)) / (∏ i, if (β i).2 then c (β i).1 else 1)
    let μ := markedUVOrders G w f hf β r
    a • μ.map (fun x i => (-(x i).2, (x i).1)) = μ := by
  classical
  intro c a μ
  let s := packet7InitialRadius G / 2
  let K := Set.Icc s s
  let v : K := ⟨s, le_rfl, le_rfl⟩
  have hp : K ⊆ Set.Ioi 0 := fun _ hx => (packet7C3PositionScale_pos G).trans_le hx.1
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have hs : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let H := nativeUVC3Top_planeDiagonal_on_compact K isCompact_Icc hp ε he hs t
  let κ := H.choose
  let γ := H.choose_spec.2.choose
  have hκ : 0 < κ := H.choose_spec.1
  have hγ : 0 < γ := H.choose_spec.2.choose_spec.1
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  let h := H.choose_spec.2.choose_spec.2 f 1 hf χ β (.inr 0)
  let U := h.choose
  let V := h.choose_spec.choose
  let A := h.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec
  have hμ : μ = V v r := rfl
  let e := ENNReal.ofReal γ ^ r
  have he0 : e ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have het : e ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hA : e⁻¹ * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr he0) hspec.1
  have hV : Tendsto (fun L => (U v L r).etvDist μ) atTop (𝓝 0) := by
    rw [hμ]
    exact ENNReal.tendsto_nhds_zero.mpr fun δ hδ => (hspec.2.2.1 r δ hδ).mono fun L hL => hL v
  letI : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  have H := nativeUVC3TopPlaneLimit_quarterTurn_of_iteratedLimits (r := r) t s
    (packet7C3PositionScale_pos G) χ β (.inr 0) (fun L => U v L r) μ (e⁻¹ * A) hA hV
  have hp' := H (by
    intro L M
    let hL := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    let W := nativeUVC3TopCoefficient L s hL (packet7C3PositionScale_pos G) t 0 M r χ β (.inr 0)
    change W.etvDist (U v L r) ≤ _
    rw [VectorMeasure.etvDist_comm]
    have ht : e * (U v L r).etvDist W ≤ A * (3/4 : ℝ≥0∞)^M := by
      refine (mul_le_mul' le_rfl ?_).trans ((ENNReal.le_tsum r).trans (hspec.2.1 v L t M))
      change (U v L r - W).variation Set.univ ≤ _
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hh := mul_le_mul' (le_rfl (a := e⁻¹)) ht
    rwa [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul, ← mul_assoc] at hh)
  simpa only [Fin.prod_univ_one, χ, c, a] using hp'

end TiltedIsing.Impl.Reference.Packet7R1
