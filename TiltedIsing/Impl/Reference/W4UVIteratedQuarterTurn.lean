-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UVLimitQuarterTurn
import TiltedIsing.Impl.Reference.NativeUVInputC3UniformVolumeLimit
import Mathlib.Tactic

/-! # Quarter-turn of the iterated UV and volume limit at fixed order -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The fixed-period geometric cutoff estimates and volume limit identify
the supplied coefficient with a limit of the actual plane cutoff coefficients.
Its quarter-turn therefore uses the same source and retained labels. -/
theorem nativeUVC3TopPlaneLimit_quarterTurn_of_iteratedLimits {r q f : ℕ}
    [Nonempty (Fin (r + q))]
    (t : NativeUVC3TopDilation) (w : ℝ) (hw : 0 < w)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (U : Ici (1 : ℝ) → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hU : Tendsto (fun L => (U L).etvDist μ) atTop (𝓝 0)) :
    let W (L : Ici (1 : ℝ)) (M : ℕ) :=
      let hL := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      nativeUVC3TopCoefficient L w hL hw t 0 M r χ α j
    (∀ L M, (W L M).etvDist (U L) ≤ A * (3/4 : ℝ≥0∞)^M) →
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := (∏ i, c (χ i)) / (∏ i, if (α i).2 then c (α i).1 else 1)
    a • μ.map (fun x i => (-(x i).2, (x i).1)) = μ := by
  intro W hUV c a
  let θ : ℝ≥0∞ := 3/4
  let P (M : ℕ) := nativeUVC3TopPlaneCoefficient (r := r) t w 0 M χ α j
  have hθ : θ < 1 := by
    have ht : θ ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    apply (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mp
    norm_num [θ, ENNReal.toReal_div]
  have hperiod (N : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ _ : Unit, (P N).etvDist (W L N) ≤ ε := by
    obtain ⟨L₀, H⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r) hw le_rfl
      t 0 N (Nat.zero_le _) χ α j ε hε
    let lo : Ici (1 : ℝ) := ⟨max 1 L₀, le_max_left _ _⟩
    filter_upwards [eventually_ge_atTop lo] with L hL
    intro _
    letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
    exact (H L (zero_lt_one.trans_le L.property)
      ((le_max_right _ _).trans hL) w ⟨le_rfl, le_rfl⟩).le
  obtain ⟨V, hP, hV⟩ := uniform_volume_limit_of_geometric
    (fun _ : Unit => W) (fun _ => U) (fun _ => P) A θ hA hθ (fun _ => hUV) hperiod
  have hV' : Tendsto (fun L => (U L).etvDist (V ())) atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε => (hV ε hε).mono fun _ h => h ()
  have hEq : V () = μ := by
    apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
    have ht := hV'.add hU
    rw [zero_add] at ht
    refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun L => ?_)) bot_le
    rw [VectorMeasure.etvDist_comm (U L) (V ())]
    exact VectorMeasure.etvDist_triangle (V ()) (U L) μ
  have hB : (2 * A) * (1 - θ)⁻¹ ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hA)
    rw [← ENNReal.tsum_geometric]
    exact (tsum_geometric_lt_top.mpr hθ).ne
  have hrate := ENNReal.Tendsto.const_mul (a := (2 * A) * (1 - θ)⁻¹)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hB)
  rw [mul_zero] at hrate
  have hcut : Tendsto (fun M => (P M).etvDist (V ())) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate (fun _ => bot_le) (hP ())
  rw [hEq] at hcut
  exact nativeUVC3TopPlaneLimit_quarterTurn_of_totalVariation t w hw 0 χ α j μ hcut

end TiltedIsing.Impl.Reference.Packet7R1
