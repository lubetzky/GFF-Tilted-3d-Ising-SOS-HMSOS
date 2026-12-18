-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedRepresentation
public import TiltedIsing.Impl.RG.WardRootedUnaryReadout
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A fixed outgoing coordinate has a finite readout cost for every
rooted word at a fixed period and shell. The constant is independent of
the number of retained source slots. -/
theorem rootedJetCoord_bound (D : AdaptedInfraredCutoffData) (L κ ρ R : ℝ)
    [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (w : RootedWardWord),
      ‖(basis _).coord u (rootedJetWord D L w.colors w.directions w.coefficient)‖ₑ ≤
        B * rootedJetMass ((packet7InitialRadius D / 2) * L) κ ρ R
          w.directions w.coefficient := by
  classical
  let c := packet7InitialRadius D
  let T := c/2*L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let Short := {l : List (Fin 2) // l.length ≤ 2}
  letI : Finite Short := List.finite_length_le (Fin 2) 2
  letI : Fintype Short := Fintype.ofFinite Short
  let Labels := (Fin u.card → Bool × Bool) × (Fin u.card → Short)
  let dirs (p : Labels) : Fin u.card → List (Fin 2) := fun i => (p.2 i).val
  let read := (basis (irDim c L)).coord u
  let test (p : Labels) := nativeOrdinaryLabelledRetainedRead c L T a read p.1
    (fun i => (dirs p i).map ![(1,0),(0,1)])
  choose b hb using fun p : Labels =>
    (nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read p.1
      (fun i => (dirs p i).map ![(1,0),(0,1)])).2
  let E (p : Labels) : ℝ := (ρ * Real.sqrt R)^u.card * R^(ordinaryJetOrder (dirs p))
  have hE (p : Labels) : 0 < E p := by dsimp only [E]; positivity
  let H : ℝ := ∑ p : Labels, max 0 (b p) / E p
  have hH : 0 ≤ H := Finset.sum_nonneg fun p _ => div_nonneg (le_max_left _ _) (hE p).le
  refine ⟨ENNReal.ofReal H, ENNReal.ofReal_lt_top, ?_⟩
  rintro ⟨f,m,hf,he,hm,β,ds,hds,U,hU⟩
  change ‖read (rootedJetWord D L β ds U)‖ₑ ≤ _
  by_cases hDegree : u.card = f
  · subst f
    let p : Labels := (β, fun i => ⟨ds i, hds i⟩)
    let F (y : Slots u.card m) := test p (y ∘ Sum.inl)
    have hB (y : Slots u.card m) : ‖F y‖ₑ ≤ ENNReal.ofReal H * ENNReal.ofReal (E p) := by
      rw [← ENNReal.ofReal_mul hH, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (hb p (y ∘ Sum.inl)).trans ((le_max_right (0 : ℝ) (b p)).trans
        ((div_le_iff₀ (hE p)).mp ?_))
      exact Finset.single_le_sum (fun l _ => div_nonneg (le_max_left _ _) (hE l).le)
        (Finset.mem_univ p)
    letI : Nonempty (Fin u.card ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
    have hWeight : U.variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • y i) ∂U.variation := by
      simpa only [lintegral_one] using lintegral_mono (μ := U.variation)
        (fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun i => R • y i))
    rw [coord_rootedJetWord]
    dsimp only
    change ‖∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; U]‖ₑ ≤ _
    have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
      (μ := U) (B := ContinuousLinearMap.mul ℝ ℂ) (f := F) (Filter.Eventually.of_forall hB)
    simp only [ContinuousLinearMap.opENorm_mul, mul_one] at hInt
    exact hInt.trans ((mul_le_mul' le_rfl hWeight).trans_eq (mul_assoc _ _ _))
  · rw [coord_rootedJetWord_eq_zero_of_degree_ne D L β ds U u hDegree, enorm_zero]
    exact zero_le

/-- Finite rooted engineering mass gives absolute summability of its
exterior coordinate readouts at a fixed period. -/
theorem rootedJetCoord_summable_of_mass (D : AdaptedInfraredCutoffData) (L κ ρ R : ℝ)
    [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) {I : Type*}
    (w : I → RootedWardWord)
    (hMass : (∑' i, rootedJetMass ((packet7InitialRadius D / 2) * L) κ ρ R
      (w i).directions (w i).coefficient) < ⊤) :
    Summable fun i => ‖(basis _).coord u (rootedJetWord D L
      (w i).colors (w i).directions (w i).coefficient)‖ := by
  obtain ⟨B, hB, h⟩ := rootedJetCoord_bound D L κ ρ R hκ hρ hR u
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have hTotal := ENNReal.tsum_le_tsum fun i => h (w i)
  rw [ENNReal.tsum_mul_left] at hTotal
  exact (hTotal.trans_lt (ENNReal.mul_lt_top hB hMass)).ne

end TiltedIsing.Impl.RG.Weak51.WardMerger
