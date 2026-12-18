-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceKineticActivity
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget

/-! # The ordinary input reserve at the Route B plane seed -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The prepared ordinary slice is paid by the larger field price and
the separate quadratic kinetic correction. -/
theorem packet9RouteBReferencePrepared_ordinaryDegreeSum_le_of_ratio
    (D : AdaptedInfraredCutoffData) (g : ℝ) (v : SelectedPlaneWords)
    (M j : ℕ) (κ A : ℝ) (hA : 0 ≤ A) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) :
    (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
      boundedSourceInputActivity M κ A 1 j (prepared D g j v) ⟨f,0,z⟩) ≤
      (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
        boundedSourceInputActivity M κ (2*A) 1 j v ⟨f,0,z⟩) +
      ENNReal.ofReal (8 * A^2 * ‖nativeStepRatio D g j‖) := by
  let R := ((2 : ℝ)^j)⁻¹
  let F (f : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3)) :=
    boundedSourceInputActivity M κ A 1 j (prepared D g j v) ⟨f,0,z⟩
  let G (f : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3)) :=
    boundedSourceInputActivity M κ (2*A) 1 j v ⟨f,0,z⟩
  let K (z : (Fin 2 → SelectedPlaneLeg) × (Fin 0 → Fin 3)) :=
    boundedSourceInputActivity M κ A 1 j (selectedP180KineticSubtraction D g j) ⟨2,0,z⟩
  let B := ∑' z, K z
  have h2 (z : (Fin 2 → SelectedPlaneLeg) × (Fin 0 → Fin 3)) : F 2 z ≤ G 2 z + K z := by
    let w : Pos 2 0 → ℝ≥0∞ := fun x => referencePlanar_steinerWeight κ (R • x)
    let V := (1 + nativeStepRatio D g j)⁻¹ ^ (2 / 2) • v 2 0 z.1 z.2
    let μ := selectedP180KineticSubtraction D g j 2 0 z.1 z.2
    let a := ENNReal.ofReal ((A * Real.sqrt R)^2 *
      R^((∑ i, (selectedPlaneDirections (z.1 i)).length) + 0) / R^2)
    have hPrep : prepared D g j v 2 0 z.1 z.2 = V + μ := by
      simp [prepared, selectedP180KineticSubtraction, μ, V, sub_eq_add_neg]
    have hF : F 2 z = a * ∫⁻ x, w x ∂(V + μ).variation := by
      simp only [F, a, w, R, boundedSourceInputActivity, even_two, Nat.ofNat_pos, zero_le,
        and_self, ite_true, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, hPrep]
    have hK : K z = a * ∫⁻ x, w x ∂μ.variation := by
      simp only [K, a, w, R, μ, boundedSourceInputActivity, even_two, Nat.ofNat_pos, zero_le,
        and_self, ite_true, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    have hG : a * (∫⁻ x, w x ∂V.variation) ≤ G 2 z := by
      simpa [a, w, V, G, R, boundedSourceInputActivity] using
        packet9RouteBReferenceFieldDivision_activity_le_of_ratio D g v M j κ A 1 hA
          zero_le_one hz z
    rw [hF, hK]
    refine (mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_add_le le_rfl)).trans ?_
    rw [lintegral_add_measure, mul_add]
    exact add_le_add_left hG _
  have hDegree (f : ℕ) : (∑' z, F f z) ≤ (∑' z, G f z) + if f = 2 then B else 0 := by
    by_cases hf : f = 2
    · subst f
      rw [ite_eq_left rfl, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum h2
    · rw [ite_eq_right hf, add_zero]
      exact ENNReal.tsum_le_tsum (packet9RouteBReferencePrepared_activity_le_of_ratio
        D g v M j κ A 1 hA zero_le_one hz (Or.inl hf))
  refine (ENNReal.tsum_le_tsum hDegree).trans ?_
  rw [ENNReal.tsum_add, tsum_eq_single 2 (fun f hf => ite_eq_right hf), ite_eq_left rfl]
  exact add_le_add_right (packet9RouteBReferenceKinetic_activity_le_of_ratio D g κ A M j hz) _

/-- The ordinary prepared seed inherits linear coupling control from
the pinned UV endpoint and the initial kinetic ratio. -/
theorem packet9RouteBReferencePreparedSeed_ordinary_le_of_pinnedUV
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ κ > 0, ∀ A : ℝ, 0 < A → ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (M : ℕ),
        V.PinnedViaUV D →
        ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
        ‖nativeStepRatio D g 0‖ ≤ 1/2 →
        (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
          boundedSourceInputActivity M κ A 1 0
            (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)) ⟨f,0,z⟩) ≤
          ENNReal.ofReal (C * ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ +
            8 * A^2 * ‖nativeStepRatio D g 0‖) := by
  obtain ⟨κ,hκ,hUV⟩ := routeBReferenceOrders_ordinaryMass_linear_of_compactUV K hK hpos
  refine ⟨κ,hκ,?_⟩
  intro A hA
  obtain ⟨γ,hγ,C,hC,hMass⟩ := hUV (2*A) (by positivity)
  refine ⟨γ,hγ,C,hC,?_⟩
  intro D hD g c V hfin M hPin hg hz
  let q (t : Fin 3) (b : Bool) :=
    ‖packet9ChiralityTransport D c t b /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if b then 1 else -1))‖
  let L := ∑ t, ∑ b, q t b
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hq (t : Fin 3) (b : Bool) : q t b ≤ L :=
    calc
      _ ≤ ∑ x, q t x := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      _ ≤ L := Finset.single_le_sum (f := fun t => ∑ b, q t b)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ t)
  have hSeed := packet9RouteBReferencePlaneSeed_degreeSum_le D g c V hfin κ (2*A) M 0 hL
    (by positivity) hq (hMass D hD V hPin (norm_nonneg _) hg)
  rw [pow_zero, one_mul] at hSeed
  refine (packet9RouteBReferencePrepared_ordinaryDegreeSum_le_of_ratio D g _ M 0 κ A hA.le hz).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_left hSeed _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
