-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Variation and pinning of the Route B UV series -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- Extract the variation convergence of every coefficient series from
the joint weighted bound on the UV endpoint. -/
theorem routeBReferenceOrders_finite_of_jointMass
    (V : RouteBReferenceOrders) {a b κ γ C : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hMass : (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * b^m) *
      ∑' r : ℕ, ENNReal.ofReal (γ^r) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
          (fun χ α => V f m hf χ α r) else 0)) ≤ ENNReal.ofReal C)
    (u : ℂ) (hu : ‖u‖ ≤ γ) :
    ∀ f m hf χ α, (∑' r, (u^r • V f m hf χ α r).variation Set.univ) ≠ ⊤ := by
  classical
  intro f m hf χ α
  let J (f m r : ℕ) := if hf : 2 ≤ f then
    nativeUVFamilyMass (referencePlanar_steinerWeight κ) (fun χ α => V f m hf χ α r) else 0
  let row := ∑' r : ℕ, ENNReal.ofReal (γ^r) * J f m r
  let price := ENNReal.ofReal (a^f * b^m)
  have hp : price ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hm : price * row ≤ ENNReal.ofReal C := calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (a^f * b^k) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * J f k r := ENNReal.le_tsum m
    _ ≤ ∑' d : ℕ, ∑' k : ℕ, ENNReal.ofReal (a^d * b^k) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * J d k r :=
      ENNReal.le_tsum (f := fun d => ∑' k : ℕ, ENNReal.ofReal (a^d * b^k) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * J d k r) f
    _ ≤ _ := hMass
  have hr : row ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top hp] at hm
    exact ENNReal.ofReal_ne_top (top_unique hm)
  apply ne_top_of_le_ne_top hr
  apply ENNReal.tsum_le_tsum
  intro r
  rw [VectorMeasure.variation_smul, Measure.smul_apply]
  change ‖u^r‖ₑ * (V f m hf χ α r).variation Set.univ ≤ _
  rw [← ofReal_norm, norm_pow]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) hu _)) ?_
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
  let W (χ : Fin m → Bool) (α : Fin f → Bool × Bool) :=
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f m hf χ α r).variation
  calc
    _ = ∫⁻ _x, 1 ∂(V f m hf χ α r).variation := by simp
    _ ≤ W χ α := lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ x
    _ ≤ ∑ β, W χ β := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ α)
    _ ≤ ∑ χ', ∑ β, W χ' β := Finset.single_le_sum (f := fun χ' => ∑ β, W χ' β)
      (fun _ _ => bot_le) (Finset.mem_univ χ)
    _ = J f m r := by simp only [J, dite_eq_left hf, nativeUVFamilyMass, W]

/-- The summed UV coefficient is finite and has the same first-field pin
as its individual orders. -/
theorem routeBReferenceUVMeasure_finite_and_pinned (G : AdaptedInfraredCutoffData) (g : ℝ)
    (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (hfin)
    (hp : ∀ r, ∀ᵐ x ∂(V f m hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0) :
    let W := routeBReferenceUVMeasure G g V f m hf χ α hfin
    IsFiniteMeasure W.variation ∧ ∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0 := by
  intro W
  refine ⟨⟨?_⟩, ?_⟩
  · exact ((referenceUV_sumCoefficients_variation_le _ hfin) Set.univ).trans_lt
      (by rwa [Measure.sum_apply _ MeasurableSet.univ, lt_top_iff_ne_top])
  · exact referenceTorus_sumCoefficients_ae _ _ hfin _ hp

end TiltedIsing.Impl.RG.Packet3
