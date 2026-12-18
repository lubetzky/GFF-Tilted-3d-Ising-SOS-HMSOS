-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeedActivity
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity

/-! # Source slices of the all-order Route B initial activity -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference

/-- At the initial scale, exactly the zero-jet field labels contribute
to the all-order seed activity. This includes the ordinary slice. -/
theorem packet9RouteBReferencePlaneSeed_slice_le
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (κ A : ℝ) (M f n : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hCharge : ∀ t b, ‖packet9ChiralityTransport D c t b /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if b then 1 else -1))‖ ≤ K) :
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ A 1 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
        ⟨f,n,z⟩) ≤
      ENNReal.ofReal (A^f * (3 * K)^n) *
        ∑' r, ENNReal.ofReal (‖(g : ℂ) / (packet7C3Parameters D).discriminant‖^r) *
          (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
            (fun χ α => V f n hf χ α r) else 0) := by
  classical
  by_cases hs : Even f ∧ 0 < f ∧ n ≤ M
  · have hf : 2 ≤ f := by obtain ⟨⟨u, hu⟩, hp, _⟩ := hs; omega
    let e (z : (Fin f → Bool × Bool) × (Fin n → Fin 3)) :
        (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3) :=
      (fun i => (z.1 i, JetMultiIndex.zero), z.2)
    have he : Function.Injective e := by
      intro p q h
      have hcol : (e p).2 = (e q).2 := congrArg Prod.snd h
      exact Prod.ext (funext fun i => congrArg (fun z => (z.1 i).1) h) hcol
    let w : Pos f n → ℝ≥0∞ := referencePlanar_steinerWeight κ
    let S := packet9RouteBReferencePlaneSeed D g c V hfin
    let F (z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3)) :=
      boundedSourceInputActivity M κ A 1 0 S ⟨f,n,z⟩
    change (∑' z, F z) ≤ _
    rw [tsum_eq_sum (s := Finset.univ.image e), Finset.sum_image (fun _ _ _ _ h => he h)]
    swap
    · intro z hz
      have hj : ¬ ∀ l, (z.1 l).2 = JetMultiIndex.zero := by
        intro h
        apply hz
        exact Finset.mem_image.mpr ⟨(fun i => (z.1 i).1, z.2), Finset.mem_univ _, by
          exact Prod.ext (funext fun i => Prod.ext rfl (h i).symm) rfl⟩
      simp [F, S, boundedSourceInputActivity,
        packet9RouteBReferencePlaneSeed_apply D g c V hfin hf hs.1, hj]
    have hEval (z : (Fin f → Bool × Bool) × (Fin n → Fin 3)) :
        F (e z) = ENNReal.ofReal (A^f / n.factorial) *
          ∫⁻ x, w x ∂(S f n (fun i => (z.1 i, JetMultiIndex.zero)) z.2).variation := by
      simp [F, e, w, boundedSourceInputActivity, hs]
    simp only [hEval, Fintype.sum_prod_type, ← Finset.mul_sum, dite_eq_left hf]
    refine (mul_le_mul' le_rfl (packet9RouteBReferencePlaneSeed_labelMass_le
      D g c V hfin hf hs.1 w hK hCharge)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (A^f / (n.factorial : ℝ)) * ((n.factorial : ℝ) * (3 * K)^n) =
        A^f * (3 * K)^n by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]]
    exact mul_le_mul' le_rfl (packet9RouteBReferenceUVMeasure_familyMass_le
      D g V f n hf w (hfin f n hf))
  · simp [boundedSourceInputActivity, hs]

/-- At any fixed source length, the UV coefficient budget at the field
price gives a finite sum of initial activities over all field degrees. -/
theorem packet9RouteBReferencePlaneSeed_degreeSum_le
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (κ A : ℝ) (M n : ℕ)
    {K C : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hCharge : ∀ t b, ‖packet9ChiralityTransport D c t b /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if b then 1 else -1))‖ ≤ K)
    (hUV : (∑' f, ENNReal.ofReal (A^f) *
      ∑' r, ENNReal.ofReal (‖(g : ℂ) / (packet7C3Parameters D).discriminant‖^r) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
          (fun χ α => V f n hf χ α r) else 0)) ≤ ENNReal.ofReal C) :
    (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ A 1 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
        ⟨f,n,z⟩) ≤ ENNReal.ofReal ((3 * K)^n * C) := by
  refine (ENNReal.tsum_le_tsum fun f => packet9RouteBReferencePlaneSeed_slice_le
    D g c V hfin κ A M f n hK hA hCharge).trans ?_
  simp only [ENNReal.ofReal_mul (pow_nonneg hA _)]
  simp_rw [mul_comm (ENNReal.ofReal (A^_)) (ENNReal.ofReal ((3 * K)^n)), mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl hUV

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
