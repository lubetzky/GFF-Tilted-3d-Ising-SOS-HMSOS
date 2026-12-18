-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRootAverageInvariance

/-! # Observable common-strip counting
§6.2.3 [`sec:hmsos-rooting`]: finite, constant-sized orbit fibers count signed bounded
observables as well as nonnegative partition weights. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- Count a summable real observable along a map with exactly `m` points in
each fiber. This is the signed version of the common-strip count,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem finiteFiber_tsum {α Q : Type*} (q : α → Q) (m : ℕ)
    (hfiber : ∀ y, Nonempty ({x // q x = y} ≃ Fin m))
    (g : Q → ℝ) (hg : Summable g) :
    Summable (fun x => g (q x)) ∧
      (∑' x, g (q x)) = (m : ℝ) * ∑' y, g y := by
  let e : α ≃ Q × Fin m := (Equiv.sigmaFiberEquiv q).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun y => Classical.choice (hfiber y)))
  have hn : Summable (fun p : Q × Fin m => ‖g p.1‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simpa [tsum_fintype] using hg.norm.mul_left (m : ℝ)
  have hp : Summable (fun p : Q × Fin m => g p.1) := hn.of_norm
  have hs : Summable (fun x => g (q x)) := hp.comp_injective e.injective
  refine ⟨hs,?_⟩
  calc
    (∑' x, g (q x)) = ∑' p : Q × Fin m, g p.1 := by
      simpa [e,Equiv.sigmaEquivProdOfEquiv] using e.tsum_eq (fun p : Q × Fin m => g p.1)
    _ = ∑' y : Q, ∑' i : Fin m, g y := hp.tsum_prod' (fun _ => (hasSum_fintype _).summable)
    _ = (m : ℝ) * ∑' y, g y := by simp [tsum_fintype,tsum_mul_left]

/-- A bounded root average is bounded on the whole physical carrier,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosRootAverage_bounded {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    ∃ B : ℝ, ∀ H, ‖physicalHmsosRootAverage f H‖ ≤ B := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨((n : ℕ) : ℝ)⁻¹ ^ 2 * ((n : ℕ) : ℝ)^2 * B,?_⟩
  intro H
  unfold physicalHmsosRootAverage
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    ‖∑ z : Fin (n : ℕ) × Fin (n : ℕ), f (physicalHmsosReroot
        (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)‖ ≤
        ∑ z : Fin (n : ℕ) × Fin (n : ℕ), ‖f (physicalHmsosReroot
          (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)‖ := norm_sum_le _ _
    _ ≤ ∑ _z : Fin (n : ℕ) × Fin (n : ℕ), B := Finset.sum_le_sum (fun z _ => hB _)
    _ = ((n : ℕ) : ℝ)^2 * B := by simp [pow_two,Nat.cast_mul]

end
end TiltedIsing.Impl.Transfer
