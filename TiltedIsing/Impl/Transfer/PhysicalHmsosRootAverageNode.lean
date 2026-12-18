-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalObservableQuotients

/-! # The uniform physical-root sampling identity
`prop:history-rooting#root-average`, §6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- Normalizing an already physically rooted height does nothing. -/
@[simp] theorem physicalHmsosRootOfHeight_root {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    physicalHmsosRootOfHeight ⟨H.1,H.2.1⟩ = H := by
  apply Subtype.ext
  funext x
  change H.1 x - H.1 0 = H.1 x
  have hz : H.1 0 = 0 := H.2.2
  omega

/-- The complete-fiber/root sampling expectation, before the optional
sector-then-fiber disintegration, §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosDiagonalRootExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' p : RootingVolumeExactPreimageSum n Θ₁ Θ₂,
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 *
      physicalHmsosRootAverage f (physicalHmsosRootOfHeight p.2.1)) /
    physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂

/-- The normalized physical Gibbs expectation, §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' H, physicalHmsosAtomWeight β n Θ₁ Θ₂ H * f H) /
    physicalHmsosAtomPartition β n Θ₁ Θ₂

/-- The source root-average statement: the average is invariant under every
lift translation, both quotients give the same bounded-observable expectation,
and the physical Gibbs law is stationary (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsos_root_average (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    (∀ (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
      (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
      physicalHmsosRootAverage f (physicalHmsosRootOfHeight
        ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) =
      physicalHmsosRootAverage f (physicalHmsosRootOfHeight H)) ∧
    (∀ f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ,
      (∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) →
      Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
        physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 *
          physicalHmsosRootAverage f (physicalHmsosRootOfHeight p.2.1)) ∧
      physicalHmsosDiagonalRootExpectation β f = physicalHmsosExpectation β f) ∧
    (∀ (z : ℤ × ℤ) (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ),
      physicalHmsosExpectation β (fun H => f (physicalHmsosReroot z H)) =
        physicalHmsosExpectation β f) := by
  refine ⟨fun f H v => physicalHmsosRootAverage_translate f H v,?_,?_⟩
  · intro f hf
    let G := fun H : PhysicalHmsosHeightClass n Θ₁ Θ₂ =>
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H *
        physicalHmsosRootAverage f (physicalHmsosRootOfHeight H)
    have hG : ∀ H v, G ⟨physicalHmsosTranslate v H.1,
        physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩ = G H := by
      intro H v
      dsimp [G]
      rw [physicalHmsosRootAverage_translate]
      unfold physicalHmsosHeightClassWeight
      rw [physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2 v]
    have hsV : Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ => G ⟨H.1,H.2.1⟩) := by
      simpa only [G,physicalHmsosRootOfHeight_root,physicalHmsosAtomWeight,physicalHmsosHeightClassWeight] using
        physicalHmsosRootObservable_summable β hβ (physicalHmsosRootAverage f)
          (physicalHmsosRootAverage_bounded f hf)
    obtain ⟨B,hB⟩ := physicalHmsosRootAverage_bounded f hf
    have hsD : Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ => G p.2.1) := by
      apply (((physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.1).mul_right B).of_norm_bounded
      intro p
      dsimp [G]
      unfold physicalHmsosHeightClassWeight
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hB _) (Real.exp_pos _).le
    have hratio := physicalHmsosObservable_quotientRatio_of_invariant β hβ n Θ₁ Θ₂
      G hG hsV hsD
    have havg := physicalHmsosRootAverage_expectation β hβ f hf
    have hpart := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.2
    have hc : (physicalHmsosVerticalVolumePeriod n : ℝ) /
        (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ) ≠ 0 := by
      dsimp [physicalHmsosVerticalVolumePeriod,physicalHmsosDiagonalVolumePeriod]
      positivity
    refine ⟨hsD,?_⟩
    dsimp [physicalHmsosDiagonalRootExpectation,physicalHmsosExpectation]
    rw [hpart,← havg]
    have hratio' : (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
        physicalHmsosAtomWeight β n Θ₁ Θ₂ H * physicalHmsosRootAverage f H) =
        ((physicalHmsosVerticalVolumePeriod n : ℝ) /
          (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ)) *
        ∑' p : RootingVolumeExactPreimageSum n Θ₁ Θ₂, G p.2.1 := by
      simpa only [G,physicalHmsosRootOfHeight_root,physicalHmsosAtomWeight,physicalHmsosHeightClassWeight] using hratio
    rw [hratio',mul_div_mul_left _ _ hc]
  · intro z f
    unfold physicalHmsosExpectation
    rw [physicalHmsosRootExpectation_stationary]

/-! ## Statement — `prop:history-rooting#root-average`

Lean statement, verbatim:
```lean
theorem physicalHmsos_root_average (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    (∀ (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
      (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
      physicalHmsosRootAverage f (physicalHmsosRootOfHeight
        ⟨physicalHmsosTranslate v H.1,physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) =
      physicalHmsosRootAverage f (physicalHmsosRootOfHeight H)) ∧
    (∀ f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ,
      (∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) →
      Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
        physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 *
          physicalHmsosRootAverage f (physicalHmsosRootOfHeight p.2.1)) ∧
      physicalHmsosDiagonalRootExpectation β f = physicalHmsosExpectation β f) ∧
    (∀ (z : ℤ × ℤ) (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ),
      physicalHmsosExpectation β (fun H => f (physicalHmsosReroot z H)) =
        physicalHmsosExpectation β f)
```
- Positive inverse temperature: `β`, `hβ : 0 < β`.
- Integer winding sector: `n Θ₁ Θ₂ : ℕ+`.
- Every bounded physical observable: `∀ f` and the norm-bound premise in the second conjunct.
- Average over all `n²` roots: `physicalHmsosRootAverage`, defined over `Fin n × Fin n`.
- Periodicity and translation invariance, including lift independence: the first conjunct quantifies over every `v : ℤ³`.
- Equality of physical and diagonal sampling expectations: the second conjunct's equality.
- Actual absolute convergence of the observable series: the second conjunct's `Summable` clause.
- Energy-preserving physical stationarity: the third conjunct, for every base shift `z`.
- No auxiliary hypothesis or rationality restriction is present.
-/

end
end TiltedIsing.Impl.Transfer
