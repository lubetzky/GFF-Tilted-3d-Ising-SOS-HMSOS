-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmSection

/-! # Gibbs weights on the horizontal-face section
§6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- The actual joint diagonal Gibbs weight, independent of its common lift,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalPalmJointWeight (β : ℝ) {n Θ₁ Θ₂ : ℕ+} :
    PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → ℝ :=
  Quotient.lift (physicalHmsosHeightClassWeight β n Θ₁ Θ₂) (by
    intro H K h
    obtain ⟨k,hk⟩ := h
    unfold physicalHmsosHeightClassWeight
    rw [hk,physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2])

/-- Evaluating the diagonal weight at any representative gives its actual
Boltzmann weight (§6.2.3 [`sec:hmsos-rooting`]). -/
@[simp] theorem physicalPalmJointWeight_mk (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    physicalPalmJointWeight β (Quotient.mk _ H) =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H := rfl

/-- The diagonal law is summable and has the same normalizer as the disjoint
union of complete fibers, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalPalmJointWeight_sum (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalPalmJointWeight β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) ∧
    (∑' q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂, physicalPalmJointWeight β q) =
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
  obtain ⟨e,he,_,_,_⟩ := (rooting_volume_charge_and_bijection n Θ₁ Θ₂).2.2.2.1
  have hw (q) : physicalPalmJointWeight β q =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ (e q).2.1 := by
    exact (congrArg (physicalPalmJointWeight β) (he q)).symm
  refine ⟨?_,?_⟩
  · exact ((physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.1.comp_injective e.injective).congr
      (fun q => (hw q).symm)
  · simp_rw [hw]
    exact e.tsum_eq (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1)

/-- The exact normalized diagonal expectation restricted to the horizontal-face
cylinder event, eq. (6.12) [`eq:physical-palm-probability`]. `F` is evaluated only on that event's
unique common lift, so no artificial off-event lift is introduced. -/
def physicalPalmRestrictedExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (F : PhysicalPalmSection n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' q : {q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ // physicalPalmEvent q},
    physicalPalmJointWeight β q.1 * F ((physicalPalmEventEquiv n Θ₁ Θ₂).symm q)) /
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂

/-- Probability of `A₃(o)` in the joint diagonal law, eq. (6.12) [`eq:physical-palm-probability`]. -/
def physicalPalmProbability (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  physicalPalmRestrictedExpectation β (fun _ : PhysicalPalmSection n Θ₁ Θ₂ => 1)

/-- The horizontal-face event carries exactly the physical rooted weighted sum,
§6.2.3 [`sec:hmsos-rooting`]. This uses the common-strip identity rather than assuming
horizontal translation orbits all have equal size. -/
theorem physicalPalmRestrictedExpectation_eq (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (F : PhysicalPalmSection n Θ₁ Θ₂ → ℝ) :
    physicalPalmRestrictedExpectation β F =
      (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
        physicalHmsosAtomWeight β n Θ₁ Θ₂ H * F (physicalPalmCommonRoot H)) /
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
  let e := (physicalPalmSectionEquiv n Θ₁ Θ₂).trans (physicalPalmEventEquiv n Θ₁ Θ₂)
  unfold physicalPalmRestrictedExpectation
  congr 1
  rw [← e.tsum_eq]
  apply tsum_congr
  intro H
  have hv : (e H).1 = Quotient.mk _ (physicalPalmCommonRoot H).1 := rfl
  have hr : (physicalPalmEventEquiv n Θ₁ Θ₂).symm (e H) = physicalPalmCommonRoot H :=
    (physicalPalmEventEquiv n Θ₁ Θ₂).symm_apply_apply _
  rw [hv,hr,physicalPalmJointWeight_mk,physicalPalmCommonRoot_weight]

/-- Exact positive Palm probability, eq. (6.12) [`eq:physical-palm-probability`]. -/
theorem physicalPalm_probability (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    physicalPalmProbability β n Θ₁ Θ₂ =
      (physicalHmsosVerticalVolumePeriod n : ℝ) /
        (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ) ∧
    0 < physicalPalmProbability β n Θ₁ Θ₂ := by
  have hp := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.2
  have hz := physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂
  have hd : physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ ≠ 0 := by
    intro he
    rw [he,mul_zero] at hp
    rw [hp] at hz
    exact (lt_irrefl 0) hz
  have hc : 0 < (physicalHmsosVerticalVolumePeriod n : ℝ) /
      (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ) := by
    dsimp [physicalHmsosVerticalVolumePeriod,physicalHmsosDiagonalVolumePeriod]
    positivity
  have he : physicalPalmProbability β n Θ₁ Θ₂ =
      (physicalHmsosVerticalVolumePeriod n : ℝ) /
        (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ) := by
    unfold physicalPalmProbability
    rw [physicalPalmRestrictedExpectation_eq]
    simp only [mul_one]
    change physicalHmsosAtomPartition β n Θ₁ Θ₂ / _ = _
    rw [hp,mul_div_cancel_right₀ _ hd]
  exact ⟨he,he ▸ hc⟩

end
end TiltedIsing.Impl.Transfer
