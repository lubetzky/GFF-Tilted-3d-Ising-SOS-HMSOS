-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmWeights

/-! # Stationarity of the finite-volume diagonal HMSOS coupling

§6.3.1 [`sec:hmsos-reconstruction`]. The complete-fiber coupling is represented by the
actual height configuration modulo common diagonal translation. Its
reference is its deterministic first sorting; the full defect data are
retained in the original configuration. Common translations commute with
sorting and preserve the Boltzmann weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

private theorem diagonalStationarity_translate_comp (v w : ℤ × ℤ × ℤ)
    (H : ℤ × ℤ → ℤ) :
    physicalHmsosTranslate v (physicalHmsosTranslate w H) =
      physicalHmsosTranslate (v+w) H := by
  funext x
  change H (x.1-v.1-w.1, x.2-v.2.1-w.2.1) + w.2.2 + v.2.2 =
    H (x.1-(v.1+w.1), x.2-(v.2.1+w.2.1)) + (v.2.2+w.2.2)
  have hx : (x.1-v.1-w.1, x.2-v.2.1-w.2.1) =
      (x.1-(v.1+w.1), x.2-(v.2.1+w.2.1)) := by ext <;> omega
  rw [hx]
  omega

/-- Common translation acts on the diagonal quotient of the actual
complete configurations, §6.3.1 [`sec:hmsos-reconstruction`]. -/
def physicalDiagonalTranslate {n Θ₁ Θ₂ : ℕ+} (v : ℤ × ℤ × ℤ) :
    PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ :=
  Quotient.map (fun H =>
    ⟨physicalHmsosTranslate v H.1, physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩) (by
    intro H K h
    obtain ⟨k,hk⟩ := h
    refine ⟨k,?_⟩
    change physicalHmsosTranslate v K.1 =
      physicalHmsosTranslate (k,k,k) (physicalHmsosTranslate v H.1)
    rw [hk, diagonalStationarity_translate_comp, diagonalStationarity_translate_comp, add_comm])

/-- Every diagonal torus translation is a genuine permutation of the
complete configuration quotient. -/
def physicalDiagonalTranslateEquiv {n Θ₁ Θ₂ : ℕ+} (v : ℤ × ℤ × ℤ) :
    PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ where
  toFun := physicalDiagonalTranslate v
  invFun := physicalDiagonalTranslate (-v)
  left_inv q := by
    induction q using Quotient.inductionOn with | h H => ?_
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change physicalHmsosTranslate (-v) (physicalHmsosTranslate v H.1) = H.1
    rw [diagonalStationarity_translate_comp, neg_add_cancel]
    funext x
    simp [physicalHmsosTranslate]
  right_inv q := by
    induction q using Quotient.inductionOn with | h H => ?_
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change physicalHmsosTranslate v (physicalHmsosTranslate (-v) H.1) = H.1
    rw [diagonalStationarity_translate_comp, add_neg_cancel]
    funext x
    simp [physicalHmsosTranslate]

/-- Translation preserves the joint diagonal Gibbs weight, §6.3.1 [`sec:hmsos-reconstruction`]. -/
theorem physicalDiagonalTranslate_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (v : ℤ × ℤ × ℤ) (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    physicalPalmJointWeight β (physicalDiagonalTranslate v q) = physicalPalmJointWeight β q := by
  induction q using Quotient.inductionOn with | h H => ?_
  change physicalHmsosHeightClassWeight β n Θ₁ Θ₂
    ⟨physicalHmsosTranslate v H.1, physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩ =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H
  unfold physicalHmsosHeightClassWeight
  rw [physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2 v]

/-- The finite-volume diagonal coupling expectation. The weight is that
of the actual complete HMSOS configuration, §6.3.1 [`sec:hmsos-reconstruction`]. -/
def physicalDiagonalExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (F : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' q, physicalPalmJointWeight β q * F q) /
    physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂

/-- The diagonal law is normalized; its partition is positive rather
than an assumed nonzero denominator, §6.3.1 [`sec:hmsos-reconstruction`]. -/
theorem physicalDiagonalExpectation_one (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    physicalDiagonalExpectation β (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => 1) = 1 := by
  have hp := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.2
  have hz := physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂
  have hd : physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ ≠ 0 := by
    intro he
    rw [he,mul_zero] at hp
    rw [hp] at hz
    exact (lt_irrefl 0) hz
  simp only [physicalDiagonalExpectation, mul_one,
    (physicalPalmJointWeight_sum β hβ n Θ₁ Θ₂).2, div_self hd]

/-- This is the actual sector-then-complete-fiber coupling: its mass
at every configuration is the diagonal Gibbs mass, §6.2.3 [`sec:hmsos-rooting`]; §6.3.1 [`sec:hmsos-reconstruction`]. Full internal spin states are retained. -/
theorem physicalDiagonalMass_eq_sectorFiber (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
    physicalPalmJointWeight β (Quotient.mk _ p.2.1) /
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ =
        physicalHmsosSectorMass β p.1 * physicalHmsosCompleteFiberMass β p := by
  exact (physicalHmsos_sectorFiber_mass β hβ p).2.2.symm

/-- `cor:history-joint-diagonal#finite-volume-stationarity`, §6.3.1 [`sec:hmsos-reconstruction`]: the actual complete-fiber diagonal coupling is stationary
under every common translation (hence every diagonal torus translation).
The same action translates its sorted reference, so this is stationarity
of the joint coupling, retaining all defects, not just its reference marginal. -/
theorem hmsosJointExponential_finiteVolumeStationarity
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalPalmJointWeight β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) ∧
    physicalDiagonalExpectation β (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => 1) = 1 ∧
    (∀ p : RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      physicalPalmJointWeight β (Quotient.mk _ p.2.1) /
        physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ =
          physicalHmsosSectorMass β p.1 * physicalHmsosCompleteFiberMass β p) ∧
    (∀ (v : ℤ × ℤ × ℤ) (F : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → ℝ),
      physicalDiagonalExpectation β (fun q => F (physicalDiagonalTranslate v q)) =
        physicalDiagonalExpectation β F) ∧
    (∀ (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
      rootingT1Height (physicalHmsosTranslate v H.1) =
        physicalHmsosTranslate v (rootingT1Height H.1)) := by
  refine ⟨(physicalPalmJointWeight_sum β hβ n Θ₁ Θ₂).1,
    physicalDiagonalExpectation_one β hβ n Θ₁ Θ₂,
    physicalDiagonalMass_eq_sectorFiber β hβ,?_,physicalPalm_reference_translate⟩
  intro v F
  unfold physicalDiagonalExpectation
  congr 1
  have he := (physicalDiagonalTranslateEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) v).tsum_eq
    (fun q => physicalPalmJointWeight β q * F q)
  simpa only [physicalDiagonalTranslateEquiv, Equiv.coe_fn_mk, physicalDiagonalTranslate_weight]
    using he

/-! ## Statement — `cor:history-joint-diagonal#finite-volume-stationarity`

Lean statement, verbatim:
```lean
theorem hmsosJointExponential_finiteVolumeStationarity
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalPalmJointWeight β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) ∧
    physicalDiagonalExpectation β (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => 1) = 1 ∧
    (∀ p : RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      physicalPalmJointWeight β (Quotient.mk _ p.2.1) /
        physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ =
          physicalHmsosSectorMass β p.1 * physicalHmsosCompleteFiberMass β p) ∧
    (∀ (v : ℤ × ℤ × ℤ) (F : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → ℝ),
      physicalDiagonalExpectation β (fun q => F (physicalDiagonalTranslate v q)) =
        physicalDiagonalExpectation β F) ∧
    (∀ (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ),
      rootingT1Height (physicalHmsosTranslate v H.1) =
        physicalHmsosTranslate v (rootingT1Height H.1))
```

- Physical positive-temperature setup: `β hβ n Θ₁ Θ₂`; no limiting-volume premise.
- Actual complete-fiber sampling: the `∀ p` mass identity identifies sector mass times conditional complete-fiber mass with the diagonal law.
- Well-defined probability law: `Summable` and `physicalDiagonalExpectation ... 1 = 1`; all individual weights are positive Boltzmann weights.
- Every diagonal torus translation: the conclusion holds for every common `v : ℤ³`, a stronger statement.
- Translation invariance of the entire coupling: `∀ v F` gives equality for every observable of the full configuration orbit; indicators give equality of all event probabilities.
- Reference covariance: the final `∀ H v` clause translates its actual sorted reference. Full spin changes remain encoded by the configuration.
- No new constants, RG assumptions, or external inputs are used.
-/

end
end TiltedIsing.Impl.Transfer
