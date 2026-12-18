-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPeriodSecondMoment

/-! # Squared distance to the period lattice -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Squared distance to the period lattice, expressed as an infimum over images. -/
@[expose] noncomputable def referenceLatticePeriodDistanceSq
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ⨅ n : ℤ × ℤ, ENNReal.ofReal ‖-x + referenceLatticePeriodHom B n‖ ^ 2

/-- The squared period distance is bounded by the squared distance to each image. -/
theorem referenceLatticePeriodDistanceSq_le_image
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    referenceLatticePeriodDistanceSq B x ≤
      ENNReal.ofReal ‖-x + referenceLatticePeriodHom B n‖ ^ 2 :=
  iInf_le _ n

/-- The squared period distance is invariant under period translations. -/
theorem referenceLatticePeriodDistanceSq_add_period
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    referenceLatticePeriodDistanceSq B (x + referenceLatticePeriodHom B m) =
      referenceLatticePeriodDistanceSq B x := by
  apply le_antisymm
  · apply le_iInf
    intro n
    have h := referenceLatticePeriodDistanceSq_le_image B
      (x + referenceLatticePeriodHom B m) (n + m)
    have he : -(x + referenceLatticePeriodHom B m) +
        referenceLatticePeriodHom B (n + m) = -x + referenceLatticePeriodHom B n := by
      rw [map_add]; abel
    rw [he] at h
    exact h
  · apply le_iInf
    intro n
    have h := referenceLatticePeriodDistanceSq_le_image B x (n - m)
    have he : -x + referenceLatticePeriodHom B (n - m) =
        -(x + referenceLatticePeriodHom B m) + referenceLatticePeriodHom B n := by
      rw [map_sub]; abel
    rw [he] at h
    exact h

/-- Squared period distance is even. -/
theorem referenceLatticePeriodDistanceSq_neg
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    referenceLatticePeriodDistanceSq B (-x) = referenceLatticePeriodDistanceSq B x := by
  apply le_antisymm <;> apply le_iInf <;> intro n
  · have h := referenceLatticePeriodDistanceSq_le_image B (-x) (-n)
    have he : -(-x) + referenceLatticePeriodHom B (-n) =
        -(-x + referenceLatticePeriodHom B n) := by rw [map_neg]; abel
    rw [he, norm_neg] at h
    exact h
  · have h := referenceLatticePeriodDistanceSq_le_image B x (-n)
    have he : -x + referenceLatticePeriodHom B (-n) =
        -(-(-x) + referenceLatticePeriodHom B n) := by rw [map_neg]; abel
    rw [he, norm_neg] at h
    exact h

/-- The period distance vanishes at the origin. -/
@[simp] theorem referenceLatticePeriodDistanceSq_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) : referenceLatticePeriodDistanceSq B 0 = 0 := by
  apply le_antisymm
  · simpa using referenceLatticePeriodDistanceSq_le_image B 0 0
  · exact bot_le

/-- The period distance is bounded by the Euclidean distance to the origin. -/
theorem referenceLatticePeriodDistanceSq_le_norm
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    referenceLatticePeriodDistanceSq B x ≤ ENNReal.ofReal ‖x‖ ^ 2 := by
  simpa using referenceLatticePeriodDistanceSq_le_image B x 0

/-- Squared period distance is measurable. -/
theorem referenceLatticePeriodDistanceSq_measurable
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (referenceLatticePeriodDistanceSq B) := by
  unfold referenceLatticePeriodDistanceSq
  apply Measurable.iInf
  intro n
  have hc : Continuous (fun x : ℝ × ℝ => ‖-x + referenceLatticePeriodHom B n‖) := by
    fun_prop
  exact hc.measurable.ennreal_ofReal.pow_const 2

/-- The shell-pair second moment with the concrete squared period distance,
uniform over compact nonsingular shape families. -/
theorem referenceLatticeTorusShellPair_periodDistanceSq_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        referenceLatticePeriodDistanceSq (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
            (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C, hC, h⟩ := referenceLatticeTorusShellPair_secondMoment_weighted_bound χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a j hj ω ν
  exact h B hBK t ht hB N a j hj ω ν _ (referenceLatticePeriodDistanceSq_le_image (t • B))

/-- A periodic quantity bounded quadratically at every image is bounded by
squared period distance. -/
theorem referenceLatticePeriodDistanceSq_bound_of_images
    (B : Matrix (Fin 2) (Fin 2) ℝ) (f : (ℝ × ℝ) → ℝ≥0∞) (A : ℝ≥0∞)
    (hA : A ≠ ∞)
    (hf : ∀ x n, f x ≤ A * ENNReal.ofReal ‖-x + referenceLatticePeriodHom B n‖ ^ 2)
    (x : ℝ × ℝ) : f x ≤ A * referenceLatticePeriodDistanceSq B x := by
  rw [referenceLatticePeriodDistanceSq, ENNReal.mul_iInf]
  · exact le_iInf (hf x)
  · simp [hA]

/-- An even periodic probe with a quadratic bound at the origin has the
same bound at every period image. -/
theorem referenceLatticePeriodDistanceSq_bound_of_even_periodic
    (B : Matrix (Fin 2) (Fin 2) ℝ) (f : (ℝ × ℝ) → ℝ≥0∞) (A : ℝ≥0∞)
    (hA : A ≠ ∞) (heven : ∀ x, f (-x) = f x)
    (hperiod : ∀ x n, f (x + referenceLatticePeriodHom B n) = f x)
    (hquad : ∀ x, f x ≤ A * ENNReal.ofReal ‖x‖ ^ 2)
    (x : ℝ × ℝ) : f x ≤ A * referenceLatticePeriodDistanceSq B x := by
  apply referenceLatticePeriodDistanceSq_bound_of_images B f A hA
  intro y n
  calc
    f y = f (-y + referenceLatticePeriodHom B n) := by rw [hperiod, heven]
    _ ≤ _ := hquad _

/-- A probe with an image-uniform quadratic bound obeys the shell-pair
second-moment estimate. -/
theorem referenceLatticeTorusShellPair_probe_bound_of_images
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      ∀ (f : (ℝ × ℝ) → ℝ≥0∞) (A : ℝ≥0∞), A ≠ ∞ →
      (∀ x n, f x ≤ A * ENNReal.ofReal ‖-x + referenceLatticePeriodHom (t • B) n‖ ^ 2) →
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        f x * ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
          (QuotientAddGroup.mk x)‖ₑ) ≤
        A * ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C, hC, h⟩ := referenceLatticeTorusShellPair_periodDistanceSq_bound χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a j hj ω ν f A hA hf
  calc
    _ ≤ ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        A * (referenceLatticePeriodDistanceSq (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) a j ω ν (QuotientAddGroup.mk x)‖ₑ) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← mul_assoc]
      gcongr
      exact referenceLatticePeriodDistanceSq_bound_of_images (t • B) f A hA hf x
    _ = A * (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        referenceLatticePeriodDistanceSq (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) a j ω ν (QuotientAddGroup.mk x)‖ₑ) :=
      by simpa only [mul_comm] using (lintegral_mul_const' _ _ hA)
    _ ≤ _ := by gcongr; exact h B hBK t ht hB N a j hj ω ν

/-- An even periodic probe with a quadratic bound at the origin satisfies the
shell-pair second-moment estimate. -/
theorem referenceLatticeTorusShellPair_probe_bound_of_even_periodic
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      ∀ (f : (ℝ × ℝ) → ℝ≥0∞) (A : ℝ≥0∞), A ≠ ∞ →
      (∀ x, f (-x) = f x) →
      (∀ x n, f (x + referenceLatticePeriodHom (t • B) n) = f x) →
      (∀ x, f x ≤ A * ENNReal.ofReal ‖x‖ ^ 2) →
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        f x * ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
          (QuotientAddGroup.mk x)‖ₑ) ≤
        A * ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C, hC, h⟩ := referenceLatticeTorusShellPair_probe_bound_of_images χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a j hj ω ν f A hA heven hperiod hquad
  apply h B hBK t ht hB N a j hj ω ν f A hA
  intro x n
  calc
    f x = f (-x + referenceLatticePeriodHom (t • B) n) := by rw [hperiod, heven]
    _ ≤ _ := hquad _

end TiltedIsing.Impl.RG
