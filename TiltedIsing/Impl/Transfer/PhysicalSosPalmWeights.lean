-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosPalm

/-! # The physical SOS Palm probability and conditional law

Actual excess weights on diagonal histories, with
no envelope, pressure, or continuum-limit input.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- Each diagonal history orbit has a unique representative in `[0,N₀)`. -/
def physicalSosDiagonalStripEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosDiagonalStrip n Θ₁ Θ₂ ≃ PhysicalSosDiagonalOrbit n Θ₁ Θ₂ := by
  let V := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1
  let d : ℤ := ((n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hv (k : ℤ) (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
      V (physicalSosHeightAction (k,k,k) S) = V S + d*k := by
    have h := physicalSosVolume_translate n Θ₁ Θ₂ S.1 S.2 (k,k,k)
    dsimp [V,d,physicalSosHeightAction]
    push_cast
    nlinarith
  apply Equiv.ofBijective (fun S => Quotient.mk _ S.1)
  constructor
  · intro S T h
    obtain ⟨k,hk⟩ := Quotient.exact h
    have hvol : V T.1 = V S.1 + d*k := by rw [hk,hv]
    have hs : 0 ≤ V S.1 ∧ V S.1 < d := S.2
    have ht : 0 ≤ V T.1 ∧ V T.1 < d := T.2
    have hk0 : k = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · have hm := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hd.le
        nlinarith
      · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hd.le
        nlinarith
    subst k
    apply Subtype.ext
    change T.1 = physicalSosHeightAction 0 S.1 at hk
    exact (physicalSosHeightAction_zero S.1).symm.trans hk.symm
  · intro q
    induction q using Quotient.inductionOn with
    | h S =>
      let k := -(V S / d)
      refine ⟨⟨physicalSosHeightAction (k,k,k) S, ?_⟩, ?_⟩
      · change 0 ≤ V (physicalSosHeightAction (k,k,k) S) ∧
          V (physicalSosHeightAction (k,k,k) S) < d
        rw [hv]
        have he := Int.emod_add_mul_ediv (V S) d
        have h0 := Int.emod_nonneg (V S) hd.ne'
        have h1 := Int.emod_lt_of_pos (V S) hd
        dsimp [k]
        constructor <;> nlinarith
      · exact Quotient.sound ((physicalSosDiagonalSetoid n Θ₁ Θ₂).iseqv.symm ⟨k,rfl⟩)

/-- The actual Gibbs weight on the diagonal history quotient. -/
def physicalSosDiagonalWeight (β : ℝ) {n Θ₁ Θ₂ : ℕ+} :
    PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → ℝ :=
  Quotient.lift (physicalSosHeightWeight β) (by
    rintro S T ⟨k,rfl⟩
    exact (physicalSosHeightWeight_action β (k,k,k) S).symm)

@[simp] theorem physicalSosDiagonalWeight_mk (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    physicalSosDiagonalWeight β (Quotient.mk _ S) = physicalSosHeightWeight β S := rfl

/-- The diagonal orbit weights are summable, and their partition is exactly
the complete matching-fiber partition. -/
theorem physicalSosDiagonalWeight_sum (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalSosDiagonalWeight β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) ∧
    (∑' q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂, physicalSosDiagonalWeight β q) =
      physicalSosDiagonalPartition β n Θ₁ Θ₂ := by
  let e := physicalSosDiagonalStripEquiv n Θ₁ Θ₂
  have he (S) : physicalSosDiagonalWeight β (e S) = physicalSosHeightWeight β S.1 := rfl
  refine ⟨e.summable_iff.mp (((physicalSos_strip_ratio β hβ n Θ₁ Θ₂).1).congr
      (fun S => (he S).symm)), ?_⟩
  exact (e.tsum_eq (physicalSosDiagonalWeight β)).symm

/-- The actual diagonal expectation restricted to `A₃(o)`, using the unique
reference-face rooted triple. -/
def physicalSosPalmRestrictedExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosPalmSection n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' q : {q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ // physicalSosPalmEvent q},
    physicalSosDiagonalWeight β q.1 * f ((physicalSosPalmEventEquiv n Θ₁ Θ₂).symm q)) /
    physicalSosDiagonalPartition β n Θ₁ Θ₂

/-- Probability of the horizontal-face event under the actual diagonal SOS law. -/
def physicalSosPalmProbability (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  physicalSosPalmRestrictedExpectation β (fun _ : PhysicalSosPalmSection n Θ₁ Θ₂ => 1)

/-- Restricted diagonal expectation equals the physical common-root weighted sum. -/
theorem physicalSosPalmRestrictedExpectation_eq (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosPalmSection n Θ₁ Θ₂ → ℝ) :
    physicalSosPalmRestrictedExpectation β f =
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
        f (physicalSosPalmCommonRoot S)) / physicalSosDiagonalPartition β n Θ₁ Θ₂ := by
  let e := (physicalSosPalmSectionEquiv n Θ₁ Θ₂).trans (physicalSosPalmEventEquiv n Θ₁ Θ₂)
  unfold physicalSosPalmRestrictedExpectation
  congr 1
  rw [← e.tsum_eq]
  apply tsum_congr
  intro S
  have hv : (e S).1 = Quotient.mk _ (physicalSosPalmCommonRoot S).1 := rfl
  have hr : (physicalSosPalmEventEquiv n Θ₁ Θ₂).symm (e S) = physicalSosPalmCommonRoot S :=
    (physicalSosPalmEventEquiv n Θ₁ Θ₂).symm_apply_apply _
  rw [hv,hr,physicalSosDiagonalWeight_mk,physicalSosPalmCommonRoot_weight]

/-- Exact probability `n²/N₀` of `A₃(o)`. -/
theorem physicalSosPalm_probability (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    physicalSosPalmProbability β n Θ₁ Θ₂ =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) ∧
    0 < physicalSosPalmProbability β n Θ₁ Θ₂ := by
  have hp := (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2
  have hz := physicalSos_partition_pos β hβ n Θ₁ Θ₂
  have hd : physicalSosDiagonalPartition β n Θ₁ Θ₂ ≠ 0 := by
    intro he; rw [he,mul_zero] at hp; rw [hp] at hz; exact (lt_irrefl 0) hz
  have hc : 0 < (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) := by
    positivity
  have he : physicalSosPalmProbability β n Θ₁ Θ₂ =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) := by
    unfold physicalSosPalmProbability
    rw [physicalSosPalmRestrictedExpectation_eq]
    simp only [mul_one]
    change physicalSosAtomPartition β n Θ₁ Θ₂ / _ = _
    rw [hp,mul_div_cancel_right₀ _ hd]
  exact ⟨he,he.symm ▸ hc⟩

/-- Conditioning on the horizontal face gives the physical triple rooted by
the common constant `φ(0)`. -/
theorem physicalSosPalm_identification (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+)
    (f : PhysicalSosPalmSection n Θ₁ Θ₂ → ℝ) :
    physicalSosPalmRestrictedExpectation β f / physicalSosPalmProbability β n Θ₁ Θ₂ =
      (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S *
        f (physicalSosPalmCommonRoot S)) / physicalSosAtomPartition β n Θ₁ Θ₂ := by
  rw [physicalSosPalmRestrictedExpectation_eq,(physicalSosPalm_probability β hβ n Θ₁ Θ₂).1,
    (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2]
  rw [div_div, mul_comm]

end
end TiltedIsing.Impl.Transfer
