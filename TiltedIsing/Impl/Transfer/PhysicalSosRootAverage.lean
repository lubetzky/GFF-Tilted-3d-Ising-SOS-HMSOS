-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosBasics
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Physical SOS rerooting and stationary weights.
No monotonicity is imposed on S.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter Topology
noncomputable section
open scoped Classical BigOperators

/-- Reroot the physical height at `z`, subtracting its height there. -/
def physicalSosReroot {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalSosRoot n Θ₁ Θ₂) : PhysicalSosRoot n Θ₁ Θ₂ := by
  refine ⟨fun x => H.1 (x+z)-H.1 z, by change H.1 ((0 : ℤ × ℤ)+z)-H.1 z = 0; simp, ?_⟩
  intro x
  have hp := H.2.2 (x+z)
  constructor
  · change H.1 (x.1 + (n : ℕ) + z.1, x.2 + z.2) - H.1 z = _
    rw [show (x.1 + (n : ℕ) + z.1, x.2 + z.2) =
      ((x+z).1 + (n : ℕ), (x+z).2) by ext <;> simp <;> ring, hp.1]
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  · change H.1 (x.1 + z.1, x.2 + (n : ℕ) + z.2) - H.1 z = _
    rw [show (x.1 + z.1, x.2 + (n : ℕ) + z.2) =
      ((x+z).1, (x+z).2 + (n : ℕ)) by ext <;> simp <;> ring, hp.2]
    simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- Evaluation of the original physical rooted shift. -/
theorem physicalSosReroot_apply {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalSosRoot n Θ₁ Θ₂) (x : ℤ × ℤ) :
    (physicalSosReroot z H).1 x = H.1 (x+z)-H.1 z := rfl

/-- Physical rerooting is a genuine translation action. -/
theorem physicalSosReroot_add {n Θ₁ Θ₂ : ℕ+} (z w : ℤ × ℤ)
    (H : PhysicalSosRoot n Θ₁ Θ₂) :
    physicalSosReroot z (physicalSosReroot w H) = physicalSosReroot (z+w) H := by
  apply Subtype.ext
  funext x
  simp only [physicalSosReroot_apply,add_assoc]
  ring

/-- The inverse of physical rerooting is the opposite shift,
as required by the source stationarity argument. -/
def physicalSosRerootEquiv {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ) :
    PhysicalSosRoot n Θ₁ Θ₂ ≃ PhysicalSosRoot n Θ₁ Θ₂ where
  toFun := physicalSosReroot z
  invFun := physicalSosReroot (-z)
  left_inv H := by
    rw [physicalSosReroot_add,neg_add_cancel]
    apply Subtype.ext
    funext x
    have hzero : H.1 0 = 0 := H.2.1
    simp [physicalSosReroot_apply,hzero]
  right_inv H := by
    rw [physicalSosReroot_add,add_neg_cancel]
    apply Subtype.ext
    funext x
    have hzero : H.1 0 = 0 := H.2.1
    simp [physicalSosReroot_apply,hzero]

/-- Rerooting preserves the actual per-period excess energy. -/
theorem physicalSosReroot_energy {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalSosRoot n Θ₁ Θ₂) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ (physicalSosReroot z H).1 =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 := by
  have he : (physicalSosReroot z H).1 =
      physicalHmsosTranslate (-z.1,-z.2,-H.1 z) H.1 := by
    funext x
    simp only [physicalSosReroot_apply, physicalHmsosTranslate, sub_neg_eq_add,
      sub_eq_add_neg, neg_neg]
    rfl
  rw [he]
  exact physicalSosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2.2 (-z.1,-z.2,-H.1 z)

/-- Boltzmann weights, not only the carrier, are preserved by rerooting. -/
theorem physicalSosReroot_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalSosRoot n Θ₁ Θ₂) :
    physicalSosAtomWeight β n Θ₁ Θ₂ (physicalSosReroot z H) =
      physicalSosAtomWeight β n Θ₁ Θ₂ H := by
  unfold physicalSosAtomWeight
  rw [physicalSosReroot_energy]

/-- The source uniform average over the `n²` physical square roots. -/
def physicalSosRootAverage {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ) (H : PhysicalSosRoot n Θ₁ Θ₂) : ℝ :=
  ((n : ℕ) : ℝ)⁻¹ ^ 2 *
    ∑ z : Fin (n : ℕ) × Fin (n : ℕ),
      f (physicalSosReroot (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)

/-- A bounded observable has an absolutely summable weighted series;
the conclusion is not a potentially vacuous identity of real tsums. -/
theorem physicalSosRootObservable_summable (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    Summable (fun H => physicalSosAtomWeight β n Θ₁ Θ₂ H * f H) := by
  obtain ⟨B,hB⟩ := hf
  have hw : Summable (physicalSosAtomWeight β n Θ₁ Θ₂) :=
    physicalSos_partition_summable β hβ n Θ₁ Θ₂
  apply (hw.mul_right B).of_norm_bounded
  intro H
  unfold physicalSosAtomWeight
  rw [norm_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-β*(physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ)))]
  exact mul_le_mul_of_nonneg_left (hB H) (Real.exp_pos _).le

/-- The physical weighted law is stationary under every physical
rerooting. The identity itself holds without a
boundedness restriction; summability for bounded tests is proved above. -/
theorem physicalSosRootExpectation_stationary (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (z : ℤ × ℤ) (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ) :
    (∑' H, physicalSosAtomWeight β n Θ₁ Θ₂ H * f (physicalSosReroot z H)) =
      ∑' H, physicalSosAtomWeight β n Θ₁ Θ₂ H * f H := by
  have he := (physicalSosRerootEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) z).tsum_eq
    (fun H => physicalSosAtomWeight β n Θ₁ Θ₂ H * f H)
  simpa only [physicalSosRerootEquiv,Equiv.coe_fn_mk,physicalSosReroot_weight] using he

/-- Averaging the physical roots leaves every bounded physical
expectation unchanged. -/
theorem physicalSosRootAverage_expectation (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    (∑' H, physicalSosAtomWeight β n Θ₁ Θ₂ H * physicalSosRootAverage f H) =
      ∑' H, physicalSosAtomWeight β n Θ₁ Θ₂ H * f H := by
  have hs (z : Fin (n : ℕ) × Fin (n : ℕ)) :
      Summable (fun H : PhysicalSosRoot n Θ₁ Θ₂ =>
        physicalSosAtomWeight β n Θ₁ Θ₂ H *
          f (physicalSosReroot (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)) := by
    obtain ⟨B,hB⟩ := hf
    exact physicalSosRootObservable_summable β hβ _ ⟨B,fun H => hB _⟩
  have he (H : PhysicalSosRoot n Θ₁ Θ₂) :
      physicalSosAtomWeight β n Θ₁ Θ₂ H * physicalSosRootAverage f H =
      ((n : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ z : Fin (n : ℕ) × Fin (n : ℕ), physicalSosAtomWeight β n Θ₁ Θ₂ H *
          f (physicalSosReroot (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H) := by
    unfold physicalSosRootAverage
    rw [← Finset.mul_sum]
    ring
  simp_rw [he]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun z _ => hs z)]
  simp_rw [physicalSosRootExpectation_stationary]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  field_simp
  simp [PNat.mul_coe,PNat.pow_coe,Nat.cast_mul,Nat.cast_pow,pow_two,mul_comm]

end
end TiltedIsing.Impl.Transfer
