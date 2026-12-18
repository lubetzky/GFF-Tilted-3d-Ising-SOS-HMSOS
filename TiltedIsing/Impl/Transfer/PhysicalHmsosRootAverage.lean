-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosStripCounting

/-! # Physical rerooting and uniform root averages

The physically rooted shifts and bounded-observable averages in
§6.2.3 [`sec:hmsos-rooting`]. The carrier is the physical height class.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter Topology
noncomputable section
open scoped Classical BigOperators

/-- Reroot the physical height at `z`, subtracting its height there,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosReroot {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : PhysicalHmsosRoot n Θ₁ Θ₂ := by
  let v : ℤ × ℤ × ℤ := (-z.1,-z.2,-H.1 z)
  refine ⟨physicalHmsosTranslate v H.1,
    physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2.1 v,?_⟩
  simp [physicalHmsosTranslate,v]

/-- Evaluation of the original physical rooted shift. -/
theorem physicalHmsosReroot_apply {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) (x : ℤ × ℤ) :
    (physicalHmsosReroot z H).1 x = H.1 (x+z)-H.1 z := by
  simp [physicalHmsosReroot,physicalHmsosTranslate,sub_eq_add_neg]
  congr 1

/-- Physical rerooting is a genuine translation action. -/
theorem physicalHmsosReroot_add {n Θ₁ Θ₂ : ℕ+} (z w : ℤ × ℤ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    physicalHmsosReroot z (physicalHmsosReroot w H) = physicalHmsosReroot (z+w) H := by
  apply Subtype.ext
  funext x
  simp only [physicalHmsosReroot_apply,add_assoc]
  ring

/-- The inverse of physical rerooting is the opposite shift,
as required by the source stationarity argument (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosRerootEquiv {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ) :
    PhysicalHmsosRoot n Θ₁ Θ₂ ≃ PhysicalHmsosRoot n Θ₁ Θ₂ where
  toFun := physicalHmsosReroot z
  invFun := physicalHmsosReroot (-z)
  left_inv H := by
    rw [physicalHmsosReroot_add,neg_add_cancel]
    apply Subtype.ext
    funext x
    have hzero : H.1 0 = 0 := H.2.2
    simp [physicalHmsosReroot_apply,hzero]
  right_inv H := by
    rw [physicalHmsosReroot_add,add_neg_cancel]
    apply Subtype.ext
    funext x
    have hzero : H.1 0 = 0 := H.2.2
    simp [physicalHmsosReroot_apply,hzero]

/-- Rerooting preserves the actual per-period excess energy. -/
theorem physicalHmsosReroot_energy {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ (physicalHmsosReroot z H).1 =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 := by
  simpa only [physicalHmsosReroot]
    using physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2.1 (-z.1,-z.2,-H.1 z)

/-- Boltzmann weights, not only the carrier, are preserved by rerooting. -/
theorem physicalHmsosReroot_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (z : ℤ × ℤ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    physicalHmsosAtomWeight β n Θ₁ Θ₂ (physicalHmsosReroot z H) =
      physicalHmsosAtomWeight β n Θ₁ Θ₂ H := by
  unfold physicalHmsosAtomWeight
  rw [physicalHmsosReroot_energy]

/-- The source uniform average over the `n²` physical square roots,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosRootAverage {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ) (H : PhysicalHmsosRoot n Θ₁ Θ₂) : ℝ :=
  ((n : ℕ) : ℝ)⁻¹ ^ 2 *
    ∑ z : Fin (n : ℕ) × Fin (n : ℕ),
      f (physicalHmsosReroot (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)

/-- A bounded observable has an absolutely summable weighted series;
the conclusion is not a potentially vacuous identity of real tsums. -/
theorem physicalHmsosRootObservable_summable (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    Summable (fun H => physicalHmsosAtomWeight β n Θ₁ Θ₂ H * f H) := by
  obtain ⟨B,hB⟩ := hf
  have hw : Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂) :=
    (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2
  apply (hw.mul_right B).of_norm_bounded
  intro H
  unfold physicalHmsosAtomWeight
  rw [norm_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-β*(physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ)))]
  exact mul_le_mul_of_nonneg_left (hB H) (Real.exp_pos _).le

/-- The physical weighted law is stationary under every physical
rerooting, §6.2.3 [`sec:hmsos-rooting`]. The identity itself holds without a
boundedness restriction; summability for bounded tests is proved above. -/
theorem physicalHmsosRootExpectation_stationary (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (z : ℤ × ℤ) (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ) :
    (∑' H, physicalHmsosAtomWeight β n Θ₁ Θ₂ H * f (physicalHmsosReroot z H)) =
      ∑' H, physicalHmsosAtomWeight β n Θ₁ Θ₂ H * f H := by
  have he := (physicalHmsosRerootEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) z).tsum_eq
    (fun H => physicalHmsosAtomWeight β n Θ₁ Θ₂ H * f H)
  simpa only [physicalHmsosRerootEquiv,Equiv.coe_fn_mk,physicalHmsosReroot_weight] using he

/-- Averaging the physical roots leaves every bounded physical
expectation unchanged, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosRootAverage_expectation (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)
    (hf : ∃ B : ℝ, ∀ H, ‖f H‖ ≤ B) :
    (∑' H, physicalHmsosAtomWeight β n Θ₁ Θ₂ H * physicalHmsosRootAverage f H) =
      ∑' H, physicalHmsosAtomWeight β n Θ₁ Θ₂ H * f H := by
  have hs (z : Fin (n : ℕ) × Fin (n : ℕ)) :
      Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
        physicalHmsosAtomWeight β n Θ₁ Θ₂ H *
          f (physicalHmsosReroot (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H)) := by
    obtain ⟨B,hB⟩ := hf
    exact physicalHmsosRootObservable_summable β hβ _ ⟨B,fun H => hB _⟩
  have he (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
      physicalHmsosAtomWeight β n Θ₁ Θ₂ H * physicalHmsosRootAverage f H =
      ((n : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ z : Fin (n : ℕ) × Fin (n : ℕ), physicalHmsosAtomWeight β n Θ₁ Θ₂ H *
          f (physicalHmsosReroot (((z.1 : ℕ) : ℤ),((z.2 : ℕ) : ℤ)) H) := by
    unfold physicalHmsosRootAverage
    rw [← Finset.mul_sum]
    ring
  simp_rw [he]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun z _ => hs z)]
  simp_rw [physicalHmsosRootExpectation_stationary]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  field_simp
  simp [PNat.mul_coe,PNat.pow_coe,Nat.cast_mul,Nat.cast_pow,pow_two,mul_comm]

end
end TiltedIsing.Impl.Transfer
