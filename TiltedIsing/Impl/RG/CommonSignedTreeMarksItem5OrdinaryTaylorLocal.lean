-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegularChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaylorLocalBirthMass
import Mathlib.Tactic

/-! # The plain old-unit local carry in an inherited Taylor row -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.KernelChart

/-- The local Taylor sibling expressed in the incoming field units.
The prescribed quartic is already normalized in the history. -/
noncomputable def item5TaylorOldLocal (D : KernelChart) {j : ℕ} (H : Hist j) : JetKernel D.p :=
  let c := (H (Fin.last j)).1
  (D.embed j ⟨c.1, c.2.1, 0⟩).add
    (jetLocalQuartic D.p ((1 + KernelChart.z H) ^ 2 * c.2.2))

/-- The incoming normalizer acts on both old-unit terms. In the local
request, its quartic contribution is exactly the prescribed quartic. -/
theorem item5TaylorOldLocal_normalize (D : KernelChart) {j : ℕ} (H : Hist j)
    (hj : j ≠ 0) (hζ : 1 + KernelChart.z H ≠ 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hD : D.loc = .taylor) :
    ((Item5CenteredState.localState D).component H Γ [] .regular).regular =
      ((D.item5TaylorOldLocal H).normalize (1 + KernelChart.z H)).value := by
  classical
  let c := (H (Fin.last j)).1
  let ζ := 1 + KernelChart.z H
  have hD' : D.loc ≠ .sine := by
    rw [hD]
    intro h
    cases h
  funext n a x
  change _ = ζ⁻¹ ^ (n / 2) * _
  simp only [Item5CenteredState.component, hD', false_and, ite_false,
    Item5CenteredState.prepared, Item5CenteredState.ordinaryInput,
    Item5CenteredState.localState, KernelChart.sourceInput, KernelChart.input,
    KernelChart.oldLocal, hj, JetKernel.normalize, JetKernel.smul, JetKernel.add, JetKernel.zero,
    item5TaylorOldLocal, add_zero, neg_one_mul]
  have hquartic : (jetLocalQuartic D.p c.2.2).value n a x =
      ζ⁻¹ ^ (n / 2) * (jetLocalQuartic D.p (ζ ^ 2 * c.2.2)).value n a x := by
    by_cases hn : n = 4
    · subst n
      simp only [jetLocalQuartic, JetKernel.onsite_value, show (4 : ℕ) / 2 = 2 by decide]
      split_ifs
      · calc
          _ = (ζ⁻¹ ^ 2 * ζ ^ 2) * (c.2.2 * jetWordDelta jetQuarticWord a) := by
            rw [← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul]
          _ = _ := by ring
      · rw [mul_zero]
    · simp [jetLocalQuartic, JetKernel.onsite, hn]
  change ζ⁻¹ ^ (n / 2) * ((_ + _) + -_) + (jetLocalQuartic D.p c.2.2).value n a x =
    ζ⁻¹ ^ (n / 2) * (_ + (jetLocalQuartic D.p (ζ ^ 2 * c.2.2)).value n a x)
  rw [hquartic]
  ring

/-- The Taylor local carry has a dimensionless joined bound from the
primitive local coordinates, with no spatial displacement factor. -/
theorem item5TaylorOldLocal_joined_le (D : KernelChart) (hD : D.loc = .taylor)
    {j : ℕ} (H : Hist (j + 1)) (κ b : ℝ) (hζ : ‖1 + KernelChart.z H‖ ≤ 2) :
    let s := infraredScale D.shell (j + 1)
    wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s ≤
      ENNReal.ofReal ((6 * b ^ 2 + 5 * b ^ 4) * ‖(H (Fin.last (j + 1))).1‖) := by
  intro s
  let c := (H (Fin.last (j + 1))).1
  let ζ := 1 + KernelChart.z H
  obtain ⟨_, h⟩ := D.item4_taylorLocalDirections_joined hD j κ b ζ 0 (c, 0) 0
    le_rfl hζ (by simp)
  simp only [zero_mul, mul_zero, add_zero, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true,
    ite_false, ite_true] at h
  unfold item5TaylorOldLocal
  exact (wickJoinedNormAt_add_le _ _ κ b s).trans (by simpa only [add_comm] using h)

end TiltedIsing.Impl.RG.Packet3.KernelChart
