-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCommonFibre
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedColorFibre

/-! # Periodization on the complete retained position fibre -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- Full absolute lifts use the fixed quotient phase times the product
of the independent boundary characters of all retained legs. -/
theorem sourcedLift_tsum_eq_gaugedPeriodization
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (χ : Fin n → AddChar (ℤ × ℤ) ℂ)
    (F : (Fin n → ℤ × ℤ) → ℂ) (x : Fin n → (ℤ × ℤ) ⧸ Γ) :
    (∑' v : HmsosSampledShellPositionLifts Γ x, (∏ i, χ i (v.val i)) * F v.val) =
      (∏ i, χ i (infraredTorusImageEquiv Γ (x i, 0))) *
        finiteVolumeRelativePeriodization Γ (fun i => (χ i).compAddMonoidHom Γ.subtype) F x := by
  let Y := HmsosSampledShellPositionLifts Γ x
  let e : (Fin n → Γ) ≃ Y :=
    { toFun v := ⟨fun i => infraredTorusImageEquiv Γ (x i, v i),
        fun i => infraredTorusImageEquiv_quotient Γ (x i) (v i)⟩
      invFun v := fun i => ((infraredTorusImageEquiv Γ).symm (v.val i)).2
      left_inv v := funext fun i => congrArg Prod.snd
        ((infraredTorusImageEquiv Γ).symm_apply_apply (x i, v i))
      right_inv v := by
        apply Subtype.ext
        funext i
        let z := (infraredTorusImageEquiv Γ).symm (v.val i)
        have h := (infraredTorusImageEquiv Γ).apply_symm_apply (v.val i)
        have hx : z.1 = x i := by
          rw [← infraredTorusImageEquiv_quotient Γ z.1 z.2]
          exact (congrArg (fun u : ℤ × ℤ => (u : (ℤ × ℤ) ⧸ Γ)) h).trans (v.property i)
        change infraredTorusImageEquiv Γ (x i, z.2) = v.val i
        rw [← hx]
        exact h }
  rw [← e.tsum_eq (fun v : Y => (∏ i, χ i (v.val i)) * F v.val),
    finiteVolumeRelativePeriodization, ← tsum_mul_left]
  apply tsum_congr
  intro v
  change (∏ i, χ i (infraredTorusImageEquiv Γ (x i, v i))) *
    F (finiteVolumeRelativeImageEquiv Γ _ (x, v)) = _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (fun z => z * F (finiteVolumeRelativeImageEquiv Γ _ (x, v)))
  apply Finset.prod_congr rfl
  intro i _
  rw [infraredTorusImageEquiv_add Γ (x i) (v i), AddChar.map_add_eq_mul]
  rfl

/-- A phased periodization preserves the exterior sign on the retained
word. Both the labels and the lift positions follow the permutation. -/
theorem sourcedLift_tsum_comp_of_exterior
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (χ : JetLeg → (ℤ × ℤ) → ℂ)
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → (ℤ × ℤ) ⧸ Γ) (π : Equiv.Perm (Fin n))
    (h : ∀ y, F (a ∘ π) (y ∘ π) = (π.sign : ℂ) * F a y) :
    (∑' v : HmsosSampledShellPositionLifts Γ (x ∘ π), (∏ i, χ ((a ∘ π) i) (v.val i)) *
      F (a ∘ π) v.val) =
      (π.sign : ℂ) * ∑' v : HmsosSampledShellPositionLifts Γ x, (∏ i, χ (a i) (v.val i)) * F a v.val := by
  rw [← (hmsosSampledShell_positionLifts_perm Γ x π).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro v
  change (∏ i, χ (a (π i)) (v.val (π i))) * F (a ∘ π) (v.val ∘ π) = _
  rw [h, Equiv.prod_comp π (fun i => χ (a i) (v.val i)), mul_left_comm]

end TiltedIsing.Impl.RG
