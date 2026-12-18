-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveAttachment

/-! # The interaction-mark exponent at one label -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The sum of interaction-mark weights for one label is the activity times the
change in its contact indicator (§3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
theorem interfaceCompMobius_weighted_touching_sum (β t : ℝ)
    (x : InterfaceContactLabelOf U hn M) (𝒳 : Finset (InterfaceGasComp M)) :
    (∑ V ∈ (𝒳.powerset.erase ∅).filter
      (fun V => ∀ B ∈ V, InterfaceGasTouching U hn M β x B),
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (interfaceCompMobius U hn M x V : ℝ)) =
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
            (interfaceCompToggled U hn M 𝒳) -
          contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
            (interfaceCompToggled U hn M ∅)) := by
  rw [← Finset.mul_sum]
  congr 1
  have h := interfaceCompMobius_touching_sum U hn M β x 𝒳
  have h' : (∑ V ∈ (𝒳.powerset.erase ∅).filter
      (fun V => ∀ B ∈ V, InterfaceGasTouching U hn M β x B),
      (interfaceCompMobius U hn M x V : ℝ)) =
      (interfaceCompContact U hn M x 𝒳 : ℝ) -
        (interfaceCompContact U hn M x ∅ : ℝ) := by
    exact_mod_cast h
  simpa only [interfaceCompContact_cast] using h'

/-- The reference marks of a label sum to its activity times the reference
contact indicator (§3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
theorem interfaceRefMark_sum (t : ℝ) (x : InterfaceContactLabelOf U hn M) :
    (∑' _r : InterfaceGasRefMark U hn M x,
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x /
        ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card : ℝ)) =
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
          (interfaceCompToggled U hn M ∅) := by
  classical
  let R := interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x
  have hempty : interfaceCompToggled U hn M ∅ =
      interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M) := by
    ext p
    simp [interfaceCompToggled, symmDiff]
  have hcontact : contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
      (interfaceCompToggled U hn M ∅) = if R.Nonempty then 1 else 0 := by
    rw [hempty]
    unfold contactIndicator
    have he : (∃ p ∈ interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M),
        p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x) ↔ R.Nonempty := by
      simp only [R, interfaceInputReferenceCarrier, Finset.Nonempty, Finset.mem_inter, exists_prop]
    simp only [he]
  rw [hcontact, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (R.card : ℝ) * (_ / (R.card : ℝ)) = _
  by_cases hR : R.Nonempty
  · rw [if_pos hR]
    have hnz : (R.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hR.card_pos)
    field_simp
  · have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    simp [he]

end
end TiltedIsing.Impl.Interface
