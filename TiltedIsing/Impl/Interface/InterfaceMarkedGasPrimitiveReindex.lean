-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveLabel

/-! # Reindexing the interaction marks of a component family -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- Reindex the interaction marks allowed by a component family by its finite touching subsets. -/
theorem interfaceIntMark_allowed_sum (β t : ℝ) (x : InterfaceContactLabelOf U hn M)
    (𝒳 : Finset (InterfaceGasComp M)) :
    (∑' v : InterfaceGasIntMark U hn M β x,
      if v.1 ⊆ 𝒳 then
        contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
          (interfaceCompMobius U hn M x v.1 : ℝ) else 0) =
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
            (interfaceCompToggled U hn M 𝒳) -
          contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x
            (interfaceCompToggled U hn M ∅)) := by
  classical
  let S := (𝒳.powerset.erase ∅).filter
    (fun V => ∀ B ∈ V, InterfaceGasTouching U hn M β x B)
  let f : {V // V ∈ S} → InterfaceGasIntMark U hn M β x := fun v =>
    ⟨v.1, by
      have hv := Finset.mem_filter.mp v.2
      exact ⟨Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hv.1), hv.2⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun v : InterfaceGasIntMark U hn M β x => v.1) h
  let T := S.attach.image f
  have hmem : ∀ v : InterfaceGasIntMark U hn M β x, v ∈ T ↔ v.1 ⊆ 𝒳 := by
    intro v
    constructor
    · intro hv
      obtain ⟨w, hw, h⟩ := Finset.mem_image.mp hv
      have hw' := (Finset.mem_filter.mp w.2).1
      have hs := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw')
      have he : w.1 = v.1 := congrArg (fun z : InterfaceGasIntMark U hn M β x => z.1) h
      simpa only [← he] using hs
    · intro hv
      have hs : v.1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨v.2.1.ne_empty, Finset.mem_powerset.mpr hv⟩, v.2.2⟩
      exact Finset.mem_image.mpr ⟨⟨v.1, hs⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  rw [tsum_eq_sum (s := T) (fun v hv => by simp [if_neg (fun h => hv ((hmem v).mpr h))])]
  rw [Finset.sum_image hf.injOn]
  calc
    _ = ∑ v ∈ S.attach, contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (interfaceCompMobius U hn M x v.1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hsub : (f v).1 ⊆ 𝒳 := (hmem (f v)).mp (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      simp only [if_pos hsub, f]
    _ = ∑ V ∈ S, contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (interfaceCompMobius U hn M x V : ℝ) := Finset.sum_attach S (fun V => contactActivity U.family t
          (interfacePhysicalContactWorld U hn M.1) x * (interfaceCompMobius U hn M x V : ℝ))
    _ = _ := interfaceCompMobius_weighted_touching_sum U hn M β t x 𝒳

/-- The allowed mark exponent is the contact functional of the toggled interface. -/
theorem interfaceMarkedGas_allowed_sum (β t : ℝ) (𝒳 : Finset (InterfaceGasComp M))
    (hs : Summable (fun m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x =>
      (interfaceMarkedGasData U hn M β t).allowedWeight 𝒳 m)) :
    (∑' m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x,
      (interfaceMarkedGasData U hn M β t).allowedWeight 𝒳 m) =
      (interfaceContactFunctional U.family t (interfacePhysicalContactWorld U hn M.1)).U
        (interfaceCompToggled U hn M 𝒳) := by
  classical
  rw [hs.tsum_sigma' (fun x => hs.sigma_factor x)]
  change (∑' x : InterfaceContactLabelOf U hn M, ∑' m : InterfaceGasRefMark U hn M x ⊕
    InterfaceGasIntMark U hn M β x, (interfaceMarkedGasData U hn M β t).allowedWeight 𝒳 ⟨x, m⟩) = _
  change _ = ∑' x : InterfaceContactLabelOf U hn M,
    contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
      contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x (interfaceCompToggled U hn M 𝒳)
  apply tsum_congr
  intro x
  let f : InterfaceGasRefMark U hn M x ⊕ InterfaceGasIntMark U hn M β x → ℝ :=
    fun m => (interfaceMarkedGasData U hn M β t).allowedWeight 𝒳 ⟨x, m⟩
  have hf : Summable f := hs.sigma_factor x
  rw [Summable.tsum_sum (hf.comp_injective Sum.inl_injective) (hf.comp_injective Sum.inr_injective)]
  have hr : (∑' r : InterfaceGasRefMark U hn M x, f (Sum.inl r)) =
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x (interfaceCompToggled U hn M ∅) := by
    convert interfaceRefMark_sum U hn M t x using 1
    apply tsum_congr
    intro r
    have h : (interfaceMarkedGasData U hn M β t).AllowedMark 𝒳 ⟨x, Sum.inl r⟩ := by
      intro B hB
      change B ∈ (∅ : Finset (InterfaceGasComp M)) at hB
      exact (Finset.notMem_empty B hB).elim
    simp only [f, GasData.allowedWeight, if_pos h]
    rfl
  have hi : (∑' v : InterfaceGasIntMark U hn M β x, f (Sum.inr v)) =
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
        (contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x (interfaceCompToggled U hn M 𝒳) -
        contactIndicator U.family (interfacePhysicalContactWorld U hn M.1) x (interfaceCompToggled U hn M ∅)) := by
    convert interfaceIntMark_allowed_sum U hn M β t x 𝒳 using 1
    apply tsum_congr
    intro v
    have he : (interfaceMarkedGasData U hn M β t).AllowedMark 𝒳 ⟨x, Sum.inr v⟩ ↔ v.1 ⊆ 𝒳 := by
      constructor
      · intro h B hB
        exact h B hB
      · intro h B hB
        exact h hB
    by_cases h : v.1 ⊆ 𝒳
    · simp only [f, GasData.allowedWeight, if_pos (he.mpr h), if_pos h]
      rfl
    · simp only [f, GasData.allowedWeight, if_neg (fun h' => h (he.mp h')), if_neg h]
  change (∑' r, f (Sum.inl r)) + (∑' v, f (Sum.inr v)) = _
  rw [hr, hi]
  ring

end
end TiltedIsing.Impl.Interface
