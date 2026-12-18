-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftSingleWeight

/-! # The quotient profile of a shifted sourced child -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Grouping a nonnegative child mass by the quotient of its anchor
preserves its joint mass in the relative configuration and anchor. -/
theorem sourcedAnchorProfile_hasSum_quotient
    {Y X Q : Type*} (π : X → Q) (A : Y → X → ℝ) (hA₀ : ∀ y x, 0 ≤ A y x)
    {M : ℝ} (hA : HasSum (fun p : Y × X => A p.1 p.2) M) :
    HasSum (fun p : Y × Q => ∑' x : {x : X // π x = p.2}, A p.1 x.val) M := by
  let pos (p : Y × X) := (p.1, π p.2)
  let e := Equiv.sigmaFiberEquiv pos
  let f (u : Σ p, {z // pos z = p}) := A u.2.val.1 u.2.val.2
  have hf : HasSum f M := e.hasSum_iff.mpr hA
  have hf₀ (u) : 0 ≤ f u := hA₀ _ _
  have h := (summable_sigma_of_nonneg hf₀).mp hf.summable
  have hsum : HasSum (fun p => ∑' z, f ⟨p, z⟩) M :=
    hf.tsum_eq ▸ (hf.summable.tsum_sigma ▸ h.2.hasSum)
  refine hsum.congr_fun fun p => ?_
  let e' : {z // pos z = p} ≃ {x : X // π x = p.2} :=
    { toFun := fun z => ⟨z.val.2, congrArg Prod.snd z.property⟩
      invFun := fun x => ⟨(p.1, x.val), Prod.ext rfl x.property⟩
      left_inv := fun z => Subtype.ext (Prod.ext (congrArg Prod.fst z.property).symm rfl)
      right_inv := fun _ => rfl }
  rw [← e'.tsum_eq (fun x => A p.1 x.val)]
  apply tsum_congr
  intro z
  change A p.1 z.val.2 = A z.val.1 z.val.2
  rw [congrArg Prod.fst z.property]

/-- For a sourced nonroot child, the shift-summed weighted kernel is
the sum over the quotient fibre of the original weighted planar kernel. -/
theorem sourcedShiftInput_weighted_norm_eq_quotientFiber
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ)
    (i : Fin (r + 1)) (hi : i ≠ root) (hm : m i ≠ 0)
    (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ)
    (t : ℤ × ℤ) :
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (sourcedNoSources i) (fun j => x j + t)))) *
      ‖sourcedShiftInput Γ a root e K κ s i β (fun j => x j + t)‖ =
      ∑' u : {u : ℤ × ℤ // (u : (ℤ × ℤ) ⧸ Γ) = (t : (ℤ × ℤ) ⧸ Γ)},
        Real.exp (κ * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => x j + u.val)))) * ‖K i β (fun j => x j + u.val)‖ := by
  rw [sourcedShiftInput_weighted_norm]
  let E : SourcedShiftSlot Γ root m i ≃
      {u : ℤ × ℤ // (u : (ℤ × ℤ) ⧸ Γ) = (t : (ℤ × ℤ) ⧸ Γ)} :=
    { toFun := fun γ => ⟨t - γ.val.val, QuotientAddGroup.eq_iff_sub_mem.mpr (by
        rw [show t - γ.val.val - t = -γ.val.val by abel]
        exact Γ.neg_mem γ.val.property)⟩
      invFun := fun u => ⟨⟨t - u.val, QuotientAddGroup.eq_iff_sub_mem.mp u.property.symm⟩,
        fun h => (h.elim hi hm).elim⟩
      left_inv := fun γ => Subtype.ext (Subtype.ext (sub_sub_cancel _ _))
      right_inv := fun u => Subtype.ext (sub_sub_cancel _ _) }
  rw [← E.tsum_eq]
  apply tsum_congr
  intro γ
  have he : (fun j => (x j + t) - γ.val.val) = fun j => x j + (E γ).val := by
    funext j
    change x j + t - γ.val.val = x j + (t - γ.val.val)
    abel
  rw [he]

end TiltedIsing.Impl.RG
