-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFieldPermute
import TiltedIsing.Impl.RG.JetKernelTreeOccurrenceReindex
import TiltedIsing.Impl.Reference.PlaneWordSign

/-! # Signs of the field and matching reindexing -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Sorting changes the occurrence sign and the matching sign by reciprocal
factors. Their product transports with the product of the local field signs. -/
theorem routeB_scalarAllocation_permutedWickSign
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) :
    let t := s.permuteScalarFields π
    let τ := routeBScalarAllocationMatchingPermEquiv s π σ
    (selectedPlaneOccurrenceFamily t).wickSign * (τ.sign : ℂ) =
      (∏ v, ((π v).sign : ℂ)) * ((selectedPlaneOccurrenceFamily s).wickSign * (σ.sign : ℂ)) := by
  classical
  intro t τ
  let e := (slotEnum s.q 0).symm.trans (s.pick.trans (jetKernelOneStepInputEnum s.fields))
  let π' := Equiv.Perm.sigmaCongrRight π
  let p := (jetKernelOneStepInputEnum s.fields).permCongr π'
  let b := (s.scalarFieldCutSorts π).1
  let w := (s.scalarFieldCutSorts π).2
  let sort := slotPerm b w (1 : Equiv.Perm (Fin 0))
  let E := sort.trans (e.symm.permCongr p)
  have hEnum : E.trans e =
      (slotEnum s.q 0).symm.trans (t.pick.trans (jetKernelOneStepInputEnum s.fields)) := by
    apply Equiv.ext
    intro i
    obtain ⟨k, rfl⟩ := (slotEnum s.q 0).surjective i
    change e (e.symm (p (e (sort (slotEnum s.q 0 k))))) = _
    rw [Equiv.apply_symm_apply]
    simp only [e, p, sort, π', Equiv.trans_apply, slotPerm_slotEnum, Equiv.symm_apply_apply,
      Equiv.permCongr_apply]
    change _ = (jetKernelOneStepInputEnum s.fields) (t.pick ((slotEnum s.q 0).symm (slotEnum s.q 0 k)))
    rw [Equiv.symm_apply_apply]
    rfl
  let A := selectedPlaneOccurrenceFamily s
  have hA : selectedPlaneOccurrenceFamily t = firstTreeOccurrenceRelabel A E := by
    change firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily s.fields)
      ((slotEnum s.q 0).symm.trans (t.pick.trans (jetKernelOneStepInputEnum s.fields))) = _
    rw [← hEnum]
    cases h : jetKernelOneStepInputFamily s.fields
    simp only [A, selectedPlaneOccurrenceFamily, firstTreeOccurrenceRelabel, h, e,
      List.map_map, Function.comp_def, Equiv.symm_trans, Equiv.trans_apply]
    rfl
  have hSign : (Equiv.Perm.sign E) = ((∏ v, (π v).sign) * (b.sign * w.sign)) := by
    change Equiv.Perm.sign ((e.symm.permCongr p) * sort) = _
    rw [map_mul, Equiv.Perm.sign_permCongr, sign_slotPerm, Equiv.Perm.sign_one, mul_one]
    rw [Equiv.Perm.sign_permCongr]
    have hLocalSign : Equiv.Perm.sign π' = ∏ v, (π v).sign := by
      convert sign_sigmaCongrRight π <;> apply Subsingleton.elim
    rw [hLocalSign]
  have hτ : τ.sign = (b.sign * w.sign)⁻¹ * σ.sign := by
    change Equiv.Perm.sign (b.symm * σ * w) = _
    have hInv (p : Equiv.Perm (Fin s.q)) : p.sign⁻¹ = p.sign :=
      (map_inv Equiv.Perm.sign p).symm.trans (Equiv.Perm.sign_inv p)
    rw [map_mul, map_mul, Equiv.Perm.sign_symm, mul_inv_rev, hInv, hInv]
    ac_rfl
  have hCoeff : ((Equiv.Perm.sign E) : ℂ) * (τ.sign : ℂ) =
      (∏ v, ((π v).sign : ℂ)) * (σ.sign : ℂ) := by
    have h : (Equiv.Perm.sign E) * τ.sign = (∏ v, (π v).sign) * σ.sign := by
      rw [hSign, hτ]
      group
    simpa only [Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod] using
      congrArg (fun u : ℤˣ => (u : ℂ)) h
  have hWick :
      (selectedPlaneOccurrenceFamily t).wickSign =
        ((Equiv.Perm.sign E) : ℂ) * A.wickSign :=
    (congrArg (fun F : GaussianOccurrenceFamily (Fin (s.r+1)) (s.q+s.q+0) => F.wickSign) hA).trans
      (jetKernelTree_wickSign_relabel (n := 0) A E)
  calc
    _ = (((Equiv.Perm.sign E) : ℂ) * A.wickSign) * (τ.sign : ℂ) :=
      congrArg (fun z : ℂ => z * (τ.sign : ℂ)) hWick
    _ = (((Equiv.Perm.sign E) : ℂ) * (τ.sign : ℂ)) * A.wickSign := by ring
    _ = _ := by rw [hCoeff]; ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
