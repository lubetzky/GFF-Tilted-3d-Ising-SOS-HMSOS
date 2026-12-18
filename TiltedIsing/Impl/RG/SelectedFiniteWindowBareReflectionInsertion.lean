-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionRoles
import TiltedIsing.Impl.RG.FirstTreesOccurrenceRelabelling
import all TiltedIsing.Impl.RG.SelectedFiniteWindowBareChiralitySwap

/-! # Original quartic insertions under chirality exchange -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The chirality exchange permutes the original two complete density
blocks with positive sign. This identity holds for the actual insertion
with arbitrary generators, including repeated physical labels. -/
theorem finiteWindow_bareReflection_insertion {r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (v : ReferenceUVBareSlot r 0 → M) (i : Fin (r+0)) :
    let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r 0)
    A.insertion (v ∘ finiteWindow_bareReflectionEnum r) i = A.insertion v i := by
  intro A
  let E := jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)
  have hi : i.val < r := by simpa using i.isLt
  have hd : referenceUV_bareDegree r 0 i = 4 := by simp [referenceUV_bareDegree, hi]
  let p : Fin 4 → M := fun j => v (E ⟨i,j.cast hd.symm⟩)
  have hE (j : Fin 4) : finiteWindow_bareReflectionEnum r (E ⟨i,j.cast hd.symm⟩) =
      E ⟨i,(finiteWindow_bareDensitySwap j).cast hd.symm⟩ := by
    change E (finiteWindow_bareChiralitySwapSlots r (E.symm (E ⟨i,j.cast hd.symm⟩))) = _
    rw [E.symm_apply_apply]
    unfold finiteWindow_bareChiralitySwapSlots
    simp only [Equiv.sigmaCongrRight_apply, Equiv.trans_apply, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self]
  have hProd (F : ReferenceUVBareSlot r 0 → M) :
      A.insertion F i = ExteriorAlgebra.ιMulti ℂ 4 (fun j : Fin 4 => F (E ⟨i,j.cast hd.symm⟩)) := by
    simp only [A, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, List.map_ofFn, Function.comp_def]
    congr 1
    exact List.ofFn_congr hd _
  rw [hProd, hProd]
  simp only [Function.comp_apply, hE]
  change ExteriorAlgebra.ιMulti ℂ 4 (p ∘ finiteWindow_bareDensitySwap) =
    ExteriorAlgebra.ιMulti ℂ 4 p
  simpa only [finiteWindow_bareDensitySwap_sign, one_smul] using
    (ExteriorAlgebra.ιMulti ℂ 4).map_perm p finiteWindow_bareDensitySwap

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
