-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMixedResummation
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Putting the two source labels in the first two slots -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 TwoBlock

/-- The two marked slots can be moved before the ordinary slots in the
mixed cumulant, preserving the same sign and ordinary-label factorial. -/
theorem wardGaussianCumulant_twoRoots_rotate {m n r : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X J K : GaussianExternalAlgebra m n)
    (hX : parityMap _ X = X) (hJ : parityMap _ J = J) (hK : parityMap _ K = K) :
    gaussianCovarianceJointCumulant C (Fin.lastCases K (Fin.lastCases J (fun _ : Fin r => X))) =
      gaussianCovarianceJointCumulant C (Fin.cons J (Fin.cons K (fun _ : Fin r => X))) := by
  let T := fun _ : Fin r => X
  let F : Fin (r+2) → GaussianExternalAlgebra m n :=
    Fin.cons (α := fun _ => GaussianExternalAlgebra m n) J (Fin.cons (α := fun _ => GaussianExternalAlgebra m n) K T)
  let M : Fin (r+2) → GaussianExternalAlgebra m n :=
    Fin.cons (α := fun _ => GaussianExternalAlgebra m n) K (Fin.snoc T J)
  let s := finRotate (r+2)
  have hF (i : Fin (r+2)) : parityMap _ (F i) = F i := by
    refine Fin.cases (motive := fun i => parityMap _ (F i) = F i) hJ (fun j => ?_) i
    refine Fin.cases (motive := fun j => parityMap _ (F j.succ) = F j.succ) hK (fun _ => hX) j
  have hm : M = F ∘ s := by
    exact (Fin.cons_snoc_eq_snoc_cons K T J).trans
      (Fin.snoc_eq_cons_rotate (Fin.cons (α := fun _ => GaussianExternalAlgebra m n) K T) J)
  have hlast (Y : GaussianExternalAlgebra m n) {j : ℕ} (Z : Fin j → GaussianExternalAlgebra m n) :
      Fin.lastCases Y Z = Fin.snoc (α := fun _ => GaussianExternalAlgebra m n) Z Y := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  rw [hlast, hlast, Fin.snoc_eq_cons_rotate]
  change gaussianCovarianceJointCumulant C (M ∘ s) = _
  rw [hm, Function.comp_assoc]
  exact referenceUV_gaussianCovarianceJointCumulant_equiv C F
    (fun i j => gaussianExternal_commute_of_parity (F i) (F j) (hF i)) (s.trans s)

end TiltedIsing.Impl.RG.Weak51.WardMerger
