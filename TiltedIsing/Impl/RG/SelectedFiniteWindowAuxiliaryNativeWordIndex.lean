-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries

/-! # The same signed word index in the two kinetic series -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.Packet7R1

/-- The bare order and both kinetic chiralities are identified with the
native incoming-series index. The two realizations use the same even
exterior degree and the same ordered colours. -/
@[expose] def auxiliaryCompensatedWordNativeEquiv :
    AuxiliaryCompensatedWord ≃ NativeCenteredZeroIndex := by
  let e : ℕ ≃ {f : ℕ // 2 ≤ f ∧ Even f} := {
    toFun k := ⟨2*(k+1),by omega,even_two_mul _⟩
    invFun f := f.val/2-1
    left_inv k := by
      change (2*(k+1))/2-1 = k
      omega
    right_inv f := by
      apply Subtype.ext
      obtain ⟨j,hj⟩ := f.property.2
      have hf₁ := f.property.1
      change 2*(f.val/2-1+1) = f.val
      omega
    }
  exact Equiv.sumCongr (Equiv.sigmaCongr e (fun _ => Equiv.refl _)) (Equiv.refl _)

@[simp] theorem nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv
    (p : AuxiliaryCompensatedWord) :
    nativeCenteredZeroDegree (auxiliaryCompensatedWordNativeEquiv p) =
      auxiliaryCompensatedDegree p := by
  cases p <;> rfl

theorem nativeCenteredZeroColors_auxiliaryCompensatedWordNativeEquiv
    (p : AuxiliaryCompensatedWord) (j : Fin (auxiliaryCompensatedDegree p)) :
    nativeCenteredZeroColors (auxiliaryCompensatedWordNativeEquiv p)
      (Fin.cast (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv p).symm j) =
        auxiliaryCompensatedColors p j := by
  cases p <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
