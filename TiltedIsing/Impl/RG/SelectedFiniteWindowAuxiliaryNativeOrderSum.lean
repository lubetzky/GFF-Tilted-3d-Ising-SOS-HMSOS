-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeKineticRead
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticArity
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedCenteredKinetic

/-! # Signed native first kinetic order on the auxiliary reader -/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem nativeFirstKineticTest_eq_stepLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (n : ℕ)
    (hMode : ∀ q ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ)),
      q ∈ irModes (packet7InitialRadius D) L) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let z := nativeStepRatio D g 0
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 n) =
      nativeKineticTestTwo c L (stepLogCoefficient (nativeReceivingCovariance D g L 0)
        (substitute J) n) := by
  intro c Q z J
  have hm (q : ℤ × ℤ) (hq : q ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ))) :=
    (nativeCenteredLogCoefficient_mode_eq_localizedKinetic D g 1 L 0 0 0 n q
      ((Finset.mem_filter.mp (hMode q hq)).2.le.trans_eq (by simp))).2
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hm (0,0) (by simp), hm (0,-1) (by simp), hm (-1,0) (by simp), hm (-1,-1) (by simp)]
  simp only [J, zero_mul, add_zero, mul_one, gmt20NativePotential]
  rfl

/-- The auxiliary kinetic reader sums to the native first-shell stencil
when its incoming words reconstruct the native prepared interaction. -/
theorem selectedAuxiliaryKineticOrder_hasSum_of_nativeCoordinates
    {I : Type*} {f : I → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VM (f i) 0) [∀ i, IsFiniteMeasure (U i).variation]
    (hMode : ∀ q ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ)),
      q ∈ irModes (packet7InitialRadius D) L) (r : ℕ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
    let z := nativeStepRatio D g 0
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    let Y i := nativeCenteredPairedWord c L T a (β i) (U i)
    (∀ u, Summable (fun i => ‖(basis _).coord u (Y i)‖)) →
    (∀ u, HasSum (fun i => (basis _).coord u (Y i)) ((basis _).coord u J)) →
    HasSum (fun p : Fin (r+1) → I =>
      selectedAuxiliaryBareWordKineticRead D ⟨L,hL⟩ z
        (fun k => β (p k)) (fun k => U (p k)))
      (nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (r+1))) := by
  intro c T Q a z J Y hAbs hSigned
  letI periodPositive : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have h := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    f c L T a β U (nativeReceivingCovariance D g L 0)
    (nativeKineticTestTwo c L) J (r+1) hAbs hSigned
  rw [nativeFirstKineticTest_eq_stepLog D g L (r+1) hMode]
  refine h.congr_fun fun p => ?_
  exact (selectedAuxiliaryBareWordKineticRead_eq_nativeOrdinaryKineticWord D g L hL
    (fun k => β (p k)) (fun k => U (p k)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
