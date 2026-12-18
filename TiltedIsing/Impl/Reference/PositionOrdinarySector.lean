-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import all TiltedIsing.Impl.Reference.PositionPlaneTrack

/-! # Independence of the ordinary position shell from the marked input -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed ordinary Taylor amplitudes use only ordinary incoming words. -/
theorem nativePositionShellTaylorContacts_zero_congr
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry) (trim : NativePositionTrimGeometry)
    (d ζ : ℂ) (U V : NativePositionWords labels)
    (h : U 0 = V 0) (l : NativePositionLocalLabel 0) :
    nativePositionShellTaylorContacts labels geometry trim d ζ U 0 l =
      nativePositionShellTaylorContacts labels geometry trim d ζ V 0 l := by
  have hAll : ∀ m : Fin 2, m = 0 → U m = V m := by
    rintro m rfl
    exact h
  simp only [nativePositionShellTaylorContacts]
  have hWick (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (fun i => U _ (p i)) = (fun i => V _ (p i)) :=
    funext fun i => congrFun (hAll _ (tupleSector_zero i)) _
  simp only [h, hWick]

/-- The ordinary torus rows, including the Taylor contacts and kinetic
subtraction, use only the ordinary incoming words. -/
theorem nativePositionShellRowsT_withContacts_zero_congr
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U V : NativePositionWords labels) (h : U 0 = V 0) :
    nativePositionShellRowsT_withContacts labels D g j L U 0 =
      nativePositionShellRowsT_withContacts labels D g j L V 0 := by
  have hAll : ∀ m : Fin 2, m = 0 → U m = V m := by
    rintro m rfl
    exact h
  funext l
  cases l with
  | carry i b =>
    simp only [nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
      nativePositionShellRowsT, nativePositionShellCoefficients, h]
    rfl
  | wick r p K hK b =>
    have hp : (fun i => U _ (p i)) = (fun i => V _ (p i)) :=
      funext fun i => congrFun (hAll _ (tupleSector_zero i)) _
    simp only [nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
      nativePositionShellRowsT, nativePositionShellCoefficients, hp]
    rfl
  | contact l =>
    simp only [nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
      nativePositionShellRowsT, nativePositionShellCoefficients, nativePositionContactAtoms,
      nativePositionShellTaylorContacts_zero_congr labels _ _ _ _ U V h]
    rfl

end TiltedIsing.Impl.Reference.Packet7R1
