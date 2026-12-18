-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.PlaneGradedEmbedding

/-! # Relabeling the ordinary signed Taylor contacts -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A sectorwise label map that is bijective in sector zero preserves
the signed ordinary Taylor contacts. Each ordinary Wick tuple uses only
ordinary labels, so the marked-sector map needs no surjectivity. -/
theorem nativePositionShellTaylorContacts_zero_pullback
    {I J : Fin 2 → Type*} (A : NativePositionWordLabels J) (e : ∀ m, I m → J m)
    (he : Function.Bijective (e 0))
    (geometry : NativePositionShellGeometry) (trim : NativePositionTrimGeometry)
    (d ζ : ℂ) (U : NativePositionWords A) (l : NativePositionLocalLabel 0) :
    nativePositionShellTaylorContacts A geometry trim d ζ U 0 l =
      nativePositionShellTaylorContacts (A.pullback e) geometry trim d ζ
        (fun m i => U m (e m i)) 0 l := by
  classical
  have hSector (r : ℕ) (k : Fin (r+1)) : nativePositionTupleSector (0 : Fin 2) k = 0 := by
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  let ordinaryLabels := Equiv.ofBijective (e 0) he
  let tuples (r : ℕ) : NativePositionShellTuple I 0 r ≃ NativePositionShellTuple J 0 r :=
    Equiv.piCongrRight fun k => Equiv.ofBijective (e (nativePositionTupleSector 0 k))
      (by rw [hSector]; exact he)
  unfold nativePositionShellTaylorContacts
  refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
  · exact (ordinaryLabels.tsum_eq (_ : J 0 → ℂ)).symm
  · apply tsum_congr
    intro r
    exact ((tuples r).tsum_eq (_ : NativePositionShellTuple J 0 r → ℂ)).symm

/-- The ordinary finite-period shell rows retain their signed measures
under the same relabeling, including the subtracted kinetic contact. -/
theorem nativePositionShellRowsT_withContacts_zero_pullback
    {I J : Fin 2 → Type*} (A : NativePositionWordLabels J) (e : ∀ m, I m → J m)
    (he : Function.Bijective (e 0))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords A)
    (l : NativePositionShellLabel (A.pullback e) (C := NativePositionLocalLabel) 0) :
    HEq (nativePositionShellRowsT_withContacts A D g j L U 0 (nativePositionShellLabelMap A e l))
      (nativePositionShellRowsT_withContacts (A.pullback e) D g j L
        (fun m i => U m (e m i)) 0 l) := by
  cases l with
  | carry i b => rfl
  | wick r p K hK b => rfl
  | contact l =>
    simp only [nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
      nativePositionShellRowsT, nativePositionShellLabelMap, nativePositionShellCoefficients,
      nativePositionContactAtoms, nativePositionShellTaylorContacts_zero_pullback A e he]
    rfl

end TiltedIsing.Impl.Reference.Packet7R1
