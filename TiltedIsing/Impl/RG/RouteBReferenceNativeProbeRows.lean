-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInsertion
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.PositionUndividedKinetic

/-! # Signed finite-density test of neutral receiving rows -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The same-chirality native probe is a signed neutral coordinate at
each available mode. The sign follows the actual exterior basis order
for either chirality. -/
theorem routeB_nativeDiagonalProbe_eq_neutralCoord (c L T : ℝ)
    (n : ℤ × ℤ) (w : ℤˣ) (hn : n ∈ irModes c L) :
    let p := irEquiv c L (⟨n, hn⟩, w)
    let u : Finset (Fin (4 * irDim c L)) := {phiIdx p true, phiIdx p false}
    u.Nonempty ∧
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) ∧
      nativeSourceProbe c L n w w =
        ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1)) •
          (basis _).coord u := by
  classical
  intro p u
  exact ⟨by simp [u], nativeCenteredRetainedTranslation_phiPair_neutral c L T p, by
    simp only [nativeSourceProbe, dite_eq_left hn]
    rfl⟩

/-- A signed expansion on the neutral receiving coordinates gives the
finite native diagonal probe sum in its uncalibrated units. -/
theorem routeB_nativeDiagonalProbe_hasSum_of_neutralRows
    {I : Type*} (c L T : ℝ) (n : ℤ × ℤ) (w : ℤˣ)
    (F : I → Alg (irDim c L)) (Y : Alg (irDim c L))
    (hRows : ∀ u : Finset (Fin (4 * irDim c L)), u.Nonempty →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      HasSum (fun i => (basis _).coord u (F i)) ((basis _).coord u Y)) :
    HasSum (fun i => nativeSourceProbe c L n w w (F i)) (nativeSourceProbe c L n w w Y) := by
  classical
  by_cases hn : n ∈ irModes c L
  · obtain ⟨hu, hneutral, hProbe⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L T n w hn
    rw [hProbe]
    simpa only [LinearMap.smul_apply, smul_eq_mul] using (hRows _ hu hneutral).mul_left _
  · simpa only [nativeSourceProbe, dite_eq_right hn, LinearMap.zero_apply] using
      (hasSum_zero : HasSum (fun _ : I => (0 : ℂ)) 0)

end TiltedIsing.Impl.Reference.Packet7R1
