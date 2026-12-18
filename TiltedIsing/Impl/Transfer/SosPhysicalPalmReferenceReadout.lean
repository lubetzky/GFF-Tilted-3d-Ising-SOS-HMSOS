-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitPalm
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomPatchAgreement
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCanonicalRealization

/-! # The SOS Palm reference on each complete Gibbs atom -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Apply the horizontal Palm section to the already sorted
SOS reference, keeping the common physical origin. -/
def sosPhysicalPalmAtomSection {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) : PhysicalPalmSection n Θ₁ Θ₂ := by
  let T := physicalSosPalmCommonRoot S
  let H := physicalSosFinalClass T.val
  have hH : rootingT1Height H.val = H.val :=
    physicalSosHeight_eq_of_graph_eq _ _
      ((physicalPalm_reference_graph H).symm.trans (physicalSosFinal_fixed T.val))
  exact ⟨H, by rw [hH]; exact T.property⟩

/-- The unfolded plane matching of the actual final sorted reference of
a common-rooted SOS atom (§6.4 [`sec:sos-physical-limit`]). -/
def sosPhysicalPalmAtomMatching {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) : PlaneHoneycombMatching :=
  hmsosPalmSectionMatching (sosPhysicalPalmAtomSection S)

private theorem referenceHeight_eq_of_nativeSpin (σ : Cube → Bool)
    (H : HexCoord → ℤ)
    (hspin : (fun c => σ (c + (1,1,1))) = occupiedCubeConfiguration H) (z : HexCoord) :
    charge (column σ (z + (1,1))) - 1 = H z := by
  have hcol : column σ (z+(1,1)) = (fun k => decide (k < H z + 1)) := by
    funext k
    have h := congrFun hspin (z.1,z.2,k-1)
    change σ (z.1+1,z.2+1,k-1+1) = decide (k-1 < H z) at h
    simp only [sub_add_cancel] at h
    change σ (z.1+1,z.2+1,k) = _
    rw [h]
    exact Bool.decide_congr (by omega)
  rw [hcol, charge_graphColumn, add_sub_cancel_right]

private theorem sosPhysicalTripleOfAtom_reference {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    sosPhysicalTripleOfAtom S 2 = (sosPhysicalPalmAtomSection S).val.val := by
  let T := (physicalSosPalmCommonRoot S).val.val
  change physicalSosHistoryHeights T 2 = physicalSosFinalHeight T
  simp only [physicalSosHistoryHeights, physicalSosFinalHeight, Fin.reduceEq, if_false]

/-- Decoding the matching at its horizontal face gives exactly the
reference coordinate of the complete physical SOS triple. -/
theorem sosPhysicalPalmAtomMatching_referenceHeight {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    physicalPalmReferenceHeight (sosPhysicalPalmAtomMatching S) = sosPhysicalTripleOfAtom S 2 := by
  rw [sosPhysicalTripleOfAtom_reference]
  funext z
  exact referenceHeight_eq_of_nativeSpin _ _
    ((hmsosPalmSectionMatching_reference (sosPhysicalPalmAtomSection S)).symm.trans
      (physicalSosFinal_fixed (physicalSosPalmCommonRoot S).val)) z

/-- Projecting the actual common-root reference to its matching
forgets only the common diagonal lift, for every SOS Gibbs atom. -/
theorem sosPhysicalRootDiagonalObservation_referenceMatching {n Θ₁ Θ₂ : ℕ+}
    {Decoration : Type*} (observe : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    (sosPhysicalRootDiagonalObservation observe S).1 =
      hmsosRawMatchingObservation (sosPhysicalPalmAtomMatching S) := by
  let T := (physicalSosPalmCommonRoot S).val
  let q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ T
  obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq q).symm
  have hk' : q.out.val = physicalHmsosTranslate (k,k,k) T.val :=
    congrArg Subtype.val hk
  have hr : physicalSosFinalHeight q.out.val =
      physicalHmsosTranslate (k,k,k) (physicalSosFinalHeight T.val) := by
    rw [hk', physicalSosFinal_translate T]
  have hs : occupiedCubeConfiguration (physicalSosFinalHeight q.out.val) =
      sosLocalitySpinShift (-k,-k,-k) (occupiedCubeConfiguration (physicalSosFinalHeight T.val)) := by
    rw [hr]
    funext c
    simp [occupiedCubeConfiguration, physicalHmsosTranslate, sosLocalitySpinShift,
      Prod.add_def, ← sub_eq_add_neg]
    exact Bool.decide_congr (by omega)
  funext e
  change decide (e ∈ surfacePlaquetteImage (occupiedCubeConfiguration
    (physicalSosFinalHeight q.out.val))) =
      decide (e ∈ surfacePlaquetteImage (matchingSurface (sosPhysicalPalmAtomMatching S)))
  rw [hs, sosLocalitySpinShift_surfaceImage_diagonal, ← physicalSosFinal_fixed T]
  have href := hmsosPalmSectionMatching_reference (sosPhysicalPalmAtomSection S)
  change rootingT1Config (physicalSosFinalHeight T.val) =
    sosLocalitySpinShift (1,1,1) (matchingSurface (sosPhysicalPalmAtomMatching S)) at href
  rw [href, sosLocalitySpinShift_surfaceImage_diagonal]

end
end TiltedIsing.Impl.Transfer
end
