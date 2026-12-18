-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGas
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRetainedSlots
import TiltedIsing.Impl.Sos.PlanarHistoryFootprints

/-! # Intrinsic owner-indexed retained slots on the planar lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {φ : PlanarFootprintReference}

/-- The sorting direction of an actual planar owner. -/
def auxiliaryLiftFirstPlanarOwnerDirection (H : InterfaceFinitePlanarHistory φ)
    (d : AuxiliaryLiftFirstPlanarOwner H) : Fin 3 :=
  d.elim (fun x => x.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)

/-- The retained planar incidences are the outer collars, the common
oriented faces of the inner collars, and the assigned vertical collars.
The collars are formed within each actual support component. -/
def auxiliaryLiftFirstPlanarRetainedOwnerFaces (H : InterfaceFinitePlanarHistory φ) :
    AuxiliaryLiftFirstPlanarOwner H → Set OrientedReferenceFace
  | .inl (.inl a) => H.lower.outerFootprint a
  | .inl (.inr a) => H.lower.innerFootprint a ∩ orientedReferenceFaces φ.spin
  | .inr a => H.assignedFootprint (.inr a)

/-- The actual planar owner masks are finite, including in the absence
of any periodic extension of the surrounding reference. -/
theorem auxiliaryLiftFirstPlanarRetainedOwnerFaces_finite (H : InterfaceFinitePlanarHistory φ)
    (d : AuxiliaryLiftFirstPlanarOwner H) :
    (auxiliaryLiftFirstPlanarRetainedOwnerFaces H d).Finite := by
  rcases d with (a | a) | a
  · exact H.lower.outerFootprint_finite a
  · exact (H.lower.innerFootprint_finite a).subset Set.inter_subset_left
  · exact sosSmallLocality_axisReferenceFootprint_finite 2 φ.spin (φ.ends 2) _
      (sosSmallLocality_nbhd2_finite _ (planarHistory_defectSupport_finite a.val.val 2))

/-- The entire dot or wall slice at a slot of a single planar owner. -/
def auxiliaryLiftFirstPlanarRetainedSlot (H : InterfaceFinitePlanarHistory φ)
    (d : AuxiliaryLiftFirstPlanarOwner H) (j : Square × Fin 3) : Set OrientedReferenceFace :=
  {q ∈ auxiliaryLiftFirstPlanarRetainedOwnerFaces H d |
    auxiliaryLiftFirstPlanarFaceIndex (auxiliaryLiftFirstPlanarOwnerDirection H d) q = j}

/-- Long slots retain their owner even when several owners have coinciding
rows. The lower bound on the size excludes empty slots. -/
abbrev AuxiliaryLiftFirstPlanarOwnerLongSlots (H : InterfaceFinitePlanarHistory φ)
    (d : AuxiliaryLiftFirstPlanarOwner H) (L : ℕ) :=
  {j : Square × Fin 3 // L ≤ (auxiliaryLiftFirstPlanarRetainedSlot H d j).ncard}

instance auxiliaryLiftFirstPlanarOwnerLongSlots_finite (H : InterfaceFinitePlanarHistory φ)
    (d : AuxiliaryLiftFirstPlanarOwner H) (L : ℕ) [NeZero L] :
    Finite (AuxiliaryLiftFirstPlanarOwnerLongSlots H d L) := by
  let D := auxiliaryLiftFirstPlanarRetainedOwnerFaces H d
  let index := auxiliaryLiftFirstPlanarFaceIndex (auxiliaryLiftFirstPlanarOwnerDirection H d)
  have hD : (index '' D).Finite := (auxiliaryLiftFirstPlanarRetainedOwnerFaces_finite H d).image index
  refine Set.Finite.to_subtype (hD.subset fun j hj => ?_)
  change L ≤ (auxiliaryLiftFirstPlanarRetainedSlot H d j).ncard at hj
  have h0 : L ≠ 0 := NeZero.ne L
  obtain ⟨q, hq, he⟩ := Set.nonempty_of_ncard_ne_zero
    (show (auxiliaryLiftFirstPlanarRetainedSlot H d j).ncard ≠ 0 from by omega)
  exact ⟨q, hq, he⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (T : Finset (HexVertex × HexVertex))

/-- The row candidates of the actual window configuration retain the
supported block, its original owner, and its complete long slot. Reference
marks and interaction marks contribute mass and tiles through the gas, and
supply no owner rows. -/
abbrev AuxiliaryLiftFirstPlanarLongSlots (t : ℝ)
    (g : (auxiliaryLiftFirstPlanarWindowGas U φ T t).Config) (L : ℕ) :=
  Σ (B : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)),
    Σ d : AuxiliaryLiftFirstPlanarOwner B.val.val.val,
      AuxiliaryLiftFirstPlanarOwnerLongSlots B.val.val.val d L

instance auxiliaryLiftFirstPlanarLongSlots_finite (t : ℝ)
    (g : (auxiliaryLiftFirstPlanarWindowGas U φ T t).Config) (L : ℕ) [NeZero L] :
    Finite (AuxiliaryLiftFirstPlanarLongSlots U T t g L) := by
  unfold AuxiliaryLiftFirstPlanarLongSlots AuxiliaryLiftFirstPlanarOwner SosFinitePlanarHistory.Defect
  infer_instance

end
end TiltedIsing.Impl.RG
