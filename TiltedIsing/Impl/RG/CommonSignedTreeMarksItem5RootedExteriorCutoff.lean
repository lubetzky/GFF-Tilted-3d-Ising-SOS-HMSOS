-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorRestore

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

/-! # The original branching row with the restored cover and cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5PrimitivePrefix (fieldMarksIx)
open Item5RemainderSlot (trimOccurrenceMass)

private theorem probeMass_mul_weight {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (p : Item5RemainderSlot)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (E W : ENNReal) :
    X.sourceWickProbeMass Y F j false p v w (E * W) =
      E * X.sourceWickProbeMass Y F j false p v w W := by
  unfold Item5PrimitivePrefix.sourceWickProbeMass trimOccurrenceMass
  split_ifs <;> simp only [mul_assoc, mul_zero]

/-- Factor the outgoing engineering and jet weight out of the restored
probe. The probe with the joined cover uses the same gate and recursive
tuple, so either interaction-tag weight can be used without a new cutoff. -/
theorem rooted_probeMass_parent_weight_eq {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let a := (rootedEquiv (u := u) pivot).symm v
    let p := a.probeSlot
    let E := ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
      t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder p.legs)
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s p.endpointPositions)))
    ∀ i : (childFamily X Y j d a).Ix,
      X.sourceWickProbeMass Y F j false p ⟨fieldAddress d a, i⟩ w ((parent d a₀).weight κ b s t u) =
        E * X.sourceWickProbeMass Y F j false p ⟨fieldAddress d a, i⟩ w W := by
  intro a₀ a p E W i
  let g (weight : ENNReal) := X.sourceWickProbeMass Y F j false p ⟨fieldAddress d a, i⟩ w weight
  have hw := rooted_parent_weight_eq (D := D) d pivot v u κ b s t hb ht
  have hmove := congrArg g hw
  have hfactor := probeMass_mul_weight X Y F j p ⟨fieldAddress d a, i⟩ w E W
  with_reducible exact hmove.trans hfactor

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
