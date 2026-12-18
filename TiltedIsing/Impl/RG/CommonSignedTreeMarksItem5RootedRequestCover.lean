-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestTuple

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickUngated

/-! # The joined cover on the original rooted branch columns -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5RemainderSlot (trimOccurrenceMass)

/-- Bound an original column by its restored child mass with the joined
cover. The exterior factorial and the outgoing engineering and jet
weight remain outside the child mass. -/
theorem originalColumn_row_le_rootedRequest_cover {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (F : Item5Cutoff)
    (weight : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let a := (rootedEquiv (u := u) pivot).symm v
    ∀ w₀ : (childFamily X Y j d a₀).Ix,
      let p := a.probeSlot
      let w := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0) w₀
      let moved := fun i => rootedRequestEquiv X Y j d pivot v u i (w i)
      let w' := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v u).symm moved
      let E := ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
        t ^ (-engineeringDimension p.degree p.word.length) * t ^ jetWordOrder p.legs)
      let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s p.endpointPositions)))
      item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
        (D.item5PositiveAddressTransport.wick X Y j false m) F weight κ b s t u
        (originalColumn X Y j d a₀ w₀) ≤
      (d.external.factorial : ENNReal)⁻¹ * E *
        trimOccurrenceMass (childFamily X Y j d a) F weight W w' := by
  intro a₀ a w₀ p w moved w' E W
  have hrow := originalColumn_row_eq_rootedRequest X Y j d pivot v u w₀ F weight κ b s t
  have hfactor := rooted_probeMass_parent_weight_eq X Y F j d pivot v u weight κ b s t hb ht w'
  have hchild := X.sourceWickProbeMass_le_child Y j false F p ⟨fieldAddress d a, w'⟩ weight W
  unfold Item5PrimitivePrefix.sourceWickProbeChildMass at hchild
  have join {r c f e g z : ENNReal}
      (h₁ : r = f * c) (h₂ : c = e * g) (h₃ : g ≤ z) : r ≤ f * e * z := by
    rw [h₁, h₂, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right h₃ e) f
  with_reducible exact join hrow hfactor hchild

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
