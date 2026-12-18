-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.F54ReferenceRun
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.RouteBReferenceSampling
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceProbeTranslate

/-! # The lattice scalar Fourier phase in the rooted Item 5 coordinates -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet3

/-- Reflecting the height momentum converts the phase of the ordered edge
displacement to the phase on the native source anchors. -/
theorem routeB_heightPairPhase_eq_nativeAnchors
    (p : HeightTestPlane) (e₀ e₁ : CoefficientRgEdge) :
    heightTestPhase p (e₁.1 - e₀.1) =
      o4WardSamplingPhase (-packet8Refl p) (rgIntegerDisplacement (anchor e₀ - anchor e₁)) := by
  have ha (e : CoefficientRgEdge) : anchor e = (e.1.1, -e.1.2) := by
    have he : item5SourceAt (e.1.1, -e.1.2) e.2 = e := by
      rcases e with ⟨⟨u,v⟩, c⟩
      simp [item5SourceAt]
    rw [← item5SourceAt_anchor (e.1.1, -e.1.2) e.2, he]
  rw [ha e₀, ha e₁]
  unfold heightTestPhase heightTestAngle o4WardSamplingPhase
  congr 2
  simp [packet8Refl, rgIntegerDisplacement, momentumPairing]
  ring

/-- For an actual restored two-source placement, the native scalar phase
sees the difference of the two owner pivots plus the relative source
offsets. The common translation that pins the first source cancels. -/
theorem routeB_heightPairPhase_eq_rootedOffsets
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin 2 → Fin r)
    (u : ℤ × ℤ) (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner i)
    (x : {x : Fin r → ℤ × ℤ // x (owner 0) = 0}) (p : HeightTestPlane) :
    let e := ((item5PinnedBranchEquiv A pivot owner u).symm (z,x)).2.val
    heightTestPhase p ((e 1).1 - (e 0).1) =
      o4WardSamplingPhase (-packet8Refl p) (rgIntegerDisplacement
        ((x.val (owner 0) - x.val (owner 1)) +
          (anchor (item5BranchSourceOffsets z 0) - anchor (item5BranchSourceOffsets z 1)))) := by
  intro e
  have hAnchor (l : Fin 2) : anchor (e l) =
      anchor (item5BranchSourceOffsets z l) + item5BranchAbsolutePivot u z x (owner l) := by
    rw [show e l = _ from item5PinnedBranchEquiv_symm_source A pivot owner u z x l]
    exact item5SourceAt_anchor _ _
  rw [routeB_heightPairPhase_eq_nativeAnchors, hAnchor 0, hAnchor 1]
  congr 2
  unfold item5BranchAbsolutePivot
  abel

/-- The actual sampled Item 5 multiplier, summed over the native
difference of its two source anchors. -/
theorem routeB_item5Plane_eq_nativeAnchorSum
    {K : KernelChart} (v : ℂ) (X : Item5PrescribedExpansion K)
    (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ) :
    p180Item5Plane v X j i t k =
      ∑' y : ℤ × ℤ, o4WardSamplingPhase (-k) (rgIntegerDisplacement y) *
        p180Item5Kernel v X j i t (selectedPatchFourierCoord y) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := selectedPatchFourierCoord
      invFun := selectedPatchFourierCoord
      left_inv := by
        rintro ⟨u,w⟩
        simp [selectedPatchFourierCoord]
      right_inv := by
        rintro ⟨u,w⟩
        simp [selectedPatchFourierCoord] }
  let F (z : ℤ × ℤ) := heightTestPhase (packet8ReflInv k) (-z) * p180Item5Kernel v X j i t z
  change (∑' z, F z) = _
  rw [← e.tsum_eq F]
  apply tsum_congr
  intro y
  have hPin : ((0, i) : CoefficientRgEdge) = item5SourceAt 0 i := rfl
  have hOther : ((-e y, t) : CoefficientRgEdge) = item5SourceAt (-y) t := by
    rcases y with ⟨u,w⟩
    rfl
  have h := routeB_heightPairPhase_eq_nativeAnchors (packet8ReflInv k) (0,i) (-e y,t)
  rw [hPin, hOther, item5SourceAt_anchor, item5SourceAt_anchor, zero_sub, neg_neg,
    packet8Refl_packet8ReflInv] at h
  change heightTestPhase (packet8ReflInv k) (-e y - 0) = _ at h
  rw [sub_zero] at h
  exact congrArg (fun z => z * p180Item5Kernel v X j i t (e y)) h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
