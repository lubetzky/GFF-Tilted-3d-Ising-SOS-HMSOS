-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParameterPatterns
public import TiltedIsing.Impl.RG.MarkedActivitySize
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # From actual rooted pattern counts to infinite activity sums

Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. Bounds on the finite fibres imply summability over
the actual infinite planar pattern carrier. No summability or finiteness
assumption is added to the coefficient family.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Rooted fixed-size pattern counts and a size envelope control the
entire infinite activity sum. This helper retains the counting and
coefficient bounds as premises; source-node assembly must discharge them. -/
theorem firstPlanarRooted_sum_le_of_bounds (root : HexVertex)
    (family : RGPlanarPattern → Prop) (w : RGPlanarPattern → ℝ)
    (k : ℕ) (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) (hrq : r*q < 1)
    (hw : ∀ P, 0 ≤ w P)
    (hsupport : ∀ P, w P ≠ 0 →
      root ∈ rgPlanarPatternSupport P.1 ∧ family P ∧ k ≤ rgPlanarPatternSize P)
    (henvelope : ∀ P, w P ≤ q^rgPlanarPatternSize P)
    (hcount : ∀ m : ℕ, ((rgPlanarRootedPatterns root m family).ncard : ℝ) ≤ r^m) :
    Summable w ∧ ∑' P, w P ≤ (r*q)^k/(1-r*q) := by
  classical
  have hpartial (S : Finset RGPlanarPattern) : ∑ P ∈ S, w P ≤ (r*q)^k/(1-r*q) := by
    apply markedSize_sum_le_of_fiberBounds S rgPlanarPatternSize w k r q hr hq hrq
    · intro P _ hP
      exact (hsupport P hP).2.2
    · intro P _
      exact henvelope P
    · intro m
      let A := (S.filter (fun P => w P ≠ 0)).filter (fun P => rgPlanarPatternSize P = m)
      have hA : (A : Set RGPlanarPattern) ⊆ rgPlanarRootedPatterns root m family := by
        intro P hP
        obtain ⟨hPS,hsize⟩ := Finset.mem_filter.mp hP
        have hne := (Finset.mem_filter.mp hPS).2
        exact ⟨hsize,(hsupport P hne).2.1,(hsupport P hne).1⟩
      have hcard := Set.ncard_le_ncard hA (firstPlanarRootedPatterns_finite root m family)
      have hc : (A.card : ℝ) ≤ ((rgPlanarRootedPatterns root m family).ncard : ℝ) := by
        exact_mod_cast (show A.card ≤ (rgPlanarRootedPatterns root m family).ncard by
          simpa only [Set.ncard_coe_finset] using hcard)
      exact hc.trans (hcount m)
  exact ⟨summable_of_sum_le hw hpartial, Real.tsum_le_of_sum_le hw hpartial⟩

end TiltedIsing.Impl.RG
