-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarAnchorMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Anchor profiles for planar sourced children -/

public section

namespace TiltedIsing.Impl.RG

/-- The absolute anchor sum is a uniform pointwise majorant and carries
exactly the joint mass, including its original colour restriction. -/
theorem sourcedAnchorProfile_of_hasSum
    {Y X : Type*} (A : Y → X → ℝ) (hA : ∀ y t, 0 ≤ A y t) {M : ℝ}
    (h : HasSum (fun p : Y × X => A p.1 p.2) M) :
    (∀ y, Summable (A y)) ∧
      (∀ y t, A y t ≤ ∑' u, A y u) ∧
      HasSum (fun y => ∑' t, A y t) M := by
  obtain ⟨hrow, hsum⟩ := (summable_prod_of_nonneg (fun p => hA p.1 p.2)).mp h.summable
  refine ⟨hrow, fun y t => (hrow y).le_tsum t (fun u _ => hA y u), ?_⟩
  rw [← h.tsum_eq, h.summable.tsum_prod' hrow]
  exact hsum.hasSum

/-- A smaller spatial exponent inherits finiteness from the same
absolute planar norm at a larger exponent. -/
theorem planarSourcedJetRowNorm_mono_rate
    {m : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (σ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    planarSourcedJetRowNorm e K σ κ₁ ρ s ≤ planarSourcedJetRowNorm e K σ κ₂ ρ s := by
  unfold planarSourcedJetRowNorm
  refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun a =>
    ENNReal.tsum_le_tsum (fun x => ENNReal.ofReal_le_ofReal ?_)))
  gcongr

end TiltedIsing.Impl.RG
