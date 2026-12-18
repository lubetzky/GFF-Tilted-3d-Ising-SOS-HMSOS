-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
public import TiltedIsing.Impl.Transfer.InterfaceStationarityReduction

/-! # Realizing diagonal-encoder patches

The actual diagonal encoder reads its base field from its own physical tiling
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The following conditional bridge isolates
the geometric embedding and finite-normalizer obligations. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal

/-- A diagonal history realizes its encoded base patch on its own torus, provided
its ball embeds and the restricted normalization is finite. -/
theorem interfaceKernelLaw_diagonal_realizable_of_embedded_finite {C₀ : ℕ}
    {n a c : ℕ+} (U : InterfacePerturbation C₀) (β : ℝ)
    (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
    (D : PhysicalInterfaceDiagonalHistory n a c) (hn : 3 ≤ (n : ℕ))
    (hA : ∀ x ∈ A, hexL1 x (⌊(0 : DiagonalPoint).1⌋, ⌊(0 : DiagonalPoint).2⌋) ≤
      ⌈3 * (r : ℝ)⌉ + 5)
    (hsmall : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (n : ℤ))
    (hf : let M := ((interfacePairEquiv n a c).symm D).1
      interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn M.1 M.2
        (interfacePerturbedRetainClosedContactInWindow U hn M.1 M.2 (interfaceReferenceSurface M)
          (sosTriangleBall n a c (flatTorusProjection n a c 0) r))
        (interfacePerturbedWindowFaces (interfaceReferenceSurface M)
          (sosTriangleBall n a c (flatTorusProjection n a c 0) r)) ≠ ⊤) :
    ∃ q : InterfaceKernelLawRealization U β margin A r
      ((interfaceKernelLawPatch margin A r).restrict (interfaceDiagonalEncode U β D).2),
      (q.n : ℕ) = n := by
  refine ⟨⟨n, a, c, hn, ((interfacePairEquiv n a c).symm D).1, ?_, hA, hsmall, hf⟩, rfl⟩
  rfl

/-- The consumer's good-window condition implies the geometric observation bound. -/
theorem interfaceKernelLaw_observation_bound_of_good (A : Finset (ℤ × ℤ)) (r : ℕ)
    (h : interfaceKernelLawGood A r) :
    ∀ x ∈ A, hexL1 x (⌊(0 : DiagonalPoint).1⌋, ⌊(0 : DiagonalPoint).2⌋) ≤
      ⌈3 * (r : ℝ)⌉ + 5 := by
  intro x hx
  have hh := h x hx
  have hceil : ⌈3 * (r : ℝ)⌉ = 3 * (r : ℤ) := by
    exact_mod_cast (Int.ceil_intCast (3 * (r : ℤ)))
  simp only [Prod.fst_zero, Prod.snd_zero, Int.floor_zero, hexL1, sub_zero, hceil]
  have hnon : 0 ≤ |x.1| + |x.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  omega

/-- At sufficiently large inverse temperature the actual diagonal encoder's
patch is realized on its own torus whenever the observation ball embeds. -/
theorem interfaceKernelLaw_diagonal_realizable_of_embedded {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a c : ℕ+}
      (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
      (D : PhysicalInterfaceDiagonalHistory n a c) (hn : 3 ≤ (n : ℕ))
      (hg : interfaceKernelLawGood A r)
      (hsmall : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (n : ℤ)),
      ∃ q : InterfaceKernelLawRealization U β margin A r
        ((interfaceKernelLawPatch margin A r).restrict (interfaceDiagonalEncode U β D).2),
        (q.n : ℕ) = n := by
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedKernelSummability U
  refine ⟨β₀, ?_⟩
  intro β hβ n a c margin A r D hn hg hsmall
  apply interfaceKernelLaw_diagonal_realizable_of_embedded_finite U β margin A r D hn
    (interfaceKernelLaw_observation_bound_of_good A r hg) hsmall
  let M := ((interfacePairEquiv n a c).symm D).1
  apply hβ₀ β hβ hn M.1 M.2
  intro q hq
  have hq' := (Finset.mem_filter.mp hq).1
  simpa [interfacePositiveBudgetReferencePatch] using hq'

end TiltedIsing.Impl.Interface
