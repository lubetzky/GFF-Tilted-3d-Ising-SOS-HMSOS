-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRealization

/-! # Eventual realizability for the diagonal encoder

The encoder reads the reference tiling on its own torus (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The observation ball embeds once the period is large. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical ENNReal

/-- At large inverse temperature and eventually in the period, every diagonal
history realizes its encoded patch on its own torus. -/
theorem interfaceKernelLaw_diagonal_realizable_eventually {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ),
      interfaceKernelLawGood A r → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (N a c : ℕ+), (N : ℕ) = n →
      ∀ D : PhysicalInterfaceDiagonalHistory N a c,
        ∃ q : InterfaceKernelLawRealization U β margin A r
          ((interfaceKernelLawPatch margin A r).restrict (interfaceDiagonalEncode U β D).2),
          (q.n : ℕ) = n := by
  obtain ⟨β₀, hβ₀⟩ := interfaceKernelLaw_diagonal_realizable_of_embedded U
  refine ⟨β₀, ?_⟩
  intro β hβ margin A r hg
  let bound : ℕ := Int.toNat (2 * (⌈3 * (r : ℝ)⌉ + 5)) + 4
  filter_upwards [Filter.eventually_ge_atTop bound] with n hn N a c hN D
  have hceil : ⌈3 * (r : ℝ)⌉ = 3 * (r : ℤ) := by
    exact_mod_cast (Int.ceil_intCast (3 * (r : ℤ)))
  have hb : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (N : ℤ) := by
    have ht := Int.toNat_of_nonneg (show 0 ≤ 2 * (⌈3 * (r : ℝ)⌉ + 5) by rw [hceil]; omega)
    dsimp [bound] at hn
    omega
  have hn3 : 3 ≤ (N : ℕ) := by
    dsimp [bound] at hn
    omega
  obtain ⟨q, hq⟩ := hβ₀ β hβ margin A r D hn3 hg hb
  exact ⟨q, hq.trans hN⟩

/-- The realization field for pushforwards of diagonal-history measures,
provided the encoder is measurable and the period sequence has index `n`. -/
theorem interfaceKernelLaw_realizable_pushforward_of_measurable {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (margin : ℕ)
      (N a c : ℕ → ℕ+)
      (μ : ∀ n, Measure (PhysicalInterfaceDiagonalHistory (N n) (a n) (c n))),
      (∀ᶠ n in Filter.atTop, (N n : ℕ) = n) →
      (∀ n, Measurable (interfaceDiagonalEncode (n := N n) (Θ₁ := a n) (Θ₂ := c n) U β)) →
      ∀ A r, interfaceKernelLawGood A r → ∀ᶠ n in Filter.atTop,
        ∀ᵐ p ∂(μ n).map (interfaceDiagonalEncode U β),
          ∃ q : InterfaceKernelLawRealization U β margin A r
            ((interfaceKernelLawPatch margin A r).restrict p.2), (q.n : ℕ) = n := by
  obtain ⟨β₀, hβ₀⟩ := interfaceKernelLaw_diagonal_realizable_eventually U
  refine ⟨β₀, ?_⟩
  intro β hβ margin N a c μ hN hmeas A r hg
  filter_upwards [hN, hβ₀ β hβ margin A r hg] with n hn hreal
  let B : Set (interfaceKernelLawPatch margin A r → InterfaceKernelLawV) :=
    {b | ∃ q : InterfaceKernelLawRealization U β margin A r b, (q.n : ℕ) = n}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hE : MeasurableSet {p : InterfaceJointLimitConfiguration |
      ∃ q : InterfaceKernelLawRealization U β margin A r
        ((interfaceKernelLawPatch margin A r).restrict p.2), (q.n : ℕ) = n} := by
    exact hB.preimage ((Finset.measurable_restrict _).comp measurable_snd)
  apply (ae_map_iff (hmeas n).aemeasurable hE).mpr
  exact Filter.Eventually.of_forall (fun D => hreal (N n) (a n) (c n) hn D)

end TiltedIsing.Impl.Interface
