-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.NhdsSet
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgParameter
public import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # Cofinal admission for the HMSOS coefficient family -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter Set Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The constant HMSOS family on the compact positive neighborhood has
the diagonal-tori guard and an active inverse-temperature tail.
Statement (Definition 4.3 [`def:rg-admissible`]; Theorem 5.1 [`thm:coefficient-rg`]). After fixing
the compact positive slope set, the guard chooses one neighborhood of it.
At every sufficiently large inverse temperature all diagonal tori with
ratios in that neighborhood and period at least the cutoff are admitted.
The second conjunct gives eventual membership in the slice's temperature range. -/
theorem hmsosCoefficientRgFamily_diagonalGuard
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    let F := TemperatureIndexedFamily.constant
      (hmsosCoefficientRgFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
    (∃ U : Set (ℝ × ℝ), U ∈ 𝓝ˢ K ∧
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ U →
          (n, Θ₁, Θ₂) ∈ (F.slice β).diagonalTori) ∧
    ∀ᶠ β : ℝ in atTop, β ∈ (F.slice β).betaRange := by
  intro F
  have hK' : K ⊆ interior (expandedSlopes K hK) :=
    (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2
  refine ⟨⟨expandedSlopes K hK, subset_interior_iff_mem_nhdsSet.mp hK', ?_⟩, ?_⟩
  · exact Eventually.of_forall fun _ => ⟨1000, fun _ _ _ hn hs => ⟨hn, hs⟩⟩
  · exact eventually_ge_atTop
      (hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)).betaThreshold

/-- At each prescribed slope the enlarged HMSOS slices contain a cofinal sequence
of tori, constructed from windings approaching that slope.
Statement (Theorem 5.1 [`thm:coefficient-rg`]). For every
slope in the prescribed compact set, sufficiently large inverse temperatures
are active and contain an entire sequence of tori with scales tending to infinity. -/
theorem hmsosCoefficientRgFamily_cofinal_of_mem
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {θ₁ θ₂ : ℝ} (hθ : (θ₁, θ₂) ∈ K) :
    let F := TemperatureIndexedFamily.constant
      (hmsosCoefficientRgFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
    ∀ᶠ β : ℝ in atTop, β ∈ (F.slice β).betaRange ∧
      ∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := by
  intro F
  obtain ⟨⟨U, hU, hTori⟩, hBeta⟩ := hmsosCoefficientRgFamily_diagonalGuard K hK
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂
    (hK.2 _ hθ).1 (hK.2 _ hθ).2
  have hRatios := (hw.2.1.prodMk_nhds hw.2.2).eventually
    (mem_nhdsSet_iff_forall.mp hU _ hθ)
  filter_upwards [hTori, hBeta] with β ⟨n₀, hToriβ⟩ hβ
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hw.1.eventually_ge_atTop n₀).and hRatios)
  let shift (k : ℕ+) := (k : ℕ) + N
  have hShift : Tendsto shift atTop atTop :=
    (tendsto_add_atTop_nat N).comp tendsto_PNat_val_atTop_atTop
  refine ⟨hβ, fun k => hmsosRgTorusShape (n (shift k)) (a (shift k)) (b (shift k)), ?_, ?_⟩
  · intro k
    obtain ⟨hn, hs⟩ := hN (shift k) (Nat.le_add_left _ _)
    exact ⟨(n (shift k), a (shift k), b (shift k)), hToriβ _ _ _ hn hs, rfl⟩
  · exact hw.1.comp hShift

end TiltedIsing.Impl.Transfer
end
