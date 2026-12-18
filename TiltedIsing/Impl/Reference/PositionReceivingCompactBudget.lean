-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import Mathlib.Topology.Compactness.Compact

/-! # Compact coupling sets in the ordinary receiving budget -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem eventually_comparison_le_on_compact
    {K : Set ℂ} (hK : IsCompact K) (err : ℝ → ℂ → ℝ≥0∞)
    (hPoint : ∀ g ∈ K, Tendsto (fun L => err L g) atTop (𝓝 0))
    (hLocal : ∀ g ∈ K, ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : Set ℂ, IsOpen V ∧ g ∈ V ∧
      ∀ᶠ L in atTop, ∀ z ∈ V ∩ K, err L z ≤ err L g + ε) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ L in atTop, ∀ g ∈ K, err L g ≤ δ := by
  classical
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.div_pos_iff.mpr ⟨hδ.ne', by norm_num⟩
  choose V hOpen hMem hOsc using fun g : K => hLocal g g.property (δ / 2) hhalf
  have hCover : K ⊆ ⋃ g : K, V g := fun g hg => mem_iUnion.mpr ⟨⟨g, hg⟩, hMem ⟨g, hg⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hOpen hCover
  have hSmall (g : K) : ∀ᶠ L in atTop, err L g ≤ δ / 2 :=
    ((hPoint g g.property).eventually (gt_mem_nhds hhalf)).mono fun _ h => h.le
  have hAll : ∀ᶠ L in atTop, ∀ g ∈ F, err L g ≤ δ / 2 ∧
      ∀ z ∈ V g ∩ K, err L z ≤ err L g + δ / 2 := by
    rw [Filter.eventually_all_finset]
    exact fun g _ => (hSmall g).and (hOsc g)
  filter_upwards [hAll] with L hL g hg
  obtain ⟨g₀, hg₀, hV⟩ := mem_iUnion₂.mp (hF hg)
  exact ((hL g₀ hg₀).2 g ⟨hV, hg⟩).trans
      ((add_le_add (hL g₀ hg₀).1 le_rfl).trans_eq (ENNReal.add_halves δ))

/-- Local control of the comparison mass in the coupling upgrades pointwise
period convergence to a single period threshold on a compact coupling set.
The plane mass bound then controls the actual torus family. -/
theorem nativeJetFamilyMassAt_uniform_le_of_locally_uniform_comparison
    {I : Type*} {m : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (T : ℝ → ℝ) (κ ρ R : ℝ) (hκ : 0 ≤ κ)
    (U : ℝ → ℂ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (Y : ℂ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) (hPlane : ∀ g ∈ K, nativeJetPlaneFamilyMass f κ ρ R R dirs (Y g) ≤ B) :
    let err L g := nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L g - Y g)
    (∀ g ∈ K, Tendsto (fun L => err L g) atTop (𝓝 0)) →
    (∀ g ∈ K, ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : Set ℂ, IsOpen V ∧ g ∈ V ∧
      ∀ᶠ L in atTop, ∀ z ∈ V ∩ K, err L z ≤ err L g + ε) →
    ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ L in atTop, ∀ g ∈ K, nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L g) ≤ B + δ := by
  intro err hPoint hLocal δ hδ
  filter_upwards [eventually_comparison_le_on_compact hK err hPoint hLocal δ hδ] with L hL g hg
  have hErr := hL g hg
  have hP := (nativeJetFamilyMassAt_le_plane f hSlots (T L) κ ρ R R hκ dirs (Y g)).trans
    (hPlane g hg)
  unfold nativeJetFamilyMassAt at hP ⊢
  split
  · rename_i hT
    let : Fact (0 < R * T L) := ⟨hT⟩
    simp only [nativeJetFamilyMassAt, dite_eq_left hT, err] at hErr
    rw [dite_eq_left hT] at hP
    have hTri := nativeJetFamilyMass_sub_le f (T L) κ ρ R R dirs (U L g) (Y g) 0
    simp only [Pi.zero_apply, sub_zero] at hTri
    exact hTri.trans ((add_le_add hErr hP).trans_eq (add_comm δ B))
  · exact bot_le

end TiltedIsing.Impl.Reference.Packet7R1
