-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedColorSum

/-! # The cost of a bulk replacement in a sourced order -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Charge the changed bulk slot its difference mass and retain the
sourced root for the spatial summation. -/
theorem sourcedBBFColorChartSum_sub_update_bulk_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {mOut r : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (eOut : Fin mOut → Q[Γ])
    (κ ρ s cg Λ P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (ζ : ℂ) (hζ : ζ ≠ 0)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (dg : Fin (r + 1) → ℕ) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root i : Fin (r + 1)) (hri : root ≠ i) (hroot : (c root).IsSourced)
    (u v : FiniteVolumeJetChart Γ) :
    let c' := Function.update c i (.bulk (u - v))
    Set.range eOut ⊆ ⋃ j, Set.range (c' j).src →
    let f := sourcedBBFColorChartSum Γ τ eOut κ ρ s cg hρ hs ζ g dg
    let pins := (Finset.univ : Finset {j : Fin (r + 1) // j ≠ root}).filter
      (fun j => (c' j.val).IsSourced)
    ‖f (Function.update c i (.bulk u)) - f (Function.update c i (.bulk v))‖ ≤
      jetKernelOneStepCountedBranching (fun j => dg j + 2)
        (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) 1 *
      (((s ^ 2 * P) ^ pins.card * Λ ^ (r - pins.card)) *
        (finiteVolumeJetChartDegreeMass Γ (u - v) (dg i) *
          ∏ j : {j : Fin (r + 1) // j ≠ i}, (c j.val).degreeMass (dg j.val))) := by
  intro c' hOut f pins
  have hroot' : (c' root).IsSourced := by
    simpa only [c', Function.update_of_ne hri] using hroot
  obtain ⟨h₁, h₂⟩ := sourcedBBFColorChartSum_counted_of_point Γ τ hτ g ht U V hg hU hV
    κ ρ s cg Λ P hκ hρ hs hcg hΛ hP hgl hPoint ζ hζ dg c' root hroot' eOut hOut
  rw [show _ - _ = f c' from
    sourcedBBFColorChartSum_sub_update_bulk Γ τ eOut κ ρ s cg hρ hs ζ g dg c i u v]
  refine h₁.trans (h₂.trans_eq ?_)
  rw [← Finset.mul_prod_erase _ (fun j => (c' j).degreeMass (dg j)) (Finset.mem_univ i)]
  have hRest : (∏ j : {j : Fin (r + 1) // j ≠ i}, (c' j.val).degreeMass (dg j.val)) =
      ∏ j ∈ Finset.univ.erase i, (c' j).degreeMass (dg j) :=
    (Finset.prod_subtype _ (fun j => by simp) (fun j => (c' j).degreeMass (dg j))).symm
  rw [← hRest]
  have hOther (j : {j : Fin (r + 1) // j ≠ i}) : c' j.val = c j.val :=
    Function.update_of_ne j.property _ _
  simp only [hOther, pins, c', Function.update_self, SourcedBBFChild.degreeMass]

end TiltedIsing.Impl.RG
