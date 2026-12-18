-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityConnectedUnion

/-! # Full-history enhanced budgets on exact triangle-union fibers
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The fiber remembers the two colors and all histories.
It embeds into the two independently contained collection sums. The
containing tile window has at most three times as many tiles as triangles.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance fiberBudgetTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance fiberBudgetVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)

local instance fiberBudgetTypeEq : DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

/-- The exact enhanced product of the two specified complete collections. -/
def sosCompleteTwoCopyEnhancedWeight (A : ℝ) (p : SosCompleteTwoCopyIndex B φ hφ) : ENNReal :=
  (∏ d ∈ p.1.1, sosEnhancedComponentActivity B φ hφ A d) *
  ∏ d ∈ p.2.1, sosEnhancedComponentActivity B φ hφ A d

set_option backward.isDefEq.respectTransparency false in
/-- An exact union fiber is a sub-sum of the two contained full-history
partitions; no injection forgets a color, label or internal history. -/
theorem sosCompleteUnionFiber_le_contained (A : ℝ)
    (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (∑' p : {p : SosCompleteTwoCopyIndex B φ hφ // sosCompleteTwoCopySupport B φ hφ p = U},
      sosCompleteTwoCopyEnhancedWeight B φ hφ A p.1) ≤
      sosEnhancedContainedFamilySum B φ hφ A (U.product Finset.univ) *
      sosEnhancedContainedFamilySum B φ hφ A (U.product Finset.univ) := by
  let Ω := U.product (Finset.univ : Finset (Fin 3))
  let I := {p : SosCompleteTwoCopyIndex B φ hφ // sosCompleteTwoCopySupport B φ hφ p = U}
  have hcont (p : I) (d : SosOverlapComponent B φ hφ)
      (hd : d ∈ p.1.1.1 ∪ p.1.2.1) : d.1 ⊆ Ω := by
    intro t ht
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rw [← p.2]
    change t.1 ∈ periodicPatternSupport n Θ₁ Θ₂ (sosCompleteTwoCopyTiles B φ hφ p.1)
    simp only [periodicPatternSupport,Finset.mem_biUnion]
    exact ⟨t,Finset.mem_biUnion.mpr ⟨d,hd,ht⟩,by simp⟩
  let f : I → SosContainedComponentFamily B φ hφ Ω × SosContainedComponentFamily B φ hφ Ω :=
    fun p => (⟨p.1.1.1,p.1.1.2,fun d hd => hcont p d (Finset.mem_union_left _ hd)⟩,
      ⟨p.1.2.1,p.1.2.2,fun d hd => hcont p d (Finset.mem_union_right _ hd)⟩)
  have hinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun p => p.1.1) he
    · exact congrArg (fun p => p.2.1) he
  calc
    _ ≤ ∑' p : SosContainedComponentFamily B φ hφ Ω × SosContainedComponentFamily B φ hφ Ω,
        (∏ d ∈ p.1.1,sosEnhancedComponentActivity B φ hφ A d) *
        ∏ d ∈ p.2.1,sosEnhancedComponentActivity B φ hφ A d := by
      unfold sosCompleteTwoCopyEnhancedWeight
      refine ENNReal.summable.tsum_le_tsum_of_inj f hinj (fun _ _ => zero_le) ?_ ENNReal.summable
      intro p
      exact le_rfl
    _ = _ := by
      rw [ENNReal.tsum_prod']
      change (∑' F : SosContainedComponentFamily B φ hφ Ω,
        ∑' G : SosContainedComponentFamily B φ hφ Ω,
        (∏ d ∈ F.1,sosEnhancedComponentActivity B φ hφ A d) *
          ∏ d ∈ G.1,sosEnhancedComponentActivity B φ hφ A d) = _
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      rfl

/-- The source enhanced bound on every exact triangle-union fiber of
complete two-copy histories, with a nonnegative vanishing entropy rate. -/
theorem sosCompleteUnionFiberBudget_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧ (∀ β,0 ≤ b β) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (U : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        (∑' p : {p : SosCompleteTwoCopyIndex B φ hφ // sosCompleteTwoCopySupport B φ hφ p = U},
          sosCompleteTwoCopyEnhancedWeight B φ hφ (c*β^(2/5:ℝ)) p.1) ≤
          ENNReal.ofReal (Real.exp (b β * U.card)) := by
  obtain ⟨c,b,hc,hb,hbudget⟩ := sosCompleteTwoCopyBudget_of_mixedEnvelopes hMixed
  refine ⟨c,fun β => 3*|b β|,hc,fun _ => by positivity,?_,?_⟩
  · simpa using hb.abs.const_mul 3
  · filter_upwards [hbudget] with β hbudget
    obtain ⟨N,hN⟩ := hbudget
    refine ⟨N,?_⟩
    intro n Θ₁ Θ₂ hn B φ hφ U
    apply (sosCompleteUnionFiber_le_contained B φ hφ _ U).trans
    apply (hN n Θ₁ Θ₂ hn B φ hφ (U.product Finset.univ)).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have he : (U.product (Finset.univ : Finset (Fin 3))).card = 3*U.card := by
      simp [Finset.card_product,Nat.mul_comm]
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (b β)) (Nat.cast_nonneg U.card)]

end
end TiltedIsing.Impl.Sos
end
