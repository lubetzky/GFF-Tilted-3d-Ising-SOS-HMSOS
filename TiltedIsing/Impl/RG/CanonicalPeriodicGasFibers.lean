-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicGasBijection

/-! # Periodic pattern-gas regrouping

§4.1.1 [`sec:canonical-extension`]: retain the actual constrained periodic HMSOS activities
and the unique connected components of their enlarged-footprint graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicGasFibersSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicGasFibersTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The restricted sum over actual connected periodic summands. -/
def coefficient (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
    if Summand φ β hR P F ∧ ∀ D ∈ F, D ∈ A
      then ∏ D ∈ F, periodicHmsosDefectActivity φ β D else 0

/-- The actual restricted summand fiber over P (eq. (3.9) [`eq:mixed-coefficient`]). -/
abbrev MixedSummandFiber (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :=
  {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) // Summand φ β hR P F ∧ ∀ D ∈ F, D ∈ A}

instance mixedSummandFiber_finite (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Finite (MixedSummandFiber φ β hR A P) := by
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  dsimp only [MixedSummandFiber]
  infer_instance

noncomputable instance mixedSummandFiber_fintype (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Fintype (MixedSummandFiber φ β hR A P) :=
  Fintype.ofFinite _

/-- The coefficient is the finite sum of the source's actual weights,
even when the global set of available supports is infinite. -/
theorem coefficient_eq_sum_fiber (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    coefficient φ β hR A P =
      ∑ F : MixedSummandFiber φ β hR A P, ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D := by
  let S : Set (Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :=
    {F | Summand φ β hR P F ∧ ∀ D ∈ F, D ∈ A}
  let e : MixedSummandFiber φ β hR A P ≃ S :=
    { toFun := fun F => ⟨F.val,F.property⟩
      invFun := fun F => ⟨F.val,F.property⟩
      left_inv := by intro F; rfl
      right_inv := by intro F; rfl }
  calc
    _ = ∑' F : S, ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D := by
      have ht : (∑' F : S, ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D) =
          ∑' F, S.indicator (fun F => ∏ D ∈ F, periodicHmsosDefectActivity φ β D) F :=
        tsum_subtype S (fun F => ∏ D ∈ F, periodicHmsosDefectActivity φ β D)
      rw [ht]
      unfold coefficient
      apply tsum_congr
      intro F
      simp only [S, Set.indicator, Set.mem_setOf_eq]
    _ = ∑' F : MixedSummandFiber φ β hR A P,
        ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D :=
      (e.tsum_eq (fun F : S => ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D)).symm
    _ = _ := tsum_fintype _

/-- Independent sums inside components give the product of the mixed
coefficients, exactly the final regrouping in Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
theorem mixedCoefficient_product_fibers (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (G : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :
    (∏ P ∈ G, coefficient φ β hR A P) =
      ∑ f : (∀ P : ↥G, MixedSummandFiber φ β hR A P.val),
        ∏ P : ↥G, ∏ D ∈ (f P).val, periodicHmsosDefectActivity φ β D := by
  rw [← Finset.prod_attach]
  simp only [coefficient_eq_sum_fiber]
  exact Fintype.prod_sum _

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
