-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityTransport

/-! # Local reindexing of periodic coefficient summands

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Only families contributing to the prescribed pattern
need their weights compared. Activities on supports outside that pattern
can depend on the exterior reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalitySummandReindexEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _

/-- Reindex the full/thin/fat coefficients using transport facts only on
contributing families. This helper does not assert geometric locality. -/
theorem periodicMixedCoefficients_eq_of_summandReindex {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (zφ zψ : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (e : Finset (TransverseTorus n Θ₁ Θ₂) ≃ Finset (TransverseTorus n Θ₁ Θ₂))
    (hfull : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      IsPeriodicMixedSummand φ B L R hR P F ↔
        IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F))
    (hmass : ∀ F, IsPeriodicMixedSummand φ B L R hR P F →
      periodicMixedGoodMass φ (fun D : F => D.val) B =
        periodicMixedGoodMass ψ (fun D : finiteSupportFamilyEquiv e F => D.val) B)
    (hweight : ∀ F, IsPeriodicMixedSummand φ B L R hR P F →
      (∏ D ∈ F, zφ D) = ∏ D ∈ finiteSupportFamilyEquiv e F, zψ D) :
    periodicMixedCoefficient φ zφ B L R hR P =
        periodicMixedCoefficient ψ zψ B L R hR P ∧
      periodicMixedThinCoefficient φ zφ B L R d hR P =
        periodicMixedThinCoefficient ψ zψ B L R d hR P ∧
      periodicMixedFatCoefficient φ zφ B L R d hR P =
        periodicMixedFatCoefficient ψ zψ B L R d hR P := by
  classical
  let E := finiteSupportFamilyEquiv e
  let wφ := fun F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) => ∏ D ∈ F, zφ D
  let wψ := fun F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) => ∏ D ∈ F, zψ D
  have hsum (pφ pψ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop)
      (hp : ∀ F, pφ F ↔ pψ (E F))
      (hsub : ∀ F, pφ F → IsPeriodicMixedSummand φ B L R hR P F) :
      (∑' F, if pφ F then wφ F else 0) = ∑' F, if pψ F then wψ F else 0 := by
    calc
      _ = ∑' F, if pψ (E F) then wψ (E F) else 0 := by
        apply tsum_congr
        intro F
        by_cases hf : pφ F
        · rw [if_pos hf, if_pos ((hp F).mp hf)]
          exact hweight F (hsub F hf)
        · rw [if_neg hf, if_neg (fun h => hf ((hp F).mpr h))]
      _ = _ := E.tsum_eq (fun F => if pψ F then wψ F else 0)
  have hfull' : ∀ F, IsPeriodicMixedSummand φ B L R hR P F ↔
      IsPeriodicMixedSummand ψ B L R hR P (E F) := hfull
  have hthin : ∀ F,
      (IsPeriodicMixedSummand φ B L R hR P F ∧
        d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B) ↔
      (IsPeriodicMixedSummand ψ B L R hR P (E F) ∧
        d * P.card ≤ periodicMixedGoodMass ψ (fun D : E F => D.val) B) := by
    intro F
    constructor
    · rintro ⟨hf, hq⟩
      exact ⟨(hfull F).mp hf, (hmass F hf) ▸ hq⟩
    · rintro ⟨hf, hq⟩
      have hf' := (hfull F).mpr hf
      exact ⟨hf', (hmass F hf').symm ▸ hq⟩
  have hfat : ∀ F,
      (IsPeriodicMixedSummand φ B L R hR P F ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card) ↔
      (IsPeriodicMixedSummand ψ B L R hR P (E F) ∧
        periodicMixedGoodMass ψ (fun D : E F => D.val) B < d * P.card) := by
    intro F
    constructor
    · rintro ⟨hf, hq⟩
      exact ⟨(hfull F).mp hf, (hmass F hf) ▸ hq⟩
    · rintro ⟨hf, hq⟩
      have hf' := (hfull F).mpr hf
      exact ⟨hf', (hmass F hf').symm ▸ hq⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hsum _ _ hfull' (fun _ hf => hf)
  · simpa only [periodicMixedThinCoefficient, wφ, wψ] using hsum
      (fun F => IsPeriodicMixedSummand φ B L R hR P F ∧
        d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B)
      (fun F => IsPeriodicMixedSummand ψ B L R hR P F ∧
        d * P.card ≤ periodicMixedGoodMass ψ (fun D : F => D.val) B)
      hthin (fun _ hf => hf.1)
  · simpa only [periodicMixedFatCoefficient, wφ, wψ] using hsum
      (fun F => IsPeriodicMixedSummand φ B L R hR P F ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card)
      (fun F => IsPeriodicMixedSummand ψ B L R hR P F ∧
        periodicMixedGoodMass ψ (fun D : F => D.val) B < d * P.card)
      hfat (fun _ hf => hf.1)

end
end TiltedIsing.Impl.RG
