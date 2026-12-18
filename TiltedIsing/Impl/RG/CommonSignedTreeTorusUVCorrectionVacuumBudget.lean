-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # A degree-summable budget for the marked children of a bulk vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private abbrev BulkVacuumSourceTypes :=
  Σ l : Fin 2, Fin (l.val+1) → Fin 3

/-- The complete relative source budgets at orders one and two produce
one degree-summable majorant for every marked child of the repeated
bulk vacuum. The original mask and field factorial are restored on
the vacuum's actual ordered allocation fibre. -/
theorem bulkVacuumRawChild_degreeBudget_of_sectorMass
    (U : SourceWord → Raw) (κ : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (h : ∀ {m : ℕ}, 0 < m → m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s)) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      Summable (fun n => (ρ * Real.sqrt s)^(n+2) / s^2 * B n) ∧
      ∀ r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1))
        (i : Fin (r+1)) (_hi : i ∈ Finset.univ.image owner) (typ : Fin 2 → Fin 3),
        let row := bulkVacuumRawChild U κ s owner d i typ
        Summable row ∧
          (∑' z, row z) ≤ ((d.family.words i).length.factorial : ℝ) * B (d.degree i) := by
  let E (n : ℕ) := ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)
  have hE (n : ℕ) : 0 < E n := by unfold E; positivity
  let mass (n : ℕ) (i : BulkVacuumSourceTypes) :=
    correctionRelativeSourceMass U (0 : Fin (n+2)) i.2 κ s
  have hMass (n i) (z) : 0 ≤ mass n i z := by
    unfold mass correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  let B (n : ℕ) := ∑ i : BulkVacuumSourceTypes, ∑' z, mass n i z
  have hM (i : BulkVacuumSourceTypes) :
      (∀ n, Summable (mass n i)) ∧ Summable (fun n => E n * ∑' z, mass n i z) := by
    have ha : Summable (correctionSectorRow U i.2 κ ρ s) :=
      h (by omega : 0 < i.1.val+1) (by omega) i.2
    have hF := (summable_sigma_of_nonneg (fun u : Σ n, CorrectionPositiveWord n (i.1.val+1) =>
      mul_nonneg (hE u.1).le (hMass u.1 i u.2))).mp ha
    exact ⟨fun n => (summable_mul_left_iff (hE n).ne').mp (hF.1 n),
      hF.2.congr (fun n => by
        change (∑' z, E n * mass n i z) = E n * ∑' z, mass n i z
        rw [tsum_mul_left])⟩
  have hS : Summable (fun n => E n * B n) := by
    simp only [B, Finset.mul_sum]
    exact summable_sum fun i _ => (hM i).2
  have hNorm (n : ℕ) : (ρ * Real.sqrt s)^(n+2) / s^2 = E n := by
    unfold E
    rw [← initialOutgoingEngineering_eq _ hs]
    simp only [mul_pow, div_eq_mul_inv]
    ring
  have hOne (n : ℕ) (i : BulkVacuumSourceTypes) : (∑' z, mass n i z) ≤ B n :=
    Finset.single_le_sum (f := fun k : BulkVacuumSourceTypes => ∑' z, mass n k z)
      (fun l _ => tsum_nonneg (hMass n l)) (Finset.mem_univ i)
  have hBudget (n f : ℕ) (hf : f = n+2) (pin : Fin f) (hpin : pin.val = 0)
      (l : ℕ) (hl₀ : 0 < l) (hl₂ : l ≤ 2) (types : Fin l → Fin 3) :
      Summable (correctionRelativeSourceMass U pin types κ s) ∧
        (∑' z, correctionRelativeSourceMass U pin types κ s z) ≤ B n := by
    subst f
    have he : pin = (0 : Fin (n+2)) := Fin.ext hpin
    subst pin
    have h12 : l = 1 ∨ l = 2 := by omega
    rcases h12 with rfl | rfl
    · let k : BulkVacuumSourceTypes := ⟨0,types⟩
      exact ⟨(hM k).1 n, hOne n k⟩
    · let k : BulkVacuumSourceTypes := ⟨1,types⟩
      exact ⟨(hM k).1 n, hOne n k⟩
  refine ⟨B, fun n => Finset.sum_nonneg fun i _ => tsum_nonneg (hMass n i), ?_, ?_⟩
  · simpa only [hNorm] using hS
  · intro r owner d i hi typ row
    let I := {j : Fin 2 // owner j = i}
    have hcard₀ : 0 < Fintype.card I := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩
    have hcard₂ : Fintype.card I ≤ 2 := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : I → Fin 2) Subtype.val_injective
    let M (_ : ℕ) := B (d.degree i)
    apply bulkVacuumRawChild_relativeMass_le_of_orderedMass U κ hs owner d i typ M
    intro l types hl
    have h₀ : 0 < l := hl.symm ▸ hcard₀
    have h₂ : l ≤ 2 := hl.symm ▸ hcard₂
    exact hBudget (d.degree i) (d.family.words i).length (d.length i) _ rfl l h₀ h₂ types

end TiltedIsing.Impl.RG.Packet3

