-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
import Mathlib.Tactic

/-! # Carrier cycle trace over retained modes -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- With a fixed chirality the torus cycle weight contributes one inverse
area per current. The remaining label sum is over one retained label per
current subject to its transfer equation. -/
theorem referenceLatticeCarrierCycleOrderWeight_eq_retained
    {A : Type*} [Fintype A] [DecidableEq A]
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (σ : Equiv.Perm A) (p : A → ℤ × ℤ) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let G := fun i => D.volume * D.multiplier
      (referenceLatticeCarrierDecode D i).1 (referenceLatticeCarrierDecode D i).2
    (∑ b : A → Fin d, ∏ i, referenceLatticeCarrierDensityMatrix D ω (p i)
        (b i) (b (σ i)) * G (b i)) =
      (D.volume⁻¹) ^ Fintype.card A *
        ∑ b : A → ReferenceLatticeCarrierMode D,
          if ∀ i, (b i).val - (b (σ i)).val = p i then
            ∏ i, D.multiplier ω (b i)
          else 0 := by
  intro d G
  let R := ReferenceLatticeCarrierMode D
  let F := fun b : A → Fin d => ∏ i, referenceLatticeCarrierDensityMatrix D ω (p i)
        (b i) (b (σ i)) * G (b i)
  let E := referenceLatticeCarrierFieldModeEquiv D
  let a := referenceLatticeCarrierDecode D
  let e : (A → R) ↪ (A → Fin d) :=
    ⟨fun b i => E (ω, b i), fun b c h => funext fun i =>
      congrArg Prod.snd (E.injective (congrFun h i))⟩
  have ha (b : A → R) (i : A) : a (e b i) = (ω, b i) :=
    E.symm_apply_apply (ω, b i)
  have hskip (b : A → Fin d) (hb : b ∉ (Finset.univ : Finset (A → R)).map e) : F b = 0 := by
    have hbad : ∃ i, (a (b i)).1 ≠ ω := by
      by_contra! h
      apply hb
      refine Finset.mem_map.mpr ⟨fun i => (a (b i)).2, Finset.mem_univ _, ?_⟩
      funext i
      apply E.symm.injective
      change E.symm (E (ω, (a (b i)).2)) = a (b i)
      rw [E.symm_apply_apply]
      exact Prod.ext (h i).symm rfl
    obtain ⟨i, hi⟩ := hbad
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [referenceLatticeCarrierDensityMatrix, a, hi]
  change (∑ b, F b) = _
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (A → R)).map e))
    (fun b _ hb => hskip b hb), Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ∀ i, (b i).val - (b (σ i)).val = p i
  · have he (i : A) : referenceLatticeCarrierDensityMatrix D ω (p i) (e b i) (e b (σ i)) *
        G (e b i) = D.volume⁻¹ * D.multiplier ω (b i) := by
      dsimp only [referenceLatticeCarrierDensityMatrix, G]
      rw [show referenceLatticeCarrierDecode D (e b i) = (ω, b i) from ha b i,
        show referenceLatticeCarrierDecode D (e b (σ i)) = (ω, b (σ i)) from ha b (σ i)]
      have hi : ((b i).val.1 - (b (σ i)).val.1, (b i).val.2 - (b (σ i)).val.2) = p i := hb i
      simp only [hi, true_and, ite_true]
      rw [D.densityNorm_eq]
      field_simp [D.volume_ne_zero]
    have hF : F (e b) = _ := Finset.prod_congr rfl fun i _ => he i
    rw [hF, ite_eq_left hb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · have hi : ∃ i, (b i).val - (b (σ i)).val ≠ p i := not_forall.mp hb
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right hb, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [referenceLatticeCarrierDensityMatrix,
      show referenceLatticeCarrierDecode D (e b i) = (ω, b i) from ha b i,
      show referenceLatticeCarrierDecode D (e b (σ i)) = (ω, b (σ i)) from ha b (σ i)]
    have hs : ((b i).val.1 - (b (σ i)).val.1, (b i).val.2 - (b (σ i)).val.2) ≠ p i := hi
    simp [hs]

end TiltedIsing.Impl.RG
