-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopVertexPermutation
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumReindex
import Mathlib.Tactic

/-! # Repeated fast fields in the signed second-shell contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Two identical fast occurrences in one insertion cancel. This uses
the sign of the whole connected Pfaffian under their transposition;
it imposes no distinctness condition on the retained occurrences. -/
theorem planeConnectedPfaffian_eq_zero_of_repeated_fast {s d : ℕ}
    (D : PlaneWickDatum (s + 1) d) (w : Fin (2 * (d + 1)) → Leg) (C : Leg → Leg → ℂ)
    (hC : ∀ x y, C x y = -C y x)
    (i : Fin (s + 1)) (b c : Fin (2 * (D.degree i + 1))) (hbc : b ≠ c)
    (hb : (⟨i, b⟩ : PlaneSlot D.degree) ∉ Set.range D.external)
    (hc : (⟨i, c⟩ : PlaneSlot D.degree) ∉ Set.range D.external)
    (hSame : planeDatumLeg D w ⟨i, b⟩ = planeDatumLeg D w ⟨i, c⟩) :
    planeConnectedPfaffian C D w = 0 := by
  classical
  let B : PlaneSlot D.degree := ⟨i, b⟩
  let E : PlaneSlot D.degree := ⟨i, c⟩
  let σ : ∀ i, Equiv.Perm (Fin (2 * (D.degree i + 1))) :=
    Function.update (fun _ => 1) i (Equiv.swap b c)
  let p := Equiv.sigmaCongrRight σ
  let D' := planeWickDatumPermute D σ
  have hp (v : PlaneSlot D.degree) : p v = Equiv.swap B E v := by
    obtain ⟨j, jv⟩ := v
    by_cases h : j = i
    · subst j
      by_cases h₁ : jv = b
      · subst jv
        simp [p, σ, B, E, Equiv.swap_apply_left]
      · by_cases h₂ : jv = c
        · subst jv
          simp [p, σ, B, E, Equiv.swap_apply_right]
        · have hB : (⟨i, jv⟩ : PlaneSlot D.degree) ≠ B :=
            fun he => h₁ (eq_of_heq (Sigma.mk.inj he).2)
          have hE : (⟨i, jv⟩ : PlaneSlot D.degree) ≠ E :=
            fun he => h₂ (eq_of_heq (Sigma.mk.inj he).2)
          simp [p, σ, Equiv.swap_apply_of_ne_of_ne hB hE, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · have hB : (⟨j, jv⟩ : PlaneSlot D.degree) ≠ B := fun hh => h (congrArg Sigma.fst hh)
      have hE : (⟨j, jv⟩ : PlaneSlot D.degree) ≠ E := fun hh => h (congrArg Sigma.fst hh)
      simp [p, σ, Function.update_of_ne h, Equiv.swap_apply_of_ne_of_ne hB hE]
  have hExt : D'.external = D.external := by
    apply Function.Embedding.ext
    intro j
    change p (D.external j) = D.external j
    rw [hp, Equiv.swap_apply_of_ne_of_ne
      (fun he => hb ⟨j, he⟩) (fun he => hc ⟨j, he⟩)]
  have hSwap (v : PlaneSlot D.degree) : planeDatumLeg D w (p v) = planeDatumLeg D w v := by
    rw [hp]
    by_cases hv : v = B
    · subst v
      rw [Equiv.swap_apply_left]
      exact hSame.symm
    · by_cases he : v = E
      · subst v
        rw [Equiv.swap_apply_right]
        exact hSame
      · rw [Equiv.swap_apply_of_ne_of_ne hv he]
  have hLeg : planeDatumLeg D' w = planeDatumLeg D w := by
    funext v
    obtain ⟨x, rfl⟩ := p.surjective v
    exact (planeDatumLeg_permute D σ w x).trans (hSwap x).symm
  have hD : D' = D := by
    have he : planeTopRestoreDatum id (w, D') = planeTopRestoreDatum id (w, D) := by
      exact congrArg (Sigma.mk D.degree) (Prod.ext hLeg hExt)
    exact congrArg Prod.snd (planeTopRestoreDatum_injective id Function.injective_id he)
  have hsign (j : Fin (s + 1)) :
      ((Equiv.Perm.sign (σ j) : ℤ) : ℂ) = if j = i then -1 else 1 := by
    by_cases h : j = i
    · subst j
      simp [σ, Equiv.Perm.sign_swap hbc]
    · simp [σ, h]
  have hsignProd : (∏ j, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ)) = -1 := by
    simp_rw [hsign]
    exact Finset.prod_ite_eq_of_mem' _ i (fun _ => (-1 : ℂ)) (Finset.mem_univ _)
  have h := planeSignedConnectedPfaffian_permute D σ w C hC
  change planeExternalSign D * planeConnectedPfaffian C D w =
    (∏ j, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ)) *
      (planeExternalSign D' * planeConnectedPfaffian C D' w) at h
  rw [hD, hsignProd] at h
  have hzero : planeExternalSign D * planeConnectedPfaffian C D w = 0 := by
    linear_combination (1 / 2 : ℂ) * h
  have hs : planeExternalSign D ≠ 0 := by
    unfold planeExternalSign
    simp
  exact (mul_eq_zero.mp hzero).resolve_left hs

end TiltedIsing.Impl.Reference.GMT17Native
