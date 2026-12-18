-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopCanonicalMass
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

open Filter

/-! # Support and relabelling of the complete bare input words -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- At a fixed incoming degree, a nonzero native bare coefficient
comes from a translated contour with its slots permuted, as in
(2.43)–(2.44), p. 18, and the determinant in (6.6), p. 47. -/
theorem exists_bareOrdering_of_planeBare_ne_zero (a : ℝ) {d : ℕ}
    (w : Fin (2 * (d + 1)) → Leg) (h : planeBare a d w ≠ 0) :
    ∃ (e : {e : BareEndpoint // e.degree = d}) (x : Position)
      (σ : Equiv.Perm (Fin (2 * (d + 1)))),
      ∀ i, (w i).1 = x + e.val.sites (Fin.cast (by rw [e.property]) (σ i)) := by
  classical
  have hv : bareCoordinate a < 32 := by
    unfold bareCoordinate
    linarith [Real.exp_pos a]
  have ha : plaquetteParameter (bareCoordinate a) = a := by
    rw [plaquetteParameter, show 1 - bareCoordinate a / 32 = Real.exp a by
      unfold bareCoordinate; ring, Real.log_exp]
  have he := planeBare_restored_eq_shapeSum hv d w
  rw [ha] at he
  have hp : (∏ i, fermiPhase (w i).2 (w i).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  have hs : (∑ b : Bool, planeTopBareShapeActivity (bareCoordinate a) d b *
      planeTopRestoredBareContour (planeTopBareShapeOffset d b) 0 w) ≠ 0 :=
    he ▸ mul_ne_zero h hp
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hactive := left_ne_zero_of_mul hb
  have hrest := right_ne_zero_of_mul hb
  have hd : 0 < d := by
    rcases d with _ | d
    · exact False.elim (hactive rfl)
    · omega
  obtain ⟨e, he⟩ : ∃ e : {e : BareEndpoint // e.degree = d},
      ∀ i, e.val.sites (Fin.cast (by rw [e.property]) i) = planeTopBareShapeOffset d b i := by
    rcases d with _ | _ | d
    · omega
    · cases b
      · exact ⟨⟨.plaquette, rfl⟩, fun _ => rfl⟩
      · exact False.elim (hactive rfl)
    · exact ⟨⟨.contour b d, rfl⟩, fun _ => rfl⟩
  rw [planeTopRestoredBareContour,
    planeTopBareWord_anchored_signed _ (planeTopBareShapeOffset_injective_of_positive hd b)]
    at hrest
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hrest)
  split_ifs at hσ with hσ'
  · refine ⟨e, (w 0).1 - planeTopBareShapeOffset d b (σ 0), σ, fun i => ?_⟩
    rw [he, hσ' i]
  · exact False.elim (hσ rfl)

private theorem planeBare_top_alternating (a : ℝ) : PlaneAlternating (planeBare a) := by
  classical
  intro d w σ
  have h (u : Fin (2 * (d + 1)) → Leg) : ∀ᶠ n : ℕ in atTop,
      phaseStrippedKernel n (barePotential n (bareCoordinate a)) u = planeBare a d u := by
    rcases d with _ | _ | d
    · filter_upwards with n
      rw [planeBare]
      exact phaseStrippedKernel_bare_two n (bareCoordinate a) u
    · exact bareQuarticKernel_eventually_eq_plane _ u
    · exact bareHigherKernel_eventually_eq_plane _ _ (by omega) 0 u
  obtain ⟨n, h₁, h₂⟩ := ((h w).and (h (w ∘ σ))).exists
  rw [← h₁, ← h₂, phaseStrippedKernel_perm]

/-- Both the determinant and the signed fast contraction acquire the
product of the vertex signatures when the complete incoming slots
are relabelled together. Their product in (6.52), p. 54, is invariant. -/
theorem planeWickTerm_top_permute_vertices {s d : ℕ} (a : ℝ)
    (D : PlaneWickDatum (s + 1) d)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (D.degree i + 1))))
    (w : Fin (2 * (d + 1)) → Leg) :
    planeWickTerm (planeCovariance 0 0) (planeBare a) w (planeWickDatumPermute D σ) =
    planeWickTerm (planeCovariance 0 0) (planeBare a) w D := by
  classical
  let E := planeWickDatumPermute D σ
  let p := Equiv.sigmaCongrRight σ
  have hempty : (planeInternalSlots E).isEmpty = (planeInternalSlots D).isEmpty := by
    have hp (b : PlaneSlot D.degree) : p b ∈ Set.range E.external ↔ b ∈ Set.range D.external := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, p.injective hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, rfl⟩
    have hh : ∀ (F : PlaneWickDatum (s + 1) d),
        (planeInternalSlots F).isEmpty = true ↔ ∀ b, b ∈ Set.range F.external := by
      intro F
      rw [List.isEmpty_iff]
      constructor
      · intro h b
        by_contra hb
        have hmem : b ∈ planeInternalSlots F := by
          simp only [planeInternalSlots, List.mem_filter, planeSlots_mem, true_and, decide_eq_true_eq]
          exact hb
        simp [h] at hmem
      · intro h
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b
        simp only [planeInternalSlots, List.mem_filter, planeSlots_mem, true_and, decide_eq_true_eq]
        exact not_not_intro (h b)
    rw [Bool.eq_iff_iff, hh, hh]
    exact ⟨fun h b => (hp b).mp (h (p b)),
      fun h b => by obtain ⟨b, rfl⟩ := p.surjective b; exact (hp b).mpr (h b)⟩
  have hsign := planeSignedConnectedPfaffian_permute D σ w (planeCovariance 0 0)
    (planeCovariance_skew_of_norm_lt_one 0 (z := 0) (by simp))
  let v (i : Fin (s + 1)) (b : Fin (2 * (D.degree i + 1))) := planeDatumLeg E w ⟨i, b⟩
  have hv (i : Fin (s + 1)) :
      (fun b : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, b⟩) = v i ∘ σ i :=
    funext fun b => (planeDatumLeg_permute D σ w ⟨i, b⟩).symm
  have hvertex (i : Fin (s + 1)) :
      let R (u : Fin (2 * (D.degree i + 1)) → Leg) :=
        planeBare a (D.degree i) u * ∏ b, fermiPhase (u b).2 (u b).1
      R (v i ∘ σ i) = ((Equiv.Perm.sign (σ i) : ℤ) : ℂ) * R (v i) := by
    dsimp only
    rw [planeBare_top_alternating a (D.degree i) (v i) (σ i)]
    change _ * (∏ b, (fun j => fermiPhase (v i j).2 (v i j).1) (σ i b)) = _
    have hprod := Equiv.prod_comp (σ i)
      (fun j => fermiPhase (v i j).2 (v i j).1)
    rw [hprod, mul_assoc]
  change planeWickTerm _ _ w E = planeWickTerm _ _ w D
  unfold planeWickTerm
  rw [hempty]
  split_ifs
  · rfl
  · have hvertices :
        (∏ i : Fin (s + 1), planeBare a (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) *
          ∏ b, fermiPhase (planeDatumLeg D w ⟨i, b⟩).2 (planeDatumLeg D w ⟨i, b⟩).1) =
        ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ) *
          (planeBare a (D.degree i) (v i) * ∏ b, fermiPhase (v i b).2 (v i b).1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hvertex i
      dsimp only at hi
      rw [← hv i] at hi
      exact hi
    rw [show (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ) *
          (planeBare a (D.degree i) (v i) * ∏ b, fermiPhase (v i b).2 (v i b).1)) =
        (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
          ∏ i, planeBare a (D.degree i) (v i) * ∏ b, fermiPhase (v i b).2 (v i b).1
      from Finset.prod_mul_distrib] at hvertices
    rw [hvertices]
    dsimp only at hsign
    have hsq : (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
        (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with h | h <;> simp [h]
    rw [mul_assoc _ (planeExternalSign D), hsign]
    linear_combination
        -hsq * (((2 * (d + 1)).factorial : ℂ)⁻¹ *
          (∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) *
          (planeExternalSign E * planeConnectedPfaffian (planeCovariance 0 0) E w) *
          ∏ i, planeBare a (D.degree i) (v i) * ∏ b, fermiPhase (v i b).2 (v i b).1)

end TiltedIsing.Impl.Reference.GMT17Printed
