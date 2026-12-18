-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPointIntegral
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairings
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import Mathlib.Tactic

/-! # Restore the signed Pfaffian after integrating a child translation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

/-- On one retained embedding at fixed valences, the original signed
connected Pfaffian is recovered by summing the Fourier integrals of its
pairings. This sum is finite. The receiving translation has already
been summed in each integral. -/
theorem printedBranchOrderedPoint_hasSum_fourierIntegrals {s d J : ℕ} (hJ : 1 ≤ J)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (D : PlaneWickDatum (s + 2) d)
    (r : Fin (s + 2)) (v : {b : PlaneSlot D.degree // b.1 ≠ r} → Leg)
    (c : {b : PlaneSlot D.degree // b.1 = r} → Fin 4)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (J + 1)) :
    let n := 2 * D.degree r + 1
    let W (u) (x : Position) :=
      secondParentTranslateChild (printedBranchInsertLegs r v c u) r x
    let terms := pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)
    let I := Fin terms.length
    let U := {b : PlaneSlot D.degree // b.1 = r}
    ∃ (e : I → (Fin (n + 1) ≃ U)) (m : I → ℕ)
      (K : ∀ i : I, FreeMomenta (m i) → FreeMomenta n) (g : ∀ i : I, FreeMomenta (m i) → ℂ),
      (∀ i, Measurable (K i)) ∧ (∀ i, Integrable (g i)) ∧
      (∀ i p, g i p ≠ 0 → ∀ b, torusConservingMomenta (c ∘ e i) (K i p) b ∈ allowedModes J) ∧
      ∀ u, HasSum (fun x : Position =>
        (∏ b, fermiPhase (c b) x) *
          parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (W u x b)) D.external γ k)
        (planeExternalSign D * ∑ i : I,
          ∫ p, (∏ b, positionCharacter (-(torusConservingMomenta (c ∘ e i) (K i p) b)) (u (e i b))) *
            g i p) := by
  classical
  intro n W terms I U
  let e₀ : Fin (n + 1) ≃ U :=
    (finCongr (show n + 1 = 2 * (D.degree r + 1) by dsimp [n]; omega)).trans
      { toFun := fun i => ⟨⟨r, i⟩, rfl⟩
        invFun := fun i => i.property ▸ i.val.2
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨i, j⟩, h⟩
          change i = r at h
          subst i
          rfl }
  let term (i : I) := terms.get i
  let connected (i : I) := (pairingGraph Sigma.fst (term i).2).reachableSetoid = ⊤
  let fastOK := planeInternalSlots D ≠ []
  let H (i : I) (u) (x : Position) :=
    (∏ b, fermiPhase (c b) x) *
      ((term i).1 * ((term i).2.map (fun l => dressedLine J z (W u x l.1) (W u x l.2))).prod *
        ∏ i, fieldSymbol (γ i) (k i) (planeFieldAt (W u x (D.external i))))
  let G (i : I) (u) (x : Position) := if fastOK ∧ connected i then H i u x else 0
  have hTerm (i : I) :
      ∃ (e : Fin (n + 1) ≃ U) (m : ℕ) (K : FreeMomenta m → FreeMomenta n)
        (g : FreeMomenta m → ℂ),
        Measurable K ∧ Integrable g ∧
        (∀ p, g p ≠ 0 → ∀ b, torusConservingMomenta (c ∘ e) (K p) b ∈ allowedModes J) ∧
        ∀ u, HasSum (G i u)
          (∫ p, (∏ b, positionCharacter (-(torusConservingMomenta (c ∘ e) (K p) b)) (u (e b))) * g p) := by
    by_cases hi : fastOK ∧ connected i
    · simp only [G, ite_eq_left hi]
      exact printedBranchPointPairing_hasSum_fourierIntegral hJ z hz D (term i)
        (List.get_mem _ _) hi.2 r v c γ k hk
    · refine ⟨e₀, 0, 0, 0, measurable_const, integrable_zero _ _ _, by simp, fun u => ?_⟩
      simpa only [G, ite_eq_right hi, Pi.zero_apply, mul_zero, integral_zero] using
        (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0)
  choose e m K g hK hg hSupport hSum using hTerm
  refine ⟨e, m, K, g, hK, hg, hSupport, fun u => ?_⟩
  refine ((hasSum_sum (s := Finset.univ) fun i _ => hSum i u).mul_left (planeExternalSign D)).congr_fun
    fun x => ?_
  let F (b : PlaneSlot D.degree) := planeFieldAt (W u x b)
  let phase := ∏ b, fermiPhase (c b) x
  change phase * parentOrderedSymbol (dressedLine J z) F D.external γ k =
    planeExternalSign D * ∑ i, G i u x
  have hOrder : parentOrderedSymbol (dressedLine J z) F D.external γ k =
      if (planeInternalSlots D).isEmpty then 0 else
        planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine J z) Sigma.fst
          (planeInternalSlots D) F * ∏ j, fieldSymbol (γ j) (k j) (F (D.external j)) := rfl
  rw [hOrder]
  by_cases he : planeInternalSlots D = []
  · simp [G, fastOK, he]
  · simp only [List.isEmpty_iff, he, ite_false, planeGroupedConnectedPfaffian_eq_connected_terms]
    let f (i : I) := if connected i then
      (term i).1 * ((term i).2.map (fun l => dressedLine J z (W u x l.1) (W u x l.2))).prod else 0
    have hf : ((terms.map fun t =>
        if (pairingGraph Sigma.fst t.2).reachableSetoid = ⊤ then
          t.1 * (t.2.map fun e => planeFieldCovariance (dressedLine J z) (F e.1) (F e.2)).prod
        else 0).sum) = ∑ i : I, f i := by
      let φ (t : ℂ × List (PlaneSlot D.degree × PlaneSlot D.degree)) :=
        if (pairingGraph Sigma.fst t.2).reachableSetoid = ⊤ then
          t.1 * (t.2.map fun e => planeFieldCovariance (dressedLine J z) (F e.1) (F e.2)).prod
        else 0
      change (terms.map φ).sum = _
      calc
        _ = ((List.ofFn terms.get).map φ).sum :=
          congrArg (fun l => (l.map φ).sum) (List.ofFn_get terms).symm
        _ = ∑ i : I, f i := by
          rw [List.map_ofFn, List.sum_ofFn]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Function.comp_apply, f, φ, term, connected, F, planeFieldCovariance_at]
    change phase * (planeExternalSign D * _ * _) = _
    rw [hf]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : connected i
    · have hConnected : fastOK ∧ connected i := ⟨he, hi⟩
      simp only [G, ite_eq_left hConnected, f, ite_eq_left hi, H, F, phase]
      ring
    · simp [G, f, hi]

end TiltedIsing.Impl.Reference.GMT17Printed
