-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedPlacement
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPairingSlots
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import all TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import Mathlib.Tactic

/-! # One fast leg of a translated mixed quadratic child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Translate just the two fields of a quadratic child. -/
def secondMixedChildPlacedLeg {α : Type*} (u : Fin 2 → Leg) (v : α → Leg)
    (x : Position) : Fin 2 ⊕ α → Leg :=
  Sum.elim (fun i => (x + (u i).1, (u i).2)) v

private theorem eq_or_eq_of_two (f l i : Fin 2) (h : f ≠ l) : i = f ∨ i = l := by
  revert f l i
  decide

private theorem secondMixedChild_oneFast_oriented_hasSum_zero {α : Type*}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (f l : Fin 2) (hcolor : (u f).2 ≠ (u l).2)
    (e : (Fin 2 ⊕ α) × (Fin 2 ⊕ α)) (a : α)
    (he : e = (Sum.inl f, Sum.inr a) ∨ e = (Sum.inr a, Sum.inl f))
    {k : Momentum} (hk : k ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase (u f).2 x * fermiPhase (u l).2 x) *
        (dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1)
          (secondMixedChildPlacedLeg u v x e.2) *
            positionCharacter (-k) (x + (u l).1))) 0 := by
  by_cases ha : (v a).2 = (u f).2
  · have H := secondMixedFastWave_hasSum_zero hcolor z hD hZ (u f).1 (v a).1 hk
    have hv : v a = ((v a).1, (u f).2) := Prod.ext rfl ha
    rcases he with rfl | rfl
    · have H' := H.mul_right (positionCharacter (-k) (u l).1)
      rw [zero_mul] at H'
      refine H'.congr_fun fun x => ?_
      change (fermiPhase _ x * fermiPhase _ x) *
        (dressedLine 1 z (x + (u f).1, (u f).2) (v a) *
          positionCharacter (-k) (x + (u l).1)) = _
      rw [positionCharacter_add, hv]
      ring
    · have H' := H.mul_right (-positionCharacter (-k) (u l).1)
      rw [zero_mul] at H'
      refine H'.congr_fun fun x => ?_
      change (fermiPhase _ x * fermiPhase _ x) *
        (dressedLine 1 z (v a) (x + (u f).1, (u f).2) *
          positionCharacter (-k) (x + (u l).1)) = _
      have hs := planeCovariance_skew_of_norm_lt_one 1 hz (v a) (x + (u f).1, (u f).2)
      rw [positionCharacter_add, (show dressedLine 1 z (v a) (x + (u f).1, (u f).2) =
        -dressedLine 1 z (x + (u f).1, (u f).2) (v a) from hs), hv]
      ring
  · refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    rcases he with rfl | rfl
    · simp [secondMixedChildPlacedLeg, dressedLine, planeCovariance, Ne.symm ha]
    · simp [secondMixedChildPlacedLeg, dressedLine, planeCovariance, ha]

/-- A Pfaffian pairing with one fast leg at a mixed quadratic child
vanishes after the child's translation is summed. The full product of
all other lines stays as a common signed factor. -/
theorem secondMixedChild_oneFast_pairing_hasSum_zero {α : Type*}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (f l : Fin 2) (hfl : f ≠ l)
    (hcolor : (u f).2 ≠ (u l).2)
    (fast : List (Fin 2 ⊕ α)) (hfast : fast.Nodup) (hf : Sum.inl f ∈ fast)
    (hl : Sum.inl l ∉ fast) (t : ℂ × List ((Fin 2 ⊕ α) × (Fin 2 ⊕ α)))
    (ht : t ∈ pfaffianTerms fast.length fast)
    {k : Momentum} (hk : k ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase (u f).2 x * fermiPhase (u l).2 x) *
        ((t.2.map fun e =>
          dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1)
            (secondMixedChildPlacedLeg u v x e.2)).prod *
          positionCharacter (-k) (x + (u l).1))) 0 := by
  classical
  obtain ⟨e, ⟨he, hin⟩, _⟩ := pfaffianTerms_unique_pair ht hfast hf
  let G (x : Position) (p : (Fin 2 ⊕ α) × (Fin 2 ⊕ α)) :=
    dressedLine 1 z (secondMixedChildPlacedLeg u v x p.1) (secondMixedChildPlacedLeg u v x p.2)
  have hends := ((pfaffianTerms_slots_perm _ _ _ ht).nodup_iff.mpr hfast)
  have hre := (List.perm_cons_erase he).flatMap_right (fun p => [p.1, p.2])
  have hn := hre.nodup_iff.mp hends
  simp only [List.flatMap_cons] at hn
  have hn' := List.nodup_append'.mp hn
  have he_ne : e.1 ≠ e.2 := by
    have h := hn'.1
    simpa using h
  have hother (i : Fin 2) (hi : Sum.inl i ∈ fast) : i = f := by
    rcases eq_or_eq_of_two f l i hfl with rfl | rfl
    · rfl
    · exact (hl hi).elim
  have hform : ∃ a : α, e = (Sum.inl f, Sum.inr a) ∨ e = (Sum.inr a, Sum.inl f) := by
    obtain ⟨p, q⟩ := e
    change Sum.inl f = p ∨ Sum.inl f = q at hin
    rcases hin with h | h
    · subst p
      cases q with
      | inl i =>
        have hi := hother i (pfaffianTerms_pair_mem ht he).2
        exact (he_ne (congrArg Sum.inl hi.symm)).elim
      | inr a => exact ⟨a, Or.inl rfl⟩
    · subst q
      cases p with
      | inl i =>
        have hi := hother i (pfaffianTerms_pair_mem ht he).1
        exact (he_ne (congrArg Sum.inl hi)).elim
      | inr a => exact ⟨a, Or.inr rfl⟩
  obtain ⟨a, ha⟩ := hform
  have hrest (x : Position) (p : (Fin 2 ⊕ α) × (Fin 2 ⊕ α)) (hp : p ∈ t.2.erase e) :
      G x p = G 0 p := by
    have hmem := pfaffianTerms_pair_mem ht (List.mem_of_mem_erase hp)
    have hnF (c : Fin 2 ⊕ α) (hc : c ∈ [p.1, p.2]) (hf' : c ∈ fast) :
        ∀ i : Fin 2, c ≠ Sum.inl i := by
      intro i hi
      have hif := hother i (hi ▸ hf')
      subst i
      apply hn'.2.2
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hin
      · exact List.mem_flatMap.mpr ⟨p, hp, hi ▸ hc⟩
    have hb (c : Fin 2 ⊕ α) (hc : c ∈ [p.1, p.2]) (hf' : c ∈ fast) :
        secondMixedChildPlacedLeg u v x c = secondMixedChildPlacedLeg u v 0 c := by
      cases c with
      | inl i => exact (hnF _ hc hf' i rfl).elim
      | inr _ => rfl
    apply congrArg₂ (dressedLine 1 z)
    · exact hb p.1 (by simp) hmem.1
    · exact hb p.2 (by simp) hmem.2
  let R := ((t.2.erase e).map (G 0)).prod
  have hprod (x : Position) : (t.2.map (G x)).prod = G x e * R := by
    have h := ((List.perm_cons_erase he).map (G x)).prod_eq
    have hm := List.map_congr_left (hrest x)
    simpa only [List.map_cons, List.prod_cons, hm, R] using h
  have H := secondMixedChild_oneFast_oriented_hasSum_zero z hD hZ hz u v f l hcolor e a ha hk
  have H' := H.mul_right R
  rw [zero_mul] at H'
  refine H'.congr_fun fun x => ?_
  change _ * ((t.2.map (G x)).prod * _) = _ * (G x e * _) * R
  rw [hprod]
  ring

/-- If exactly one slot of the translated mixed child is fast, the
complete signed connected Pfaffian times the slow Fourier leg has zero
translation sum. This expands only the finite pairing list at the
specified fast slots. -/
theorem secondMixedChild_oneFast_connectedPfaffian_hasSum_zero {α : Type*} {s : ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (f l : Fin 2) (hfl : f ≠ l)
    (hcolor : (u f).2 ≠ (u l).2)
    (vertex : Fin 2 ⊕ α → Fin (s + 1)) (fast : List (Fin 2 ⊕ α))
    (hfast : fast.Nodup) (hf : Sum.inl f ∈ fast) (hl : Sum.inl l ∉ fast)
    {k : Momentum} (hk : k ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase (u f).2 x * fermiPhase (u l).2 x) *
        (planeGroupedConnectedPfaffian (dressedLine 1 z) vertex fast
          (fun b => planeFieldAt (secondMixedChildPlacedLeg u v x b)) *
          positionCharacter (-k) (x + (u l).1))) 0 := by
  classical
  let Pairing := ℂ × List ((Fin 2 ⊕ α) × (Fin 2 ⊕ α))
  let L := pfaffianTerms fast.length fast
  let W (t : Pairing) (x : Position) :=
    (t.2.map fun e => dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1)
      (secondMixedChildPlacedLeg u v x e.2)).prod
  let Φ (x : Position) := fermiPhase (u f).2 x * fermiPhase (u l).2 x
  let E (x : Position) := positionCharacter (-k) (x + (u l).1)
  let R (t : Pairing) (x : Position) :=
    if (pairingGraph vertex t.2).reachableSetoid = ⊤ then t.1 * W t x else 0
  have hterm (t : Pairing) (ht : t ∈ L) : HasSum (fun x => Φ x * (R t x * E x)) 0 := by
    by_cases hc : (pairingGraph vertex t.2).reachableSetoid = ⊤
    · have H := (secondMixedChild_oneFast_pairing_hasSum_zero z hD hZ hz u v f l hfl
        hcolor fast hfast hf hl t ht hk).mul_left t.1
      rw [mul_zero] at H
      refine H.congr_fun fun x => ?_
      change Φ x * (R t x * E x) = t.1 * (Φ x * (W t x * E x))
      rw [show R t x = t.1 * W t x from if_pos hc]
      ring
    · simp only [R, if_neg hc, zero_mul, mul_zero, hasSum_zero]
  have hsum (l : List Pairing) (hl' : ∀ t ∈ l, t ∈ L) :
      HasSum (fun x => (l.map fun t => Φ x * (R t x * E x)).sum) 0 := by
    induction l with
    | nil => exact hasSum_zero
    | cons t l ih =>
      have ht := hterm t (hl' t List.mem_cons_self)
      have htl := ih (fun a ha => hl' a (List.mem_cons_of_mem _ ha))
      simpa only [List.map_cons, List.sum_cons, add_zero] using ht.add htl
  refine (hsum L fun _ h => h).congr_fun fun x => ?_
  rw [planeGroupedConnectedPfaffian_eq_connected_terms]
  simp only [planeFieldCovariance_at]
  change Φ x * ((L.map fun t => R t x).sum * E x) = _
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]

private theorem secondMixedChild_twoFast_line_orientation {α : Type*} (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (u : Fin 2 → Leg) (v : α → Leg) (i : Fin 2) (a : α)
    (e : (Fin 2 ⊕ α) × (Fin 2 ⊕ α))
    (he : e = (Sum.inl i, Sum.inr a) ∨ e = (Sum.inr a, Sum.inl i)) :
    ∃ ε : ℂ, ∀ x : Position,
      dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1) (secondMixedChildPlacedLeg u v x e.2) =
        ε * dressedLine 1 z (x + (u i).1, (u i).2) ((v a).1, (u i).2) := by
  by_cases hc : (v a).2 = (u i).2
  · have hv : v a = ((v a).1, (u i).2) := Prod.ext rfl hc
    rcases he with rfl | rfl
    · refine ⟨1, fun x => ?_⟩
      change dressedLine 1 z (x + (u i).1, (u i).2) (v a) = _
      rw [one_mul, hv]
    · refine ⟨-1, fun x => ?_⟩
      change dressedLine 1 z (v a) (x + (u i).1, (u i).2) = _
      rw [neg_one_mul]
      exact (planeCovariance_skew_of_norm_lt_one 1 hz _ _).trans
        (congrArg (fun b => -dressedLine 1 z (x + (u i).1, (u i).2) b) hv)
  · refine ⟨0, fun x => ?_⟩
    rcases he with rfl | rfl
    · simp [secondMixedChildPlacedLeg, dressedLine, planeCovariance, Ne.symm hc]
    · simp [secondMixedChildPlacedLeg, dressedLine, planeCovariance, hc]

/-- If both mixed slots are fast, a pairing that joins them directly
contains an off-diagonal line. Otherwise the two distinct incident
lines give the mixed convolution at the translated child. -/
theorem secondMixedChild_twoFast_pairing_hasSum_zero {α : Type*}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (fast : List (Fin 2 ⊕ α)) (hfast : fast.Nodup)
    (h₀ : Sum.inl 0 ∈ fast) (h₁ : Sum.inl 1 ∈ fast)
    (t : ℂ × List ((Fin 2 ⊕ α) × (Fin 2 ⊕ α)))
    (ht : t ∈ pfaffianTerms fast.length fast) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        (t.2.map fun e => dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1)
          (secondMixedChildPlacedLeg u v x e.2)).prod) 0 := by
  classical
  let Slot := Fin 2 ⊕ α
  let Edge := Slot × Slot
  let A : Slot := Sum.inl 0
  let B : Slot := Sum.inl 1
  have hAB : A ≠ B := fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h)
  let G (x : Position) (e : Edge) :=
    dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1) (secondMixedChildPlacedLeg u v x e.2)
  obtain ⟨e, ⟨he, heA⟩, unA⟩ := pfaffianTerms_unique_pair ht hfast h₀
  obtain ⟨g, ⟨hg, hgB⟩, unB⟩ := pfaffianTerms_unique_pair ht hfast h₁
  change A = e.1 ∨ A = e.2 at heA
  change B = g.1 ∨ B = g.2 at hgB
  have hnd := (pfaffianTerms_slots_perm _ _ _ ht).nodup_iff.mpr hfast
  by_cases heg : e = g
  · have hB : B = e.1 ∨ B = e.2 := heg ▸ hgB
    have hform : e = (A, B) ∨ e = (B, A) := by
      rcases e with ⟨x, y⟩
      rcases heA with h | h <;> rcases hB with h' | h'
      · exact (hAB (h.trans h'.symm)).elim
      · exact Or.inl (Prod.ext h.symm h'.symm)
      · exact Or.inr (Prod.ext h'.symm h.symm)
      · exact (hAB (h.trans h'.symm)).elim
    have hzero (x : Position) : G x e = 0 := by
      rcases hform with h | h <;>
        simp [h, G, A, B, secondMixedChildPlacedLeg, dressedLine, planeCovariance, hcolor, hcolor.symm]
    refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    change _ * (t.2.map (G x)).prod = 0
    have hp := ((List.perm_cons_erase he).map (G x)).prod_eq
    rw [hp, List.map_cons, List.prod_cons, hzero, zero_mul, mul_zero]
  · have hshape (f l : Fin 2) (hfl : f ≠ l) (p : Edge)
        (hf : Sum.inl f = p.1 ∨ Sum.inl f = p.2)
        (hl : ¬ (Sum.inl l = p.1 ∨ Sum.inl l = p.2))
        (hne : p.1 ≠ p.2) :
        ∃ a : α, p = (Sum.inl f, Sum.inr a) ∨ p = (Sum.inr a, Sum.inl f) := by
      obtain ⟨x, y⟩ := p
      change Sum.inl f = x ∨ Sum.inl f = y at hf
      change ¬ (Sum.inl l = x ∨ Sum.inl l = y) at hl
      rcases hf with h | h
      · subst x
        cases y with
        | inl i =>
          rcases eq_or_eq_of_two f l i hfl with rfl | rfl
          · exact (hne rfl).elim
          · exact (hl (Or.inr rfl)).elim
        | inr a => exact ⟨a, Or.inl rfl⟩
      · subst y
        cases x with
        | inl i =>
          rcases eq_or_eq_of_two f l i hfl with rfl | rfl
          · exact (hne rfl).elim
          · exact (hl (Or.inl rfl)).elim
        | inr a => exact ⟨a, Or.inr rfl⟩
    have hne (p : Edge) (hp : p ∈ t.2) : p.1 ≠ p.2 := by
      have h := ((List.perm_cons_erase hp).flatMap_right (fun b => [b.1, b.2])).nodup_iff.mp hnd
      have hn := (List.nodup_append'.mp h).1
      simpa using hn
    obtain ⟨a, ha⟩ := hshape 0 1 (by decide) e heA
      (fun h => heg (unB e ⟨he, h⟩)) (hne e he)
    obtain ⟨b, hb⟩ := hshape 1 0 (by decide) g hgB
      (fun h => heg ((unA g ⟨hg, h⟩).symm)) (hne g hg)
    obtain ⟨ε, hε⟩ := secondMixedChild_twoFast_line_orientation z hz u v 0 a e ha
    obtain ⟨δ, hδ⟩ := secondMixedChild_twoFast_line_orientation z hz u v 1 b g hb
    let R := (t.2.erase e).erase g
    have hperm : t.2.Perm (e :: g :: R) :=
      (List.perm_cons_erase he).trans
        ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm heg)).mpr hg)).cons e)
    have hnd' := (hperm.flatMap_right (fun p => [p.1, p.2])).nodup_iff.mp hnd
    change ([e.1, e.2] ++ [g.1, g.2] ++ R.flatMap (fun p => [p.1, p.2])).Nodup at hnd'
    have hfixed (x : Position) (p : Edge) (hp : p ∈ R) : G x p = G 0 p := by
      have hsep := (List.nodup_append'.mp hnd').2.2
      have hq (c : Slot) (hc : c ∈ [p.1, p.2]) :
          secondMixedChildPlacedLeg u v x c = secondMixedChildPlacedLeg u v 0 c := by
        cases c with
        | inr _ => rfl
        | inl i =>
          have hR : Sum.inl i ∈ R.flatMap (fun p => [p.1, p.2]) :=
            List.mem_flatMap.mpr ⟨p, hp, hc⟩
          have hpre : Sum.inl i ∈ [e.1, e.2] ++ [g.1, g.2] := by
            rcases eq_or_eq_of_two 0 1 i (by decide) with rfl | rfl
            · exact List.mem_append_left _ (by simpa using heA)
            · exact List.mem_append_right _ (by simpa using hgB)
          exact (hsep hpre hR).elim
      exact congrArg₂ (dressedLine 1 z) (hq p.1 (by simp)) (hq p.2 (by simp))
    let C := (R.map (G 0)).prod
    let L (i : Fin 2) (c : α) (x : Position) :=
      dressedLine 1 z (x + (u i).1, (u i).2) ((v c).1, (u i).2)
    have hprod (x : Position) : (t.2.map (G x)).prod = (ε * L 0 a x) * ((δ * L 1 b x) * C) := by
      have hp := (hperm.map (G x)).prod_eq
      simp only [List.map_cons, List.prod_cons, List.map_congr_left (hfixed x)] at hp
      rw [hp]
      dsimp only [G, L, C]
      rw [hε, hδ]
    have H := (secondMixedTwoFastLines_hasSum_zero hcolor z hD hZ (u 0).1 (u 1).1
      (v a).1 (v b).1).mul_right (ε * δ * C)
    rw [zero_mul] at H
    refine H.congr_fun fun x => ?_
    change _ * (t.2.map (G x)).prod =
      ((fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) * (L 0 a x * L 1 b x)) * (ε * δ * C)
    rw [hprod]
    ring

private theorem secondMixedChild_twoFast_connectedPfaffian_hasSum_zero {α : Type*} {s : ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (vertex : Fin 2 ⊕ α → Fin (s + 1)) (fast : List (Fin 2 ⊕ α))
    (hfast : fast.Nodup) (h₀ : Sum.inl 0 ∈ fast) (h₁ : Sum.inl 1 ∈ fast) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        planeGroupedConnectedPfaffian (dressedLine 1 z) vertex fast
          (fun b => planeFieldAt (secondMixedChildPlacedLeg u v x b))) 0 := by
  classical
  let Pairing := ℂ × List ((Fin 2 ⊕ α) × (Fin 2 ⊕ α))
  let L := pfaffianTerms fast.length fast
  let W (t : Pairing) (x : Position) :=
    (t.2.map fun e => dressedLine 1 z (secondMixedChildPlacedLeg u v x e.1)
      (secondMixedChildPlacedLeg u v x e.2)).prod
  let Φ (x : Position) := fermiPhase (u 0).2 x * fermiPhase (u 1).2 x
  let R (t : Pairing) (x : Position) :=
    if (pairingGraph vertex t.2).reachableSetoid = ⊤ then t.1 * W t x else 0
  have hterm (t : Pairing) (ht : t ∈ L) : HasSum (fun x => Φ x * R t x) 0 := by
    by_cases hc : (pairingGraph vertex t.2).reachableSetoid = ⊤
    · have H := (secondMixedChild_twoFast_pairing_hasSum_zero z hD hZ hz u v hcolor
        fast hfast h₀ h₁ t ht).mul_left t.1
      rw [mul_zero] at H
      refine H.congr_fun fun x => ?_
      change Φ x * R t x = t.1 * (Φ x * W t x)
      rw [show R t x = t.1 * W t x from if_pos hc]
      ring
    · simp only [R, if_neg hc, mul_zero, hasSum_zero]
  have hsum (l : List Pairing) (hl : ∀ t ∈ l, t ∈ L) :
      HasSum (fun x => (l.map fun t => Φ x * R t x).sum) 0 := by
    induction l with
    | nil => exact hasSum_zero
    | cons t l ih =>
      have ht := hterm t (hl t List.mem_cons_self)
      have htl := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      simpa only [List.map_cons, List.sum_cons, add_zero] using ht.add htl
  refine (hsum L fun _ h => h).congr_fun fun x => ?_
  rw [planeGroupedConnectedPfaffian_eq_connected_terms]
  simp only [planeFieldCovariance_at]
  change Φ x * (L.map fun t => R t x).sum = _
  rw [← List.sum_map_mul_left]

/-- At fixed valences and fixed other positions, the full signed parent
Pfaffian has zero translation sum for a mixed quadratic child. The
nonempty fast complement selects the fast parent. The factors in the
product over the slow slots are the outgoing waves at that child.
The remaining waves and insertion coefficients are constant in the
child translation and can be multiplied into this `HasSum`. -/
theorem secondMixedChild_parent_translation_zero {α : Type*} [DecidableEq α] {s : ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : α → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (vertex : Fin 2 ⊕ α → Fin (s + 1)) (root : Fin (s + 1))
    (hother : ∀ i, vertex (Sum.inr i) ≠ root)
    (fast : List (Fin 2 ⊕ α)) (hfast : fast.Nodup) (hn : fast ≠ [])
    (k : Fin 2 → Momentum) (hk : ∀ i, Sum.inl i ∉ fast → k i ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        (planeGroupedConnectedPfaffian (dressedLine 1 z) vertex fast
          (fun b => planeFieldAt (secondMixedChildPlacedLeg u v x b)) *
        ∏ i, if Sum.inl i ∈ fast then 1 else positionCharacter (-(k i)) (x + (u i).1))) 0 := by
  by_cases h₀ : (Sum.inl 0 : Fin 2 ⊕ α) ∈ fast <;>
    by_cases h₁ : (Sum.inl 1 : Fin 2 ⊕ α) ∈ fast
  · simpa only [Fin.prod_univ_two, if_pos h₀, if_pos h₁, mul_one] using
      secondMixedChild_twoFast_connectedPfaffian_hasSum_zero z hD hZ hz u v hcolor
        vertex fast hfast h₀ h₁
  · simpa only [Fin.prod_univ_two, if_pos h₀, if_neg h₁, one_mul] using
      secondMixedChild_oneFast_connectedPfaffian_hasSum_zero z hD hZ hz u v 0 1 (by decide)
        hcolor vertex fast hfast h₀ h₁ (hk 1 h₁)
  · have H := secondMixedChild_oneFast_connectedPfaffian_hasSum_zero z hD hZ hz u v 1 0
      (by decide) hcolor.symm vertex fast hfast h₁ h₀ (hk 0 h₀)
    refine H.congr_fun fun x => ?_
    simp only [Fin.prod_univ_two, if_neg h₀, if_pos h₁, mul_one]
    rw [mul_comm (fermiPhase (u 0).2 x) (fermiPhase (u 1).2 x)]
  · have hno (b : Fin 2 ⊕ α) (hb : b ∈ fast) : vertex b ≠ root := by
      cases b with
      | inl i =>
        rcases eq_or_eq_of_two 0 1 i (by decide) with rfl | rfl
        · exact (h₀ hb).elim
        · exact (h₁ hb).elim
      | inr i => exact hother i
    have hs : 0 < s := by
      by_contra! h
      have hs' : s = 0 := Nat.eq_zero_of_le_zero h
      subst s
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil fast hn
      exact hno b hb (Fin.eq_zero (vertex b) |>.trans (Fin.eq_zero root).symm)
    refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    rw [planeGroupedConnectedPfaffian_eq_zero_of_no_fast_child hs _ vertex fast _ root hno,
      zero_mul, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
