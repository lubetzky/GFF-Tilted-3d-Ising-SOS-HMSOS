-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneConnected
public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedFields
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedConnectedPfaffian
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Grouped connected contractions on finite field words

Each fast slot carries a field probe. The mask acts on distinguishable
slots, so replacing a field by a difference has no effect on the
connected partition formula or the global order used for its signs.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem planePfaffian_congr_on {α : Type*} {C D : α → α → ℂ}
    (fuel : ℕ) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, C a b = D a b) :
    planePfaffian C fuel l = planePfaffian D fuel l := by
  induction fuel generalizing l with
  | zero => cases l <;> rfl
  | succ fuel ih =>
    cases l with
    | nil => rfl
    | cons a tail =>
      simp only [planePfaffian]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h a (by simp) (tail.get i) (List.mem_cons_of_mem _ (List.get_mem _ _))]
      rw [ih (tail.eraseIdx i) (fun b hb c hc =>
        h b (List.mem_cons_of_mem _ ((List.eraseIdx_sublist _ _).subset hb))
          c (List.mem_cons_of_mem _ ((List.eraseIdx_sublist _ _).subset hc)))]

private abbrev PlaneSlotPairing (α : Type*) :=
  α → α → PlaneField →ₗ[ℂ] PlaneField →ₗ[ℂ] ℂ

private def planeSlotEntries {α : Type*} (B : PlaneSlotPairing α)
    (F : α → PlaneField) (a b : α) : ℂ :=
  B a b (F a) (F b)

private theorem planePfaffian_congr_fields {α : Type*} (B : PlaneSlotPairing α)
    (fuel : ℕ) (l : List α) {F G : α → PlaneField} (h : ∀ a ∈ l, F a = G a) :
    planePfaffian (planeSlotEntries B F) fuel l = planePfaffian (planeSlotEntries B G) fuel l :=
  planePfaffian_congr_on fuel l (fun a ha b hb => by simp only [planeSlotEntries, h a ha, h b hb])

private theorem planePfaffian_diag_difference {α : Type*}
    (B : PlaneSlotPairing α) {F G H : α → PlaneField} {x : α}
    (hx : F x = G x - H x)
    (hs : ∀ y, y ≠ x → F y = G y ∧ F y = H y)
    {l : List α} (fuel : ℕ) (hmem : x ∈ l) (hn : l.Nodup) :
    planePfaffian (planeSlotEntries B F) fuel l =
      planePfaffian (planeSlotEntries B G) fuel l -
        planePfaffian (planeSlotEntries B H) fuel l := by
  classical
  induction fuel generalizing l with
  | zero =>
    cases l with
    | nil => simp at hmem
    | cons => simp only [planePfaffian, sub_self]
  | succ fuel ih =>
    obtain _ | ⟨a, tail⟩ := l
    · simp at hmem
    simp only [planePfaffian, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let b := tail.get i
    let rest := tail.eraseIdx i
    have ha : a ∉ tail := (List.nodup_cons.mp hn).1
    have htail : tail.Nodup := (List.nodup_cons.mp hn).2
    have hb : b ∈ tail := List.get_mem _ _
    have hsub : rest ⊆ tail := (List.eraseIdx_sublist _ _).subset
    have hperm : (b :: rest).Perm tail := List.getElem_cons_eraseIdx_perm i.isLt
    have hbrest : b ∉ rest := (List.nodup_cons.mp (hperm.nodup_iff.mpr htail)).1
    have hcongr (hxr : x ∉ rest) :
        planePfaffian (planeSlotEntries B F) fuel rest =
            planePfaffian (planeSlotEntries B G) fuel rest ∧
          planePfaffian (planeSlotEntries B F) fuel rest =
            planePfaffian (planeSlotEntries B H) fuel rest := by
      have hnex (y : α) (hy : y ∈ rest) : y ≠ x := fun h => hxr (h ▸ hy)
      exact ⟨planePfaffian_congr_fields B fuel rest (fun y hy => (hs y (hnex y hy)).1),
        planePfaffian_congr_fields B fuel rest (fun y hy => (hs y (hnex y hy)).2)⟩
    change (-1 : ℂ) ^ i.val * planeSlotEntries B F a b *
          planePfaffian (planeSlotEntries B F) fuel rest =
        (-1 : ℂ) ^ i.val * planeSlotEntries B G a b *
          planePfaffian (planeSlotEntries B G) fuel rest -
        (-1 : ℂ) ^ i.val * planeSlotEntries B H a b *
          planePfaffian (planeSlotEntries B H) fuel rest
    by_cases hax : a = x
    · subst x
      have heq := hs b (show b ≠ a from fun e => ha (e ▸ hb))
      obtain ⟨hg, hh⟩ := hcongr (fun hr => ha (hsub hr))
      rw [← hg, ← hh]
      simp only [planeSlotEntries, ← heq.1, ← heq.2, hx, map_sub, LinearMap.sub_apply]
      ring
    by_cases hbx : b = x
    · obtain ⟨hg, hh⟩ := hcongr (hbx ▸ hbrest)
      rw [← hg, ← hh]
      simp only [planeSlotEntries, ← (hs a hax).1, ← (hs a hax).2, hbx, hx, map_sub]
      ring
    have hxrest : x ∈ rest := by
      have hxt : x ∈ tail := (List.mem_cons.mp hmem).resolve_left (Ne.symm hax)
      exact (List.mem_cons.mp (hperm.mem_iff.mpr hxt)).resolve_left (Ne.symm hbx)
    rw [ih hxrest (List.nodup_cons.mp (hperm.nodup_iff.mpr htail)).2]
    simp only [planeSlotEntries, ← (hs a hax).1, ← (hs a hax).2,
      ← (hs b hbx).1, ← (hs b hbx).2]
    ring

/-- In the entire connected Pfaffian, subtracting two fields in a single
fast slot subtracts their two contractions. The proof uses that each
occurrence is used at most once in the ordered fast word. This is the
finite cancellation needed before an estimate of the signed grouped
datum in (6.55)–(6.59). -/
theorem planeGroupedConnectedPfaffian_difference {s : ℕ} {α : Type*}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) {fast : List α} {x : α}
    (hmem : x ∈ fast) (hn : fast.Nodup) {F G H : α → PlaneField}
    (hx : F x = G x - H x)
    (hs : ∀ y, y ≠ x → F y = G y ∧ F y = H y) :
    planeGroupedConnectedPfaffian C vertex fast F =
      planeGroupedConnectedPfaffian C vertex fast G -
        planeGroupedConnectedPfaffian C vertex fast H := by
  classical
  simp only [planeGroupedConnectedPfaffian, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  let B : PlaneSlotPairing α := fun a b =>
    if P.part (vertex a) = P.part (vertex b) then planeFieldCovariance C else 0
  have hB (E : α → PlaneField) :
      planeSlotEntries B E = fun b c =>
        if P.part (vertex b) = P.part (vertex c) then
          planeFieldCovariance C (E b) (E c) else 0 := by
    funext b c
    by_cases h : P.part (vertex b) = P.part (vertex c) <;>
      simp [planeSlotEntries, B, h]
  rw [← hB F, ← hB G, ← hB H,
    planePfaffian_diag_difference B hx hs fast.length hmem hn, mul_sub]

/-- Replacing each probe by the field at a single leg recovers the
truncated expectation for the original fixed datum. -/
theorem planeGroupedConnectedPfaffian_at {s m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg) :
    planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D)
        (fun b => planeFieldAt (planeDatumLeg D w b)) =
      planeConnectedPfaffian C D w := by
  simp only [planeGroupedConnectedPfaffian, planeConnectedPfaffian, planeFieldCovariance_at]

/-- A signed connected block followed by extraction of its surviving
fields in the alternating ordered-word convention. The scalar weight
and shuffle sign of the insertion word are independent of the probes. -/
noncomputable def planeGroupedSelectedCoefficient {s m : ℕ} {α : Type*}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α)
    (external : Fin (2 * (m + 1)) ↪ α) (F : α → PlaneField)
    (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  planeGroupedConnectedPfaffian C vertex fast F * planeFieldWordCoefficient (F ∘ external) w

private theorem planeDatumLeg_external {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (i : Fin (2 * (m + 1))) :
    planeDatumLeg D w (D.external i) = w i := by
  classical
  have h : D.external i ∈ Set.range D.external := Set.mem_range_self i
  unfold planeDatumLeg
  rw [dif_pos h, D.external.injective (Classical.choose_spec h)]

/-- At a point datum, the grouped coefficient has the same
Pfaffian and external prefactor as the raw coefficient. The shuffle
sign and the insertion weights are additional scalar factors in both
formulations. -/
theorem planeGroupedSelectedCoefficient_at_of_injective {s m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg) (hw : Function.Injective w) :
    planeGroupedSelectedCoefficient C Sigma.fst (planeInternalSlots D) D.external
        (fun b => planeFieldAt (planeDatumLeg D w b)) w =
      planeConnectedPfaffian C D w *
        (((2 * (m + 1)).factorial : ℂ)⁻¹ * ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) := by
  rw [planeGroupedSelectedCoefficient, planeGroupedConnectedPfaffian_at]
  simp only [Function.comp_def, planeDatumLeg_external]
  rw [planeFieldWordCoefficient_at_self_of_injective w hw]

private theorem planeGroupedConnectedPfaffian_congr {s : ℕ} {α : Type*}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α) {F G : α → PlaneField}
    (h : ∀ b ∈ fast, F b = G b) :
    planeGroupedConnectedPfaffian C vertex fast F = planeGroupedConnectedPfaffian C vertex fast G := by
  classical
  unfold planeGroupedConnectedPfaffian
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  apply planePfaffian_congr_on
  intro a ha b hb
  rw [h a ha, h b hb]

/-- The extraction and the complete truncated contraction are jointly
linear in an occurrence. This allows the same difference in a renormalized
child whether the next node contracts it or passes it to its parent. -/
theorem planeGroupedSelectedCoefficient_difference {s m : ℕ} {α : Type*}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α)
    (external : Fin (2 * (m + 1)) ↪ α) (w : Fin (2 * (m + 1)) → Leg)
    (hn : fast.Nodup) (hdis : ∀ i, external i ∉ fast)
    {x : α} (hused : x ∈ fast ∨ x ∈ Set.range external) {F G H : α → PlaneField}
    (hx : F x = G x - H x) (hs : ∀ y, y ≠ x → F y = G y ∧ F y = H y) :
    planeGroupedSelectedCoefficient C vertex fast external F w =
      planeGroupedSelectedCoefficient C vertex fast external G w -
        planeGroupedSelectedCoefficient C vertex fast external H w := by
  classical
  unfold planeGroupedSelectedCoefficient
  rcases hused with hfast | ⟨j, rfl⟩
  · have hne (i : Fin (2 * (m + 1))) : external i ≠ x := fun h => hdis i (h ▸ hfast)
    have hFG : F ∘ external = G ∘ external := funext fun i => (hs _ (hne i)).1
    have hFH : F ∘ external = H ∘ external := funext fun i => (hs _ (hne i)).2
    rw [planeGroupedConnectedPfaffian_difference C vertex hfast hn hx hs, ← hFG, ← hFH,
      sub_mul]
  · have he (b : α) (hb : b ∈ fast) : b ≠ external j := fun h => hdis j (h ▸ hb)
    rw [← planeGroupedConnectedPfaffian_congr C vertex fast (fun b hb => (hs _ (he b hb)).1),
      ← planeGroupedConnectedPfaffian_congr C vertex fast (fun b hb => (hs _ (he b hb)).2)]
    let E := F ∘ external
    have hup (U : α → PlaneField) (hU : ∀ y, y ≠ external j → F y = U y) :
        U ∘ external = Function.update E j (U (external j)) := by
      funext i
      by_cases hi : i = j
      · simp [hi]
      · simpa only [Function.comp_apply, Function.update_of_ne hi, E] using
          (hU (external i) (fun h => hi (external.injective h))).symm
    rw [hup G (fun y hy => (hs y hy).1), hup H (fun y hy => (hs y hy).2),
      ← mul_sub, ← planeFieldWordCoefficient_update_sub, ← hx]
    have hE : Function.update E j (F (external j)) = F ∘ external := Function.update_eq_self j E
    rw [hE]

end TiltedIsing.Impl.Reference.GMT17Native
