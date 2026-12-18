-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareMaskCount
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import Mathlib.Tactic

/-! # Ordered black, white and retained blocks of the unary seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical TiltedIsing.Impl.RG

private theorem unaryForall_equiv {A B : Type} (e : A ≃ B) (P : A → Prop) (Q : B → Prop) :
    (∀ b, P (e.symm b) ↔ Q b) ↔ (∀ a, P a ↔ Q (e a)) := by
  constructor
  · intro h a
    simpa only [Equiv.symm_apply_apply] using h (e a)
  · intro h b
    simpa only [Equiv.apply_symm_apply] using h (e.symm b)

private theorem unaryRole_black (p : Prop) [Decidable p] (b : Bool) :
    (if p then FirstTreeFieldRole.external
      else if (jetKernelOneStepColorRepresentative b).1.val % 2 = 0
        then .fastBlack else .fastWhite) = .fastBlack → b = true := by
  cases b <;> by_cases hp : p <;> simp [hp, jetKernelOneStepColorRepresentative]

private theorem unaryRole_white (p : Prop) [Decidable p] (b : Bool) :
    (if p then FirstTreeFieldRole.external
      else if (jetKernelOneStepColorRepresentative b).1.val % 2 = 0
        then .fastBlack else .fastWhite) = .fastWhite → b = false := by
  cases b <;> by_cases hp : p <;> simp [hp, jetKernelOneStepColorRepresentative]

private theorem unaryOrderedMask_iff {m n : ℕ} (d : JetKernelOneStepColorDatum 1)
    (hm : d.pairs = m) (hn : d.external = n) (P : Fin (m + m + n) → Prop)
    (v : Fin (m + m + n) → JetLeg) (hv : ∀ k, (v k).1.val % 2 = 0 ↔ P k) :
    let hc : d.pairs + d.pairs + d.external = m + m + n := by rw [hm, hn]
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    let E := jetKernelOneStepInputEnum (fun i => d.degree i + 2)
    let R (k : Fin n) := E.symm (firstTreeRoleFibreEnum role .external hn k).val
    d.mask 0 (fun j => v (Fin.cast hc ((d.family.words 0).get j))) ↔
      (∀ k : Fin m, P (Fin.castAdd n (Fin.castAdd m k))) ∧
      (∀ k : Fin m, ¬ P (Fin.castAdd n (Fin.natAdd m k))) ∧
      ∀ k : Fin n, (P (Fin.natAdd (m + m) k) ↔ d.color (R k).1 (R k).2 = true) := by
  intro hc role E R
  let e : Fin (d.pairs + d.pairs + d.external) ≃
      Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => d.degree i + 2))) :=
    firstTreeBalancedRoleEnum role d.balanced
  let W (k : Fin (m + m + n)) := E.symm (e (Fin.cast hc.symm k))
  have hword (k : Fin (d.degree 0 + 2)) :
      (d.family.words 0).get (Fin.cast (d.length 0).symm k) = e.symm (E ⟨0, k⟩) := by
    have hget {α β : Type} {l : ℕ} (f : Fin l → α) (g : α → β) (i : Fin l) :
        ((List.ofFn f).map g).get (Fin.cast (by simp) i) = g (f i) := by
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, Fin.val_cast]
    exact hget (fun k => E ⟨0, k⟩) e.symm k
  have hmask :
      d.mask 0 (fun j => v (Fin.cast hc ((d.family.words 0).get j))) ↔
        ∀ s : JetKernelOneStepInputSlots (fun i => d.degree i + 2),
          P (Fin.cast hc (e.symm (E s))) ↔ d.color s.1 s.2 = true := by
    unfold JetKernelOneStepColorDatum.mask
    simp only [hv]
    constructor
    · rintro h ⟨i, k⟩
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simpa only [hword, Fin.cast_cast, Fin.cast_eq_self] using h (Fin.cast (d.length 0).symm k)
    · intro h j
      simpa only [← hword, Fin.cast_cast, Fin.cast_eq_self] using h ⟨0, Fin.cast (d.length 0) j⟩
  rw [hmask]
  have hordered :
      (∀ s : JetKernelOneStepInputSlots (fun i => d.degree i + 2),
        P (Fin.cast hc (e.symm (E s))) ↔ d.color s.1 s.2 = true) ↔
        ∀ k, P k ↔ d.color (W k).1 (W k).2 = true := by
    exact unaryForall_equiv ((finCongr hc.symm).trans (e.trans E.symm)) P
      (fun s => d.color s.1 s.2 = true)
  rw [hordered]
  have hblack (k : Fin m) :
      d.color (W (Fin.castAdd n (Fin.castAdd m k))).1
        (W (Fin.castAdd n (Fin.castAdd m k))).2 = true := by
    let j := Fin.castAdd n (Fin.castAdd m k)
    have hj : Fin.cast hc.symm j =
        Fin.castAdd d.external (Fin.castAdd d.pairs (Fin.cast hm.symm k)) := Fin.ext rfl
    have H : role (e (Fin.cast hc.symm j)) = .fastBlack := by
      exact (congrArg (fun x => role (e x)) hj).trans
        (firstTreeBalancedRoleEnum_black role d.balanced _)
    change (if (W j).2 ∈ (d.selection (W j).1).val then FirstTreeFieldRole.external
      else if (jetKernelOneStepColorRepresentative (d.color (W j).1 (W j).2)).1.val % 2 = 0
        then .fastBlack else .fastWhite) = .fastBlack at H
    exact unaryRole_black _ _ H
  have hwhite (k : Fin m) :
      d.color (W (Fin.castAdd n (Fin.natAdd m k))).1
        (W (Fin.castAdd n (Fin.natAdd m k))).2 = false := by
    let j := Fin.castAdd n (Fin.natAdd m k)
    have hj : Fin.cast hc.symm j =
        Fin.castAdd d.external (Fin.natAdd d.pairs (Fin.cast hm.symm k)) := by
      apply Fin.ext
      simp [j, hm]
    have H : role (e (Fin.cast hc.symm j)) = .fastWhite := by
      exact (congrArg (fun x => role (e x)) hj).trans
        (firstTreeBalancedRoleEnum_white role d.balanced _)
    change (if (W j).2 ∈ (d.selection (W j).1).val then FirstTreeFieldRole.external
      else if (jetKernelOneStepColorRepresentative (d.color (W j).1 (W j).2)).1.val % 2 = 0
        then .fastBlack else .fastWhite) = .fastWhite at H
    exact unaryRole_white _ _ H
  have hret (k : Fin n) : W (Fin.natAdd (m + m) k) = R k := by
    have hk : Fin.cast hc.symm (Fin.natAdd (m + m) k) =
        Fin.natAdd (d.pairs + d.pairs) (Fin.cast hn.symm k) := by
      apply Fin.ext
      simp [hm]
    change E.symm (e (Fin.cast hc.symm (Fin.natAdd (m + m) k))) = R k
    refine (congrArg (fun x => E.symm (e x)) hk).trans ?_
    apply congrArg E.symm
    have hEnum {L N : ℕ} (a : Fin L → FirstTreeFieldRole)
        (ha : firstTreeRoleCount a .external = N) (i : Fin N) :
        (firstTreeRoleFibreEnum a .external rfl (Fin.cast ha.symm i)).val =
          (firstTreeRoleFibreEnum a .external ha i).val := by subst N; rfl
    change firstTreeBalancedRoleEnum role d.balanced
      (Fin.natAdd (firstTreeRoleCount role .fastBlack + firstTreeRoleCount role .fastBlack)
        (Fin.cast hn.symm k)) = _
    calc
      _ = (firstTreeRoleFibreEnum role .external rfl (Fin.cast hn.symm k)).val := by
        simp only [firstTreeBalancedRoleEnum, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
        rfl
      _ = _ := hEnum role hn k
  constructor
  · intro h
    exact ⟨fun k => (h _).mpr (hblack k), fun k hk => by
      have h' := (h _).mp hk
      rw [hwhite k] at h'
      exact Bool.noConfusion h', fun k =>
        (h (Fin.natAdd (m + m) k)).trans
          (Iff.of_eq (congrArg (fun x => d.color x.1 x.2 = true) (hret k)))⟩
  · rintro ⟨hb, hw, hr⟩ k
    induction k using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left k => simpa only [hblack, iff_true] using hb k
      | right k => simpa only [hwhite, Bool.false_eq_true, iff_false] using hw k
    | right k =>
      exact (hr k).trans
        (Iff.of_eq (congrArg (fun x => d.color x.1 x.2 = true) (hret k).symm))

private theorem unaryRetainedSlot {f n : ℕ}
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => n))
    (a : Fin 1 → Fin (f + 2) → Bool) :
    let role := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (a i j))
    let hn : firstTreeRoleCount role .external = n := by
      rw [jetKernelOneStepInputRole_external_count, Fin.sum_univ_one]
    let E := jetKernelOneStepInputEnum (fun _ : Fin 1 => f + 2)
    let R (k : Fin n) := (E.symm (firstTreeRoleFibreEnum role .external hn k).val).2
    Function.Injective R ∧ (∀ k, R k ∈ (S 0).val) ∧ ∀ j ∈ (S 0).val, ∃ k, R k = j := by
  intro role hn E R
  have hslot (j : JetKernelOneStepInputSlots (fun _ : Fin 1 => f + 2)) :
      (⟨0, j.2⟩ : JetKernelOneStepInputSlots (fun _ : Fin 1 => f + 2)) = j := by
    obtain ⟨i, j⟩ := j
    have h : i = 0 := Fin.eq_zero i
    subst i
    rfl
  have hrole (j : Fin (f + 2)) : role (E ⟨0, j⟩) = .external ↔ j ∈ (S 0).val := by
    unfold role jetKernelOneStepInputRole
    rw [E.symm_apply_apply]
    dsimp only
    split_ifs <;> simp_all
  have hR (k : Fin n) : E ⟨0, R k⟩ = (firstTreeRoleFibreEnum role .external hn k).val := by
    rw [show (⟨0, R k⟩ : JetKernelOneStepInputSlots (fun _ : Fin 1 => f + 2)) =
      E.symm (firstTreeRoleFibreEnum role .external hn k).val from hslot _]
    exact E.apply_symm_apply _
  refine ⟨?_, ?_, ?_⟩
  · intro k l hkl
    apply (firstTreeRoleFibreEnum role .external hn).injective
    apply Subtype.ext
    rw [← hR, ← hR, hkl]
  · intro k
    exact (hrole _).mp ((hR k).symm ▸ (firstTreeRoleFibreEnum role .external hn k).property)
  · intro j hj
    obtain ⟨k, hk⟩ := (firstTreeRoleFibreEnum role .external hn).surjective ⟨E ⟨0, j⟩, (hrole j).mpr hj⟩
    have h := congrArg Subtype.val hk
    rw [← hR] at h
    exact ⟨k, eq_of_heq (Sigma.mk.inj_iff.mp (E.injective h)).2⟩

/-- The actual masks on the ordered row sum to the number of choices of
black fast occurrences. The retained packet colours are imposed once,
on the original retained selection at every valence. -/
theorem printedPreparedBare_sum_orderedMasks {f m n : ℕ}
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => n))
    (hf : f + 2 = m + m + n) (hn : 2 ≤ n) (he : Even (f + 2))
    (v : Fin (m + m + n) → JetLeg) (A : ℂ) :
    let I := JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => n) S
    let d (b : I) := jetKernelOneStepDatumOfFiber (by decide : 0 < 1) (fun _ => f) (fun _ => n) S b
    let hc (b : I) : (d b).pairs + (d b).pairs + (d b).external = m + m + n := by
      calc
        _ = ∑ i : Fin 1, ((d b).degree i + 2) := (d b).total_degree.symm
        _ = m + m + n := by rw [Fin.sum_univ_one]; exact hf
    (∑ b : I, if (d b).mask 0 (fun j => v (Fin.cast (hc b) (((d b).family.words 0).get j)))
      then A else 0) =
      if (∀ k : Fin m, (v (Fin.castAdd n (Fin.castAdd m k))).1.val % 2 = 0) ∧
        (∀ k : Fin m, (v (Fin.castAdd n (Fin.natAdd m k))).1.val % 2 ≠ 0)
      then ((m + m).choose m : ℂ) * A else 0 := by
  intro I d hc
  let role (a : Fin 1 → Fin (f + 2) → Bool) := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (a i j))
  have hN (a) : firstTreeRoleCount (role a) .external = n := by
    unfold role
    rw [jetKernelOneStepInputRole_external_count, Fin.sum_univ_one]
  have hM (b : I) : (d b).pairs = m := by
    have h := hc b
    change (d b).pairs + (d b).pairs + firstTreeRoleCount (role b.val) .external = _ at h
    rw [hN] at h
    omega
  let E := jetKernelOneStepInputEnum (fun _ : Fin 1 => f + 2)
  let K (a) (k : Fin n) := (E.symm (firstTreeRoleFibreEnum (role a) .external (hN a) k).val).2
  let a₀ : Fin 1 → Fin (f + 2) → Bool := fun _ _ => false
  obtain ⟨hInj, hSel, hOn⟩ := unaryRetainedSlot S a₀
  change Function.Injective (K a₀) at hInj
  change (∀ k, K a₀ k ∈ (S 0).val) at hSel
  change (∀ k ∈ (S 0).val, ∃ i, K a₀ i = k) at hOn
  have hK (a) (k : Fin n) : K a k = K a₀ k := by
    have h := externalFibre_order_congr (role a) (role a₀) (hN a) (hN a₀) ?_ k
    · exact congrArg (fun x => (E.symm x).2) h
    · intro j
      simp only [role, jetKernelOneStepInputRole]
      split_ifs <;> simp
  let P (k : Fin n) := (v (Fin.natAdd (m + m) k)).1.val % 2 = 0
  let c := Function.extend (K a₀) (fun k => decide (P k)) (fun _ => false)
  have hcK (k : Fin n) : c (K a₀ k) = decide (P k) := hInj.extend_apply _ _ _
  let fast := (∀ k : Fin m, (v (Fin.castAdd n (Fin.castAdd m k))).1.val % 2 = 0) ∧
    (∀ k : Fin m, (v (Fin.castAdd n (Fin.natAdd m k))).1.val % 2 ≠ 0)
  have hMask (b : I) :
      (d b).mask 0 (fun j => v (Fin.cast (hc b) (((d b).family.words 0).get j))) ↔
        fast ∧ ∀ k ∈ (S 0).val, b.val 0 k = c k := by
    have h := unaryOrderedMask_iff (d b) (hM b) (hN b.val) _ v (fun _ => Iff.rfl)
    let R (k : Fin n) := E.symm (firstTreeRoleFibreEnum (role b.val) .external (hN b.val) k).val
    change _ ↔ (∀ k : Fin m, (v (Fin.castAdd n (Fin.castAdd m k))).1.val % 2 = 0) ∧
      (∀ k : Fin m, (v (Fin.castAdd n (Fin.natAdd m k))).1.val % 2 ≠ 0) ∧
      (∀ k : Fin n, P k ↔ (d b).color (R k).1 (R k).2 = true) at h
    have hColour (k : Fin n) : (d b).color (R k).1 (R k).2 = b.val 0 (K b.val k) := by
      change b.val (R k).1 (R k).2 = b.val 0 (R k).2
      rw [Fin.eq_zero (R k).1]
    simp_rw [hColour] at h
    rw [h, ← and_assoc]
    change (fast ∧ ∀ k : Fin n, P k ↔ b.val 0 (K b.val k) = true) ↔ _
    simp_rw [hK]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hh j hj
      obtain ⟨k, rfl⟩ := hOn j hj
      specialize hh k
      rw [hcK]
      cases h' : b.val 0 (K a₀ k) <;> simp_all
    · intro hh k
      rw [hh _ (hSel k), hcK, decide_eq_true_eq]
  simp_rw [hMask]
  change (∑ b : I, if fast ∧ (∀ k ∈ (S 0).val, b.val 0 k = c k) then A else 0) =
    if fast then ((m + m).choose m : ℂ) * A else 0
  by_cases h : fast
  · simp only [h, true_and, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype,
      printedPreparedBare_fixedRetainedMask_card S hf hn he]
    simp [nsmul_eq_mul]
  · simp [h]

end TiltedIsing.Impl.Reference.GMT17Printed
