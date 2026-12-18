-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedMatchingSign
public import TiltedIsing.Impl.Reference.PlaneDatumTransfer
import Mathlib.Tactic

/-! # The ordered child words at an actual retained lattice datum -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem words_map_of_heq {r n n' : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) n)
    (B : GaussianOccurrenceFamily (Fin (r+1)) n') (h : n = n') (hAB : HEq A B) (v : Fin (r+1)) :
    (A.words v).map (Fin.cast h) = B.words v := by
  subst n'
  obtain rfl := eq_of_heq hAB
  exact List.map_id _

private theorem inverseRelabel_same_sign {q : ℕ} (b w σ : Equiv.Perm (Fin q)) :
    (((wickRelabel b w).symm σ)⁻¹).sign = ((wickRelabel b w σ)⁻¹).sign := by
  have h : (wickRelabel b w).symm σ = b⁻¹ * σ * w := by
    apply (wickRelabel b w).injective
    rw [Equiv.apply_symm_apply]
    simp [wickRelabel, mul_assoc]
  rw [h]
  simp [wickRelabel, Equiv.Perm.sign_mul]

/-- For one retained datum, undoing the local input permutations identifies each original ordered
vertex word with the exchanged plane pick. The sign uses the same inverse relabelling that sends
the plane matching to the lattice contraction. -/
theorem routeB_retainedMatching_orderedWords
    {r : ℕ} {d : Fin (r+1) → ℕ} {β : ∀ i, Fin (d i+2) → Bool × Bool}
    (K : NativePositionRetainedSubset (fun i => d i+2) β)
    (π : ∀ i, Equiv.Perm (Fin (d i+2))) (he : ∀ i, Even (d i+2)) :
    let L := planeLatticeDatum K π he
    let castSlot : Fin (L.pairs+L.pairs+L.external) → Fin (K.pairs+K.pairs+K.degree) :=
      Fin.cast (by rw [planeLatticeDatum_pairs, planeLatticeDatum_external])
    ∃ b w : Equiv.Perm (Fin K.pairs), ∃ t : Equiv.Perm (Fin K.degree),
      let pick := exchangedPick (relabelPick K.pick b w t)
      HEq (permuteWords L.family (planeWordPerm K π he))
        (exchangedFamily (relabelledFamily K.occurrences b w t)) ∧
      (∀ v (k : Fin (d v+2)),
        castSlot ((L.family.words v).get (Fin.cast (L.length v).symm k)) =
          slotEnum K.pairs K.degree (pick.symm ⟨v, π v k⟩)) ∧
      ∀ (σ : Equiv.Perm (Fin K.pairs)) (p : Equiv.Perm (Fin K.degree)),
        let ext := (finCongr (planeLatticeDatum_external K π he).symm).permCongr (p⁻¹ * t)
        (L.family.wickSign * (((∏ i, Equiv.Perm.sign (π i) : ℤˣ) : ℤ) : ℂ)) *
          ((((wickRelabel b w).symm σ)⁻¹).sign : ℂ) * (ext.sign : ℂ) * (-1) ^ K.pairs =
          K.occurrences.wickSign * (σ.sign : ℂ) * (p.sign : ℂ) := by
  intro L castSlot
  obtain ⟨b,w,t,hFamily,hSign⟩ := routeB_retainedMatching_sign K π he
  refine ⟨b,w,t,?_⟩
  intro pick
  refine ⟨hFamily, ?_, ?_⟩
  · intro v k
    let P : GaussianOccurrenceFamily (Fin (r+1)) (L.pairs+L.pairs+L.external) :=
      permuteWords L.family (planeWordPerm K π he)
    let j := π v k
    have hWords : (P.words v).map castSlot = List.ofFn (fun u : Fin (d v+2) =>
        slotEnum K.pairs K.degree (pick.symm ⟨v, u⟩)) := by
      refine (words_map_of_heq _ _ _ hFamily v).trans ?_
      exact exchanged_words _ _ (relabelledFamily_words _ _ K.occurrences_words b w t) v
    have hLength : (P.words v).length = d v+2 :=
      (permuteWords_length _ _ v).trans (L.length v)
    have hRead := congrArg (fun l : List (Fin (K.pairs+K.pairs+K.degree)) => l[j.val]?) hWords
    change ((P.words v).map castSlot)[j.val]? =
      (List.ofFn (fun u : Fin (d v+2) => slotEnum K.pairs K.degree (pick.symm ⟨v,u⟩)))[j.val]? at hRead
    rw [List.getElem?_map] at hRead
    have hj : j.val < (P.words v).length := (Fin.cast hLength.symm j).isLt
    have hRead' : castSlot ((P.words v).get (Fin.cast hLength.symm j)) =
        slotEnum K.pairs K.degree (pick.symm ⟨v,j⟩) := by
      simpa only [List.getElem?_eq_getElem hj, Option.map_some,
        List.getElem?_ofFn, j.isLt, dite_true, Option.some.injEq, List.get_eq_getElem,
        Fin.val_cast] using hRead
    have hPos : planeWordPerm K π he v
        (Fin.cast (permuteWords_length L.family (planeWordPerm K π he) v)
          (Fin.cast hLength.symm j)) = Fin.cast (L.length v).symm k := by
      let e := finCongr (planeLatticeDatum_length K π he v).symm
      let l := Fin.cast (permuteWords_length L.family (planeWordPerm K π he) v)
        (Fin.cast hLength.symm j)
      have hl : e.symm l = j := Fin.ext rfl
      change e ((π v).symm (e.symm l)) = _
      rw [hl, show j = π v k from rfl, Equiv.symm_apply_apply]
      rfl
    have hGet := permuteWords_get L.family (planeWordPerm K π he) v (Fin.cast hLength.symm j)
    rw [hPos] at hGet
    exact (congrArg castSlot hGet).symm.trans hRead'
  · intro σ p ext
    rw [inverseRelabel_same_sign]
    exact hSign σ p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
