-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedWordTransport
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape
import Mathlib.Tactic

/-! # Transport of lattice matching words to sorted retained plane cuts -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem relabelledFamily_mul {s q t : ℕ}
    (A : GaussianOccurrenceFamily (Fin s) (q+q+t))
    (a b c d : Equiv.Perm (Fin q)) (p e : Equiv.Perm (Fin t)) :
    relabelledFamily (relabelledFamily A a b p) c d e =
      relabelledFamily A (a*c) (b*d) (p*e) := by
  have h : slotPerm (a*c) (b*d) (p*e) = (slotPerm c d e).trans (slotPerm a b p) := by
    apply Equiv.ext
    intro i
    obtain ⟨k,rfl⟩ := (slotEnum q t).surjective i
    simp only [Equiv.trans_apply, slotPerm_slotEnum]
    rcases k with k | k | k <;> rfl
  unfold relabelledFamily
  rw [h]
  cases A
  simp only [firstTreeOccurrenceRelabel, List.map_map, Equiv.trans_apply, Function.comp_def]
  rfl

private theorem relabelPick_mul {r q t : ℕ} {f : Fin (r+1) → ℕ}
    (P : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ v, Fin (f v))
    (a b c d : Equiv.Perm (Fin q)) (p e : Equiv.Perm (Fin t)) :
    relabelPick (relabelPick P a b p) c d e = relabelPick P (a*c) (b*d) (p*e) := by
  apply Equiv.ext
  intro k
  rcases k with k | k | k <;> rfl

private theorem wickRelabel_mul {q : ℕ} (a b c d σ : Equiv.Perm (Fin q)) :
    wickRelabel (a*c) (b*d) σ = wickRelabel a b (wickRelabel c d σ) := by
  simp [wickRelabel, mul_assoc]

/-- For the actual sorted plane shape, transport the ordered child words and the Wick sign
to the matching of the locally permuted lattice datum. Sorting either fast list contributes
its sign to the Wick word and its inverse sign to the reindexed matching. -/
theorem routeB_retainedMatching_sortedWords
    {r m : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1))
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩)) :
    let L := planeLatticeDatum K π he
    let castSlot : Fin (L.pairs+L.pairs+L.external) → Fin (K.pairs+K.pairs+K.degree) :=
      Fin.cast (by rw [planeLatticeDatum_pairs, planeLatticeDatum_external])
    ∃ b₀ w₀ : Equiv.Perm (Fin K.pairs), ∃ t₀ : Equiv.Perm (Fin K.degree),
      ∀ p : Equiv.Perm (Fin K.degree),
      let s := finiteWindowRetainedShape he (fun v => by omega) legs K keep hkeep p
      let A := selectedPlaneOccurrenceFamily s
      let b := (finiteWindowRetainedCutPerms K).1⁻¹ * b₀
      let w := (finiteWindowRetainedCutPerms K).2⁻¹ * w₀
      let t := p⁻¹ * t₀
      let pick := exchangedPick (relabelPick s.pick b w t)
      HEq (permuteWords L.family (planeWordPerm K π he))
        (exchangedFamily (relabelledFamily A b w t)) ∧
      (∀ v (k : Fin (d v+2)),
        castSlot ((L.family.words v).get (Fin.cast (L.length v).symm k)) =
          slotEnum K.pairs K.degree (pick.symm ⟨v,π v k⟩)) ∧
      ∀ (σ : Equiv.Perm (Fin K.pairs)),
        let ext := (finCongr (planeLatticeDatum_external K π he).symm).permCongr t
        (L.family.wickSign * (((∏ i, Equiv.Perm.sign (π i) : ℤˣ) : ℤ) : ℂ)) *
          ((((wickRelabel b w).symm σ)⁻¹).sign : ℂ) * (ext.sign : ℂ) * (-1) ^ K.pairs =
          A.wickSign * (σ.sign : ℂ) := by
  intro L castSlot
  obtain ⟨b₀,w₀,t₀,hFamily,hWords,hSign⟩ := routeB_retainedMatching_orderedWords K π he
  refine ⟨b₀,w₀,t₀,?_⟩
  intro p s A b w t pick
  let bs := (finiteWindowRetainedCutPerms K).1
  let ws := (finiteWindowRetainedCutPerms K).2
  have hb : bs*b = b₀ := by
    change bs * (bs⁻¹ * b₀) = b₀
    simp
  have hw : ws*w = w₀ := by
    change ws * (ws⁻¹ * w₀) = w₀
    simp
  have ht : p*t = t₀ := by simp [t]
  let Aₛ : GaussianOccurrenceFamily (Fin (r+1)) (K.pairs+K.pairs+K.degree) := A
  let Pₛ : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ v, Fin (d v+2) := s.pick
  have hA : Aₛ = relabelledFamily K.occurrences bs ws p :=
    finiteWindowRetainedShape_family_eq he (fun v => by omega) legs K keep hkeep p
  have hP : Pₛ = relabelPick K.pick bs ws p := rfl
  have hRelabel : relabelledFamily Aₛ b w t = relabelledFamily K.occurrences b₀ w₀ t₀ := by
    rw [hA, relabelledFamily_mul, hb, hw, ht]
  have hPick : relabelPick Pₛ b w t = relabelPick K.pick b₀ w₀ t₀ := by
    rw [hP, relabelPick_mul, hb, hw, ht]
  refine ⟨?_,?_,?_⟩
  · exact hFamily.trans (heq_of_eq (congrArg exchangedFamily hRelabel.symm))
  · rw [← hPick] at hWords
    exact hWords
  · intro σ ext
    have hMatch : (wickRelabel b₀ w₀).symm (wickRelabel bs ws σ) =
        (wickRelabel b w).symm σ := by
      apply (wickRelabel b₀ w₀).injective
      rw [Equiv.apply_symm_apply, ← hb, ← hw, wickRelabel_mul, Equiv.apply_symm_apply]
    have h := hSign (wickRelabel bs ws σ) p
    dsimp only at h
    rw [hMatch] at h
    refine h.trans ?_
    change _ = Aₛ.wickSign * (σ.sign : ℂ)
    rw [hA, relabelledFamily_wickSign]
    change K.occurrences.wickSign * (((bs * σ) * ws⁻¹).sign : ℂ) * (p.sign : ℂ) = _
    simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
