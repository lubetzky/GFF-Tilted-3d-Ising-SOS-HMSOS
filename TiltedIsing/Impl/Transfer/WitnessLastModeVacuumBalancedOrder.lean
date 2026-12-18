-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumOccurrenceWords
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumFixedColours
import Mathlib.Tactic

/-! # Balanced flat order of a pinned finite-volume vacuum coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The pinned word equivalence for a relabelling of the complete input
family reads the same word as the original enumeration followed by the
relabelled slot map. -/
private theorem vacuumWordEquiv_relabel
    {L : Type*} {r N : ℕ} (f : Fin (r + 1) → ℕ)
    (σ : Fin N ≃ Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => f i + 2))))
    (y : (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × L) :
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => f i + 2)) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = f i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    witnessLastModeVacuumWordEquiv a f hlen y =
      fun j => let slot := (jetKernelOneStepInputEnum (fun i => f i + 2)).symm (σ j)
        y slot.1 slot.2 := by
  intro a hlen
  funext j
  obtain ⟨⟨i,k⟩, rfl⟩ := a.wordSlotsEquiv.surjective j
  let l := finCongr (hlen i) k
  have hk : (finCongr (hlen i).symm) l = k := by apply Fin.ext; rfl
  have h := witnessLastMode_vacuumOccurrenceWords_get a f hlen i l (y i l).2 ⟨y, rfl⟩ i l
  change witnessLastModeVacuumWordEquiv a f hlen y ((a.words i).get ((finCongr (hlen i).symm) l)) =
    y i l at h
  rw [hk] at h
  change witnessLastModeVacuumWordEquiv a f hlen y ((a.words i).get k) =
    (let slot := (jetKernelOneStepInputEnum (fun i => f i + 2)).symm
      (σ ((a.words i).get k))
     y slot.1 slot.2)
  rw [h]
  have hget : (a.words i).get k =
      σ.symm (jetKernelOneStepInputEnum (fun i => f i + 2) ⟨i, Fin.cast (hlen i) k⟩) := by
    change (List.map σ.symm (List.ofFn (fun j : Fin (f i + 2) =>
      jetKernelOneStepInputEnum (fun i => f i + 2) ⟨i,j⟩))).get k = _
    rw [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    rfl
  have hslot : σ ((a.words i).get k) = jetKernelOneStepInputEnum (fun i => f i + 2) ⟨i,l⟩ := by
    rw [hget, σ.apply_symm_apply]
    rfl
  rw [hslot, Equiv.symm_apply_apply]

/-- At fixed complete degrees and a balanced colour choice, the actual
pinned grid coefficient can be summed in balanced flat occurrence order.
The chosen integrated pivot and the ordered input factorials are kept
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_colourHistories_eq_balancedPinnedSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) {d r : ℕ} (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d)) (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :
    let degree := fun i => (f i).val + 2
    let slot := (jetKernelOneStepInputEnum degree).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = degree i := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pin (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
    let U (i : Fin (r + 1)) (y : Fin (degree i) → JetLeg × Q[Γ]) :=
      ((degree i).factorial : ℂ)⁻¹ *
        finiteVolumeBBFRescaledInput Γ τ κ s (u i) (f i).val (b i)
          (fun j => (y j).1) (fun j => (y j).2)
    let H (z : Fin (q + q + n) → JetLeg × Q[Γ]) :=
      let J := jetKernelOneStepCovariance
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
        (fun i => z (Fin.castAdd n i))
      ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
        ∑ h' ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a J S h'
    let Y := {y : (i : Fin (r + 1)) → Fin (degree i) → JetLeg × Q[Γ] // (y 0 0).2 = 0}
    let Z := {z : Fin (q + q + n) → JetLeg × Q[Γ] // (z ((a.words 0).get (pin 0))).2 = 0}
    (∑ y : Y, witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram u f y.val b) =
      (((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q) *
        ∑ z : Z, (∏ i, U i (fun j => z.val ((a.words i).get ((finCongr (hlen i).symm) j)))) *
          H z.val := by
  intro degree slot role n q hb σ a hlen pin U H Y Z
  let E : Y ≃ Z := witnessLastModeVacuumOccurrenceWords a (fun i => (f i).val) hlen 0 0 (0 : Q[Γ])
  let F (z : Z) := (∏ i, U i (fun j => z.val ((a.words i).get ((finCongr (hlen i).symm) j)))) * H z.val
  change _ = _ * ∑ z : Z, F z
  rw [← E.sum_comp F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hslot (i : Fin (r + 1)) (j : Fin (degree i)) :
      (E y).val ((a.words i).get ((finCongr (hlen i).symm) j)) = y.val i j :=
    witnessLastMode_vacuumOccurrenceWords_get a (fun i => (f i).val) hlen 0 0
      (0 : Q[Γ]) y i j
  have he : (E y).val = (fun j => y.val (slot (σ j)).1 (slot (σ j)).2) :=
    vacuumWordEquiv_relabel (fun i => (f i).val) σ y.val
  simp only [F, hslot, he]
  unfold witnessLastModeVacuumColourHistories
  dsimp only
  rw [dite_eq_left hb]
  change ((r + 1).factorial : ℂ)⁻¹ * (((cGram : ℂ) / (ρ : ℂ)^2)^q *
    ((∏ i, U i (y.val i)) * H (fun j => y.val (slot (σ j)).1 (slot (σ j)).2))) = _
  simp only [mul_assoc]
  rfl

/-- With full fast selection every occurrence is integrated. -/
theorem witnessLastMode_vacuumRole_external_eq_zero {N : ℕ} (black : Fin N → Bool) :
    firstTreeRoleCount (firstTreeChoiceRole black Finset.univ) .external = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro ⟨i, hi⟩
  by_cases hb : black i = true <;> simp [firstTreeChoiceRole, hb] at hi

/-- The finite sum of signed vacuum channels can use the same history
carrier as the weighted determinant estimate. -/
theorem witnessLastMode_vacuumChannel_sum_histories {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (J : Matrix (Fin q) (Fin q) ℂ) :
    (∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
      ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        renormalizedVertexBBFChannel a J S h) =
    ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      renormalizedVertexBBFChannel a J h.1.val h.2.val := by
  rw [Fintype.sum_sigma]
  apply (Finset.sum_coe_sort _ _).symm.trans
  apply Finset.sum_congr rfl
  intro S _
  exact (Finset.sum_coe_sort _ _).symm

end TiltedIsing.Impl.Transfer
