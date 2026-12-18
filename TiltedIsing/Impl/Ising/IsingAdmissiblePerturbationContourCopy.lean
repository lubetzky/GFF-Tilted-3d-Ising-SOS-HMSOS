-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

import Mathlib.Tactic

/-!
# Copied contours

Continuation of `IsingAdmissiblePerturbationContourTransfer`: the copied filling has zero ends,
so the copied support is again a zero-end contour (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]: "Its boundary is the copied contour, and along each diagonal line the relative heights and both end values are preserved. Uniqueness gives the transported zero-end filling").
Copying back returns the original support, and copying preserves sizes and incompatibility
("Copying back gives a bijection preserving the ordered list,
its incompatibility graph, `m_X` and `b_X`",
the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

noncomputable section

variable {L₁ L₂ : AddSubgroup Cube}

namespace ContourTransferRegion

variable (R : ContourTransferRegion L₁ L₂)

section ZeroEnds

variable {h₁ : CubeClass L₁ → ℝ} (ℓ₁ : Cube →+ ℝ)
  (hh₁ : ∀ x : Cube, h₁ (QuotientAddGroup.mk x) = ℓ₁ x)
  (hdiag₁ : ℓ₁ ((1, 1, 1) : Cube) = 1)
  {S : Finset (Plaquette L₁)} {τ : CubeClass L₁ → Bool}
  (hτ : IsZeroEndFilling h₁ S τ) (hW : ∀ q ∈ S, HasWLift R.W q)
  (ℓ₂ : Cube →+ ℝ) (hpos₂ : ∀ j, 0 ≤ ℓ₂ (TiltedIsing.unitVec j))
  (hdiag₂ : ℓ₂ ((1, 1, 1) : Cube) = 1) (hℓ₂ : ∀ x ∈ L₂, ℓ₂ x = 0)

include hh₁ hdiag₁ hτ hW hℓ₂ in
/-- A disagreement face through a triangle of a filled `W`-cube has the height of the chosen
`W`-face of its plaquette. -/
theorem disagreement_height {c : Cube} (hcW : IsWCube R.W c) {b : Bond}
    (hdis : τ (QuotientAddGroup.mk b.1) ≠ τ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2)))
    (hmem : hexTri c 0 ∈ projectedPlaquetteTriangles b) :
    ∃ q ∈ S, ℓ₂ b.1 = ℓ₂ (wLiftBond R.W q).1 := by
  have hS : project L₁ b ∈ S := (hτ.2 b).mp hdis
  refine ⟨project L₁ b, hS, ?_⟩
  obtain ⟨hw, hwW⟩ := wLiftBond_spec (hW _ hS)
  generalize wLiftBond R.W (project L₁ b) = w at hw hwW ⊢
  obtain ⟨x, hx, hbx⟩ := project_eq_iff_translate.mp hw.symm
  have hmeet : ∃ v ∈ projectedPlaquetteTriangles (interfaceTranslateBond x w), v ∈ R.W := by
    rw [← hbx]
    exact ⟨_, hmem, hcW 0⟩
  have hx₂ : x ∈ L₂ := (R.translate_wbond hwW (Or.inl hx) hmeet).2.mp hx
  have hb1 : b.1 = w.1 + x := by
    rw [hbx]
    rfl
  rw [hb1, map_add, hℓ₂ x hx₂, add_zero]

include hh₁ hdiag₁ hτ hW hpos₂ hdiag₂ hℓ₂ in
/-- **Zero ends of the copied filling.** Filled `W`-cubes lie between the lowest and highest
chosen `W`-faces of the contour along every diagonal line. -/
theorem transferFilling_zeroEnd (t : Cube) {h₂ : CubeClass L₂ → ℝ}
    (hh₂ : ∀ x : Cube, h₂ (QuotientAddGroup.mk x) = ℓ₂ x) (hS : S.Nonempty) :
    ∃ H : ℝ, ∀ v, H < |h₂ v| → transferFilling R.W L₁ L₂ t τ v = false := by
  classical
  let g : Plaquette L₁ → ℝ := fun q => ℓ₂ (wLiftBond R.W q).1
  let Bp := S.sup' hS g
  let Bm := S.inf' hS g
  refine ⟨max |Bp| |Bm| + |ℓ₂ t|, ?_⟩
  intro v hv
  by_contra hfill
  have hfill' : transferFilling R.W L₁ L₂ t τ v = true := by simpa using hfill
  unfold transferFilling at hfill'
  simp only [decide_eq_true_eq] at hfill'
  obtain ⟨c, hc, hcW, rfl⟩ := hfill'
  obtain ⟨K, hKup, hKdown⟩ := filled_exists_ends ℓ₁ hh₁ hdiag₁ hτ hc
  -- upper bound
  obtain ⟨m, j, hdis, hmem⟩ := hexLine_up_disagreement (fun x => τ (QuotientAddGroup.mk x))
    c 0 K hc hKup
  obtain ⟨q, hq, hqℓ⟩ := R.disagreement_height ℓ₁ hh₁ hdiag₁ hτ hW ℓ₂ hℓ₂ hcW
    (b := (hexLinePath c 0 m, j)) hdis hmem
  have hup : ℓ₂ c ≤ Bp := by
    have h1 := hexLinePath_height_ge ℓ₂ hpos₂ hdiag₂ c 0 m
    have h2 : g q ≤ Bp := Finset.le_sup' g hq
    change ℓ₂ c ≤ S.sup' hS g
    have : ℓ₂ (hexLinePath c 0 m) = g q := hqℓ
    linarith
  -- lower bound
  obtain ⟨b, hdis', hmem', hbℓ⟩ := hexLine_down_disagreement
    (fun x => τ (QuotientAddGroup.mk x)) ℓ₂ hpos₂ hdiag₂ c 0 K hc hKdown
  obtain ⟨q', hq', hq'ℓ⟩ := R.disagreement_height ℓ₁ hh₁ hdiag₁ hτ hW ℓ₂ hℓ₂ hcW hdis' hmem'
  have hdown : Bm ≤ ℓ₂ c := by
    have h2 : Bm ≤ g q' := Finset.inf'_le g hq'
    have : ℓ₂ b.1 = g q' := hq'ℓ
    linarith
  rw [hh₂, map_add] at hv
  have habs : |ℓ₂ c| ≤ max |Bp| |Bm| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le Bm
      have := le_max_right |Bp| |Bm|
      linarith
    · have := le_abs_self Bp
      have := le_max_left |Bp| |Bm|
      linarith
  have := abs_add_le (ℓ₂ c) (ℓ₂ t)
  linarith

end ZeroEnds

/-- Copying a zero-end contour whose plaquettes all have `W`-faces gives a zero-end contour on
the other cylinder (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
theorem transfer_isContour {h₁ : CubeClass L₁ → ℝ} (ℓ₁ : Cube →+ ℝ)
    (hh₁ : ∀ x : Cube, h₁ (QuotientAddGroup.mk x) = ℓ₁ x)
    (hdiag₁ : ℓ₁ ((1, 1, 1) : Cube) = 1)
    {h₂ : CubeClass L₂ → ℝ} (ℓ₂ : Cube →+ ℝ)
    (hh₂ : ∀ x : Cube, h₂ (QuotientAddGroup.mk x) = ℓ₂ x)
    (hpos₂ : ∀ j, 0 ≤ ℓ₂ (TiltedIsing.unitVec j))
    (hdiag₂ : ℓ₂ ((1, 1, 1) : Cube) = 1) (hℓ₂ : ∀ x ∈ L₂, ℓ₂ x = 0)
    (t : Cube) (ht : diagProj t = 0)
    {S : Finset (Plaquette L₁)} (hS : IsContour h₁ S) (hW : ∀ q ∈ S, HasWLift R.W q) :
    IsContour h₂ (transferSupport R.W L₁ L₂ t S) := by
  obtain ⟨hne, hconn, τ, hτ⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hne
    exact ⟨_, mem_transferSupport.mpr ⟨q, hq, rfl⟩⟩
  · let S' := transferSupport R.W L₁ L₂ t S
    let f : {q // q ∈ (S : Set (Plaquette L₁))} → {q // q ∈ (S' : Set (Plaquette L₂))} :=
      fun q => ⟨transferPlaquette R.W L₁ L₂ t q.1, mem_transferSupport.mpr ⟨q.1, q.2, rfl⟩⟩
    let hom : (graph L₁).induce (S : Set (Plaquette L₁)) →g
        (graph L₂).induce (S' : Set (Plaquette L₂)) :=
      { toFun := f
        map_rel' := by
          intro p q hpq
          exact R.transferPlaquette_adj (hW _ p.2) (hW _ q.2) hpq t }
    have hsurj : Function.Surjective hom := by
      intro q'
      obtain ⟨q, hq, hqq'⟩ := mem_transferSupport.mp q'.2
      exact ⟨⟨q, hq⟩, Subtype.ext hqq'⟩
    exact hconn.map hom hsurj
  · refine ⟨transferFilling R.W L₁ L₂ t τ, ?_, ?_⟩
    · exact R.transferFilling_zeroEnd ℓ₁ hh₁ hdiag₁ hτ hW ℓ₂ hpos₂ hdiag₂ hℓ₂ t hh₂ hne
    · intro b
      exact R.transferFilling_disagreement ℓ₁ hh₁ hdiag₁ hτ hW t ht b

theorem transferSupport_hasWLift {S : Finset (Plaquette L₁)} (hW : ∀ q ∈ S, HasWLift R.W q)
    (t : Cube) (ht : diagProj t = 0) :
    ∀ q' ∈ transferSupport R.W L₁ L₂ t S, HasWLift R.W q' := by
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_transferSupport.mp hq'
  exact R.transferPlaquette_hasWLift (hW q hq) t ht

/-- Copying back with the opposite shift returns the original support. -/
theorem transferSupport_symm {S : Finset (Plaquette L₁)} (hW : ∀ q ∈ S, HasWLift R.W q)
    (t : Cube) (ht : diagProj t = 0) :
    transferSupport R.W L₂ L₁ (-t) (transferSupport R.W L₁ L₂ t S) = S := by
  ext q
  constructor
  · intro hq
    obtain ⟨q', hq', rfl⟩ := mem_transferSupport.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_transferSupport.mp hq'
    rw [R.transferPlaquette_symm (hW p hp) t ht]
    exact hp
  · intro hq
    refine mem_transferSupport.mpr ⟨transferPlaquette R.W L₁ L₂ t q,
      mem_transferSupport.mpr ⟨q, hq, rfl⟩, ?_⟩
    exact R.transferPlaquette_symm (hW q hq) t ht

/-- The copy is injective on plaquettes with `W`-faces. -/
theorem transferPlaquette_injOn {p q : Plaquette L₁} (hp : HasWLift R.W p) (hq : HasWLift R.W q)
    (t : Cube) (h : transferPlaquette R.W L₁ L₂ t p = transferPlaquette R.W L₁ L₂ t q) :
    p = q := by
  obtain ⟨hwp, hwpW⟩ := wLiftBond_spec hp
  obtain ⟨hwq, hwqW⟩ := wLiftBond_spec hq
  rw [← hwp, ← hwq] at h ⊢
  exact R.transferPlaquette_injective hwpW hwqW t h

/-- Copying preserves the number of plaquettes. -/
theorem transferSupport_card {S : Finset (Plaquette L₁)} (hW : ∀ q ∈ S, HasWLift R.W q)
    (t : Cube) : (transferSupport R.W L₁ L₂ t S).card = S.card := by
  classical
  unfold transferSupport
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  exact R.transferPlaquette_injOn (hW p hp) (hW q hq) t h

/-- One direction of the preservation of incompatibility. -/
theorem transfer_touch_of_touch {S T : Finset (Plaquette L₁)} (hS : ∀ q ∈ S, HasWLift R.W q)
    (hT : ∀ q ∈ T, HasWLift R.W q) (t : Cube)
    (h : ∃ p ∈ S, ∃ q ∈ T, p = q ∨ (graph L₁).Adj p q) :
    ∃ p ∈ transferSupport R.W L₁ L₂ t S, ∃ q ∈ transferSupport R.W L₁ L₂ t T,
      p = q ∨ (graph L₂).Adj p q := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  refine ⟨_, mem_transferSupport.mpr ⟨p, hp, rfl⟩, _, mem_transferSupport.mpr ⟨q, hq, rfl⟩, ?_⟩
  rcases hpq with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (R.transferPlaquette_adj (hS p hp) (hT q hq) hadj t)

/-- Copying preserves incompatibility of contours (touching or overlapping supports). -/
theorem transfer_touch_iff {S T : Finset (Plaquette L₁)} (hS : ∀ q ∈ S, HasWLift R.W q)
    (hT : ∀ q ∈ T, HasWLift R.W q) (t : Cube) (ht : diagProj t = 0) :
    (∃ p ∈ transferSupport R.W L₁ L₂ t S, ∃ q ∈ transferSupport R.W L₁ L₂ t T,
      p = q ∨ (graph L₂).Adj p q) ↔ (∃ p ∈ S, ∃ q ∈ T, p = q ∨ (graph L₁).Adj p q) := by
  constructor
  · intro h
    have h' : ∃ p ∈ transferSupport R.W L₂ L₁ (-t) (transferSupport R.W L₁ L₂ t S),
        ∃ q ∈ transferSupport R.W L₂ L₁ (-t) (transferSupport R.W L₁ L₂ t T),
          p = q ∨ (graph L₁).Adj p q :=
      R.symm.transfer_touch_of_touch (R.transferSupport_hasWLift hS t ht)
        (R.transferSupport_hasWLift hT t ht) (-t) h
    rwa [R.transferSupport_symm hS t ht, R.transferSupport_symm hT t ht] at h'
  · exact R.transfer_touch_of_touch hS hT t

end ContourTransferRegion

end
end TiltedIsing.Impl.Ising

end
