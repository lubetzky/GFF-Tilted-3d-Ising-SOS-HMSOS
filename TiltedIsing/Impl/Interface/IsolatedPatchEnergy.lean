-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedPatchPeriodic
public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier

/-! # Actual Ising excess under separated repatching

The proof of Lemma 3.24 [`lem:interface-components`] and the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`] use additivity of the retained
local energy terms. Here the energy is the frozen physical bond count,
not a substitute dot-count energy. The reference-transport condition is
explicit in the conditional rebasing helper.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set Function TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- The actual disagreement indicator of one physical bond. -/
def interfaceBondEnergy (σ : Cube → Bool) (b : Bond) : ℤ :=
  if σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) then 1 else 0

/-- The actual energy indicator restricted to its physical period cell. -/
def interfaceCellBondEnergy (n : ℕ+) (σ : Cube → Bool) (b : Bond) : ℤ :=
  if b ∈ interfaceCellBonds n σ then 1 else 0

/-- A fixed-end periodic surface has a finitely supported physical-cell
bond indicator. -/
theorem interfaceCellBondEnergy_finite (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    HasFiniteSupport (interfaceCellBondEnergy n σ.1) := by
  apply (interfaceCellBonds_finite n Θ₁ Θ₂ σ.property.choose σ.1
    σ.property.choose_spec).subset
  intro b hb
  by_contra h
  exact hb (by simp [interfaceCellBondEnergy, h])

/-- Summing the cell indicator gives exactly the frozen Ising energy. -/
theorem interfaceCellBondEnergy_finsum (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (∑ᶠ b, interfaceCellBondEnergy n σ.1 b) = TiltedIsing.isingEnergy n σ.1 := by
  let hf := interfaceCellBonds_finite n Θ₁ Θ₂ σ.property.choose σ.1
    σ.property.choose_spec
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  · calc
      _ = ∑ _b ∈ hf.toFinset, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact if_pos (hf.mem_toFinset.mp hb)
      _ = TiltedIsing.isingEnergy n σ.1 := by
        simp [← interfaceCellBonds_ncard n σ.1, Set.ncard_eq_toFinset_card _ hf]
  · intro b hb
    apply hf.mem_toFinset.mpr
    by_contra h
    exact hb (by simp [interfaceCellBondEnergy, h])

/-- If no other retained member touches a cube, the rebased patch
agrees there with this member whenever the references agree there. -/
theorem rebaseAxisDefectPatch_eq_of_others_absent {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F)
    (c : Cube) (hc : ∀ e ∈ F, e ≠ d →
      axisPlanePoint i c ∉ axisSupportLift i e.support) (href : τ' c = τ c) :
    rebaseAxisDefectPatch F hF τ' c = d.configuration c := by
  rw [rebaseAxisDefectPatch_eq_of_reference_eq F hF τ' c href]
  exact combineAxisDefectFamily_eq_of_others_absent F hF d hd c hc

/-- Separated repatching adds the literal bond-energy differences.
Transporting the reference on the two endpoints of every incident bond
is the sole local condition in this helper. -/
theorem rebaseAxisDefectPatch_bondEnergy_of_reference_eq {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (τ' : Cube → Bool) (b : Bond)
    (href : ∀ d ∈ F,
      (axisPlanePoint i b.1 ∈ axisSupportLift i d.support ∨
        axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift i d.support) →
      τ' b.1 = τ b.1 ∧ τ' (b.1 + TiltedIsing.unitVec b.2) =
        τ (b.1 + TiltedIsing.unitVec b.2)) :
    interfaceBondEnergy (rebaseAxisDefectPatch F hF τ') b - interfaceBondEnergy τ' b =
      ∑ d ∈ F, (interfaceBondEnergy d.configuration b - interfaceBondEnergy τ b) := by
  by_cases hs : ∃ d ∈ F,
      axisPlanePoint i b.1 ∈ axisSupportLift i d.support ∨
        axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift i d.support
  · obtain ⟨d, hd, hs⟩ := hs
    have hr := href d hd hs
    have hp : interfaceBondEnergy (rebaseAxisDefectPatch F hF τ') b =
        interfaceBondEnergy d.configuration b := by
      unfold interfaceBondEnergy
      rw [rebaseAxisDefectPatch_eq_of_others_absent F hF τ' d hd b.1
        (fun e he hne => (separated_defects_avoid_incident_face F hF d e hd he
          hne.symm b hs).1) hr.1,
        rebaseAxisDefectPatch_eq_of_others_absent F hF τ' d hd _
        (fun e he hne => (separated_defects_avoid_incident_face F hF d e hd he
          hne.symm b hs).2) hr.2]
    have hz (e : AxisTorusDefect n Θ₁ Θ₂ i τ) (he : e ∈ F) (hne : e ≠ d) :
        interfaceBondEnergy e.configuration b - interfaceBondEnergy τ b = 0 := by
      have ha := separated_defects_avoid_incident_face F hF d e hd he hne.symm b hs
      simp only [interfaceBondEnergy, axisTorusDefect_eq_off_support e b.1 ha.1,
        axisTorusDefect_eq_off_support e _ ha.2, sub_self]
    rw [Finset.sum_eq_single d (fun e he hne => hz e he hne)
      (fun h => (h hd).elim), hp]
    simp only [interfaceBondEnergy, hr.1, hr.2]
  · have hnone (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F) :
        axisPlanePoint i b.1 ∉ axisSupportLift i d.support ∧
          axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∉ axisSupportLift i d.support := by
      constructor
      · intro h; exact hs ⟨d, hd, Or.inl h⟩
      · intro h; exact hs ⟨d, hd, Or.inr h⟩
    have h₀ : ¬ ∃ d ∈ F, axisPlanePoint i b.1 ∈ axisSupportLift i d.support := by
      rintro ⟨d, hd, h⟩; exact (hnone d hd).1 h
    have h₁ : ¬ ∃ d ∈ F, axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈
        axisSupportLift i d.support := by
      rintro ⟨d, hd, h⟩; exact (hnone d hd).2 h
    have hl : interfaceBondEnergy (rebaseAxisDefectPatch F hF τ') b =
        interfaceBondEnergy τ' b := by
      simp only [interfaceBondEnergy, rebaseAxisDefectPatch, if_neg h₀, if_neg h₁]
    rw [hl, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    simp only [interfaceBondEnergy, axisTorusDefect_eq_off_support d b.1 (hnone d hd).1,
      axisTorusDefect_eq_off_support d _ (hnone d hd).2, sub_self]

/-- Reference transport on incident bonds suffices for exact additivity
of the frozen physical Ising excess. This is a conditional helper, not
the isolated-component excess identity. -/
theorem rebaseAxisDefectPatch_energy_of_reference_eq {i : Fin 3}
    (τ τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1)) (hF : AxisDefectFamilySeparated F)
    (href : ∀ d ∈ F, ∀ b : Bond,
      (axisPlanePoint i b.1 ∈ axisSupportLift i d.support ∨
        axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift i d.support) →
      τ'.1 b.1 = τ.1 b.1 ∧ τ'.1 (b.1 + TiltedIsing.unitVec b.2) =
        τ.1 (b.1 + TiltedIsing.unitVec b.2)) :
    (TiltedIsing.isingEnergy n (rebaseAxisDefectPatch F hF τ'.1) : ℤ) -
        TiltedIsing.isingEnergy n τ'.1 =
      ∑ d ∈ F, ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
        TiltedIsing.isingEnergy n τ.1) := by
  let P : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨_, rebaseAxisDefectPatch_periodic F hF τ'⟩
  let state (d : AxisTorusDefect n Θ₁ Θ₂ i τ.1) : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨d.configuration, d.periodicBubbleFree.choose, d.periodicBubbleFree.choose_spec.1⟩
  have he (b : Bond) : interfaceCellBondEnergy n P.1 b - interfaceCellBondEnergy n τ'.1 b =
      ∑ d ∈ F, (interfaceCellBondEnergy n d.configuration b -
        interfaceCellBondEnergy n τ.1 b) := by
    have h := rebaseAxisDefectPatch_bondEnergy_of_reference_eq F hF τ'.1 b
      (fun d hd => href d hd b)
    by_cases hb : 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
        0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ)
    · have hj (σ : Cube → Bool) : interfaceCellBondEnergy n σ b = interfaceBondEnergy σ b := by
        simp [interfaceCellBondEnergy, interfaceCellBonds, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
          interfaceBondEnergy]
      simpa only [hj] using h
    · have hj (σ : Cube → Bool) : interfaceCellBondEnergy n σ b = 0 := by
        apply if_neg
        intro h
        exact hb ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      simp only [hj, sub_self, Finset.sum_const_zero]
  rw [← interfaceCellBondEnergy_finsum P, ← interfaceCellBondEnergy_finsum τ',
    ← finsum_sub_distrib (interfaceCellBondEnergy_finite P) (interfaceCellBondEnergy_finite τ')]
  simp_rw [he]
  have hc := finsum_sum_comm F
    (fun b d => interfaceCellBondEnergy n d.configuration b - interfaceCellBondEnergy n τ.1 b)
    (fun d _ => (interfaceCellBondEnergy_finite (state d)).sub
      (interfaceCellBondEnergy_finite τ))
  rw [hc]
  apply Finset.sum_congr rfl
  intro d _
  rw [finsum_sub_distrib (interfaceCellBondEnergy_finite (state d))
    (interfaceCellBondEnergy_finite τ), interfaceCellBondEnergy_finsum (state d),
    interfaceCellBondEnergy_finsum τ]

/-- Any separated subfamily over its original fixed-end reference has
additive actual Ising excess, with no further hypotheses. -/
theorem combineAxisDefectFamily_energy {i : Fin 3}
    (τ : PeriodicTorusSurface n Θ₁ Θ₂)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1)) (hF : AxisDefectFamilySeparated F) :
    (TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 F hF) : ℤ) -
        TiltedIsing.isingEnergy n τ.1 =
      ∑ d ∈ F, ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
        TiltedIsing.isingEnergy n τ.1) := by
  have h := rebaseAxisDefectPatch_energy_of_reference_eq τ τ F hF
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have he : rebaseAxisDefectPatch F hF τ.1 =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 F hF := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq F hF τ.1 c rfl
  rwa [he] at h

end
end TiltedIsing.Impl.Interface
