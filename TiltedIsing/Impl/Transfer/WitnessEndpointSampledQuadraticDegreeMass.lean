-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticAllColors
import Mathlib.Tactic

/-! # Complete site-word masses in the quadratic defect -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The engineering mass at one degree, over the original complete site
words. Ordinary words are pinned at their first slot. Marked words can
use a first-moment weight on the complete absolute row. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticDegreeMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {dmax : ℕ}
    (s ρ : ℝ) (c : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ) (pinned : Prop)
    (n : Fin (2 * dmax)) : ℝ :=
  ∑ y : {y : Fin (n.val + 2) → JetLeg × Q[Γ] // pinned → (y 0).2 = 0},
    let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
      ⟨n, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y.val⟩
    (s ^ 2)⁻¹ * (ρ * Real.sqrt s) ^ (n.val + 2) * s ^ (∑ l, (y.val l).1.2.order) *
      (‖c p‖ * G p)

theorem witnessEndpoint_sampledQuadraticDegreeMass_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {dmax : ℕ}
    {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (c : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ) (hG : ∀ p, 0 ≤ G p)
    (pinned : Prop) (n : Fin (2 * dmax)) :
    0 ≤ witnessEndpointSampledQuadraticDegreeMass Γ s ρ c G pinned n := by
  unfold witnessEndpointSampledQuadraticDegreeMass
  apply Finset.sum_nonneg
  intro y _
  dsimp only
  exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (hG _))

private theorem witnessEndpoint_sum_quadraticWordMass_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {dmax : ℕ}
    (s ρ : ℝ) (c : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ) (pinned : Prop)
    (n : Fin (2 * dmax)) :
    let Word := Fin (n.val + 2) → JetLeg
    let Row := {x : Fin (n.val + 2) → Unit × Q[Γ] // pinned → (x 0).2 = 0}
    (∑ L : Word, (s ^ 2)⁻¹ * (ρ * Real.sqrt s) ^ (n.val + 2) * s ^ (∑ l, (L l).2.order) *
      ∑ x : Row,
        let p : FiniteVolumeBBFSiteWordIndex Γ dmax :=
          ⟨n, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun l => (L l, (x.val l).2))⟩
        ‖c p‖ * G p) = witnessEndpointSampledQuadraticDegreeMass Γ s ρ c G pinned n := by
  intro Word Row
  let E : Word × Row ≃ {y : Fin (n.val + 2) → JetLeg × Q[Γ] // pinned → (y 0).2 = 0} :=
    { toFun := fun p => ⟨fun l => (p.1 l, (p.2.val l).2), p.2.property⟩
      invFun := fun y => (fun l => (y.val l).1, ⟨fun l => ((), (y.val l).2), y.property⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (funext fun l =>
        Prod.ext (Subsingleton.elim _ _) rfl))
      right_inv := fun y => Subtype.ext (funext fun l => Prod.ext rfl rfl) }
  rw [witnessEndpointSampledQuadraticDegreeMass, ← E.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro L _
  rw [Finset.mul_sum]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The full-word masses in the counted defect agree with the separate
pinned ordinary and absolute marked degree masses. -/
theorem witnessEndpoint_sampledSum_quadraticMass_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r dmax : ℕ}
    (s ρ : ℝ) (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (f : Fin (r + 1) → Fin (2 * dmax)) (root : Fin (r + 1))
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ) (i : Fin (r + 1)) :
    (∑ L, witnessEndpointSampledQuadraticMass Γ s ρ c mark f root G i L) =
      if i = root then witnessEndpointSampledQuadraticDegreeMass Γ s ρ mark G False (f i)
      else witnessEndpointSampledQuadraticDegreeMass Γ s ρ c (fun _ => 1) True (f i) := by
  let a := if i = root then mark else c
  let w := if i = root then G else fun _ => 1
  have h := witnessEndpoint_sum_quadraticWordMass_eq Γ s ρ a w (i ≠ root) (f i)
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro L _
    unfold witnessEndpointSampledQuadraticMass
    congr 1
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) ?_
    intro x _
    by_cases hi : i = root
    · simp only [a, w, ite_eq_left hi]
    · simp only [a, w, ite_eq_right hi]
  · by_cases hi : i = root
    · subst i
      have hp : (root ≠ root) = False := eq_false (fun hn => hn rfl)
      simp only [a, w, ite_true]
      exact congrArg (fun pin => witnessEndpointSampledQuadraticDegreeMass Γ s ρ mark G pin (f root)) hp
    · have hp : (i ≠ root) = True := eq_true hi
      simp only [a, w, ite_eq_right hi]
      exact congrArg (fun pin => witnessEndpointSampledQuadraticDegreeMass Γ s ρ c (fun _ => 1) pin (f i)) hp

set_option backward.isDefEq.respectTransparency false in
/-- In scalar units the sum of the marked degree masses is exactly the
weighted sum over the original marked indices. -/
theorem witnessEndpoint_sampledQuadraticDegreeMass_sum_marked
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {dmax : ℕ}
    (s ρ : ℝ) (hs : 0 < s) (mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (G : FiniteVolumeBBFSiteWordIndex Γ dmax → ℝ) :
    s ^ 2 * (∑ n, witnessEndpointSampledQuadraticDegreeMass Γ s ρ mark G False n) =
      ∑ p : FiniteVolumeBBFSiteWordIndex Γ dmax,
        let row := finiteVolumeBBFSiteWordCoordinates Γ p.1 p.2
        (ρ * Real.sqrt s) ^ (p.1.val + 2) * s ^ (∑ l, (row l).1.2.order) * ‖mark p‖ * G p := by
  let I := FiniteVolumeBBFSiteWordIndex Γ dmax
  let E : (Σ n : Fin (2 * dmax),
      {y : Fin (n.val + 2) → JetLeg × Q[Γ] // False → (y 0).2 = 0}) ≃ I :=
    Equiv.sigmaCongrRight fun n =>
      (Equiv.subtypeUnivEquiv (fun _ h => h.elim)).trans (finiteVolumeBBFSiteWordCoordinates Γ n.val).symm
  rw [← E.sum_comp, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold witnessEndpointSampledQuadraticDegreeMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext y; simp only [Finset.mem_univ]) ?_
  intro y _
  let p : I := ⟨n, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y.val⟩
  rw [show E ⟨n, y⟩ = p from rfl]
  change s ^ 2 * (((s ^ 2)⁻¹ * (ρ * Real.sqrt s) ^ (n.val + 2) *
    s ^ (∑ l, (y.val l).1.2.order)) * (‖mark p‖ * G p)) =
    (ρ * Real.sqrt s) ^ (n.val + 2) *
    s ^ (∑ l, (finiteVolumeBBFSiteWordCoordinates Γ n.val p.2 l).1.2.order) * ‖mark p‖ * G p
  rw [show finiteVolumeBBFSiteWordCoordinates Γ n.val p.2 = y.val from Equiv.apply_symm_apply _ _]
  field_simp

end TiltedIsing.Impl.Transfer
