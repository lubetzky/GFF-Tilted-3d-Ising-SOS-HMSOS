-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticPositiveBranching
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticRoleSum
import Mathlib.Tactic

/-! # Exact comparison of the anchor value and the signed quadratic readout -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The sum of anchor-collapsed quadratic contractions. Each term keeps
the signed probes, original site-word coefficient and the twist phase
of the original lifted marked word. -/
@[expose] noncomputable def witnessEndpointSampledQuadraticAnchorOrder
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (anchor : Q[Γ]) (t : ℂ)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ dmax) → Fin (p.1.val + 2) → ℤ × ℤ)
    (r : ℕ) : ℂ :=
  ∑ root : Fin (r + 1), ∑ f : Fin (r + 1) → Fin (2 * dmax),
    let g i := (f i).val + 2
    let E := (Fintype.piFinset (fun i => Finset.range (g i + 1))).filter (fun e => (∑ i, e i) = 2)
    (∑ e : {e // e ∈ E}, ∑ S : JetKernelOneStepSelections g e.val,
      ∑ y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ],
        witnessEndpointSampledQuadraticAnchorTerm Γ τ p₀ p₁ matrix idx c mark root anchor t f
          ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y
          (lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y root)⟩)) /
      ((r + 1).factorial : ℂ)

private theorem degreeTwo_subtypeSum_eq {r : ℕ} (g : Fin r → ℕ)
    (term : (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (g i + 1))}) →
      JetKernelOneStepSelections g e.val → ℂ) :
    let P := Fintype.piFinset (fun i => Finset.range (g i + 1))
    let keep (e : Fin r → ℕ) := (∑ i, e i) = 2
    (∑ e : {e // e ∈ P.filter keep}, ∑ S : JetKernelOneStepSelections g e.val,
      term ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S) =
    ∑ e : {e // e ∈ P}, if keep e.val then ∑ S, term e S else 0 := by
  intro P keep
  let E : {e // e ∈ P.filter keep} ≃ {e : {e // e ∈ P} // keep e.val} :=
    { toFun := fun e => ⟨⟨e.val, (Finset.mem_filter.mp e.property).1⟩, (Finset.mem_filter.mp e.property).2⟩
      invFun := fun e => ⟨e.val.val, Finset.mem_filter.mpr ⟨e.val.property, e.property⟩⟩
      left_inv := fun e => Subtype.ext rfl
      right_inv := fun e => Subtype.ext (Subtype.ext rfl) }
  refine (E.sum_comp (fun e => ∑ S, term e.val S)).trans ?_
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ P} => keep e.val), ∑ S, term e S :=
      (Finset.sum_subtype _ (fun e => by simp) (fun e => ∑ S, term e S)).symm
    _ = _ := Finset.sum_filter (fun e : {e // e ∈ P} => keep e.val) (fun e => ∑ S, term e S)

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The full signed marked quadratic readout is
the sum of the anchor-collapsed contractions and the displacement
defect. The identity uses the same lift in both summands and the
same factorial at each order. -/
theorem witnessEndpoint_sampledQuadraticOrderDefect_add_anchor_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m dmax : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ dmax → ℂ)
    (anchor : Q[Γ]) (t : ℂ)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ dmax) → Fin (p.1.val + 2) → ℤ × ℤ)
    (r : ℕ) :
    witnessEndpointSampledQuadraticOrderDefect Γ τ p₀ p₁ matrix idx c mark anchor t lift r +
      witnessEndpointSampledQuadraticAnchorOrder Γ τ p₀ p₁ matrix idx c mark anchor t lift r =
      ((r + 1).factorial : ℂ)⁻¹ * ∑ root : Fin (r + 1), ∑ a,
        topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
          (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l) c mark root a) := by
  unfold witnessEndpointSampledQuadraticOrderDefect witnessEndpointSampledQuadraticAnchorOrder
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro root _
  rw [witnessEndpoint_sampledQuadraticChoices_eq_degreeTwoSum Γ matrix idx idx
    (witnessEndpointSampledPairProbe Γ τ p₀ p₁) c mark root t,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let g i := (f i).val + 2
  let E := (Fintype.piFinset (fun i => Finset.range (g i + 1))).filter (fun e => (∑ i, e i) = 2)
  let Y := (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]
  let term (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (g i + 1))})
      (S : JetKernelOneStepSelections g e.val) (y : Y) :=
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
      (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l) c mark root
      ((finiteVolumeBBFSiteWordSelectionEquiv Γ dmax (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩))
  let fac := ((r + 1).factorial : ℂ)
  let A (e : {e // e ∈ E}) (S : JetKernelOneStepSelections g e.val) (y : Y) :=
    witnessEndpointSampledQuadraticAnchorTerm Γ τ p₀ p₁ matrix idx c mark root anchor t f
      ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y
      (lift ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y root)⟩)
  change
    (∑ e : {e // e ∈ E}, ∑ S, ∑ y, (term ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y -
      A e S y)) / fac + (∑ e, ∑ S, ∑ y, A e S y) / fac = _
  rw [← add_div, ← Finset.sum_add_distrib]
  have hSum :
      (∑ e : {e // e ∈ E}, ((∑ S, ∑ y, (term ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y -
        A e S y)) + ∑ S, ∑ y, A e S y)) =
      ∑ e : {e // e ∈ E}, ∑ S, ∑ y, term ⟨e.val, (Finset.mem_filter.mp e.property).1⟩ S y := by
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    exact sub_add_cancel _ _
  rw [hSum, degreeTwo_subtypeSum_eq g (fun e S => ∑ y, term e S y), div_eq_mul_inv, mul_comm _ fac⁻¹]
  apply congrArg (fac⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · apply Finset.sum_congr rfl
    intro S _
    exact (Fintype.sum_fiberwise
      (fun (y : Y) i l => decide ((y i l).1.1.val % 2 = 0)) (term e S)).symm
  · rfl

end TiltedIsing.Impl.Transfer
