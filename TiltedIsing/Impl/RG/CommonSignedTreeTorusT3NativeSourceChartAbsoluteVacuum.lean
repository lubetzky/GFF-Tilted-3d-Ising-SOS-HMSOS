-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVertexReindex
import Mathlib.Tactic

/-! # Vacuum and nonconstant terms of the absolute shell readout -/

public section

open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ
local notation "Ret[" f "]" =>
  {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 2 + 1))}

private theorem sum_colorFiber {r : ℕ} (f e : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => f i + 2) e)
    {E : Type*} [AddCommMonoid E] (F : ((i : Fin r) → Fin (f i + 2) → Bool) → E)
    (hz : ∀ b, (¬ ∃ c : JetKernelOneStepColorFiber f e S, c.val = b) → F b = 0) :
    (∑ b, F b) = ∑ b : JetKernelOneStepColorFiber f e S, F b.val := by
  let inj : JetKernelOneStepColorFiber f e S ↪ ((i : Fin r) → Fin (f i + 2) → Bool) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  change (∑ b, F b) = ∑ b, F (inj b)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hz b
  rintro ⟨c, rfl⟩
  exact hb (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩)

/-- The signed fixed-degree selection sum of independent incoming rows
decomposes into the nonconstant colour fibers and the empty retained word. -/
theorem finiteVolumeBBF_absoluteSelection_sum_eq_nonconstant_add_vacuum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d j : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i p, ¬ Even (p.1.val + 2) → c i p = 0)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j)
    (f : Fin (r + 1) → Fin (2 * d)) :
    let F := fun (e : Ret[fun i => (f i).val])
      (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val) color =>
      ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color},
        finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w v f S color y.val
    let vacuum := ∑ e : Ret[fun i => (f i).val], if (∑ i, e.val i) = 0 then
      ∑ S, ∑ color, grassmannScalarPart j (F e S color) else 0
    (∑ e : Ret[fun i => (f i).val], ∑ S, ∑ color, F e S color) =
      (∑ i : Σ (e : Ret[fun i => (f i).val])
          (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val),
          JetKernelOneStepColorFiber (fun i => (f i).val) e.val S,
        F i.1 i.2.1 i.2.2.val) + vacuum • (1 : Algebra j) := by
  intro F vacuum
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, vacuum, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : (∑ i, e.val i) = 0
  · simp only [ite_eq_left he, Finset.sum_smul, ← Finset.sum_add_distrib]
    have hnone (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val) :
        IsEmpty (JetKernelOneStepColorFiber (fun i => (f i).val) e.val S) := ⟨fun color => by
      have hh := color.property.2.1
      rw [jetKernelOneStepInputRole_external_count, he] at hh
      omega⟩
    apply Finset.sum_congr rfl
    intro S _
    have := hnone S
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    apply Finset.sum_congr rfl
    intro color _
    let role := jetKernelOneStepInputRole S (fun i j =>
      jetKernelOneStepColorRepresentative (color i j))
    have hf : firstTreeRoleCount role .external = 0 := by
      rw [show firstTreeRoleCount role .external = ∑ i, e.val i from
        jetKernelOneStepInputRole_external_count S _, he]
    simp only [F, map_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [finiteVolumeBBFAbsoluteSelectionPolynomial]
    by_cases h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · have hbal := h
      dsimp only [role] at hbal
      rw [dite_eq_left hbal]
      simp only [map_smul, smul_eq_mul, ← smul_smul]
      conv_lhs => rw [finiteVolumeBBFChoicePolynomial_eq_vacuum C _ _ hbal _ _ _ hf]
    · dsimp only [role] at h
      simp [h]
  · simp only [ite_eq_right he, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro S _
    apply sum_colorFiber _ e.val S (F e S)
    intro color hbad
    let role := jetKernelOneStepInputRole S (fun i j =>
      jetKernelOneStepColorRepresentative (color i j))
    by_cases hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · have hodd : ¬ ∀ i, Even ((f i).val + 2) := fun hEven =>
        (finiteVolumeBBF_balancedColor_vacuum_or_chart (fun i => (f i).val) e.val S
          color hEven hbal).elim he hbad
      push Not at hodd
      obtain ⟨i, hi⟩ := hodd
      apply Finset.sum_eq_zero
      intro y _
      dsimp only [finiteVolumeBBFAbsoluteSelectionPolynomial]
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (hc i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y.val i)⟩ hi),
        mul_zero, zero_smul]
    · dsimp only [role] at hbal
      simp [F, finiteVolumeBBFAbsoluteSelectionPolynomial, hbal]

/-- The complete finite BBF order with independent vertex coefficients
is the sum on the nonconstant colour fibers plus its empty retained term. -/
theorem finiteVolumeBBF_vertexOrder_eq_nonconstant_add_vacuum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d j : ℕ}
    (c : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ i p, ¬ Even (p.1.val + 2) → c i p = 0)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j) :
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let F := fun (f : Fin (r + 1) → Fin (2 * d)) (e : Ret[fun i => (f i).val])
      (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val) color =>
      ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color},
        finiteVolumeBBFAbsoluteSelectionPolynomial Γ c C b w v f S color y.val
    let vacuum : ℂ := ∑ f : Fin (r + 1) → Fin (2 * d), ∑ e : Ret[fun i => (f i).val],
      if (∑ i, e.val i) = 0 then
        ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
          ∑ color : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
            grassmannScalarPart j (F f e S color)
      else 0
    (∑ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      ((r + 1).factorial : ℂ)⁻¹ •
        let words := finiteVolumeBBFSiteWord ∘ p
        let family := firstTreeInputWordFamily words
        let label := firstTreeInputSlotLabel words
        (∏ i, c i (p i)) • finiteVolumeBBFWordPolynomial C family (black ∘ label)
          (b ∘ label) (w ∘ label) (v ∘ label)) =
      (∑ f : Fin (r + 1) → Fin (2 * d),
        ∑ i : Σ (e : Ret[fun i => (f i).val])
          (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val),
          JetKernelOneStepColorFiber (fun i => (f i).val) e.val S,
        F f i.1 i.2.1 i.2.2.val) + vacuum • (1 : Algebra j) := by
  intro black F vacuum
  rw [finiteVolumeBBF_vertexOrder_eq_siteWordSelections Γ c hc C b w v]
  have hselection (f : Fin (r + 1) → Fin (2 * d)) (e : Ret[fun i => (f i).val])
      (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
      (color : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :
      (∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color},
        finiteVolumeBBFVertexSelectionTerm Γ c C b w v
          ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
            ⟨f, ⟨e, S⟩, y.val⟩)) = F f e S color := by
    exact Finset.sum_congr rfl fun y _ =>
      finiteVolumeBBFVertexSelectionTerm_eq_absolute Γ c C b w v f e S color y.val y.property
  dsimp only
  simp_rw [hselection]
  simp only [vacuum, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simpa only [Finset.sum_smul] using
    finiteVolumeBBF_absoluteSelection_sum_eq_nonconstant_add_vacuum Γ c hc C b w v f

end TiltedIsing.Impl.RG
