-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFRescaledInput
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import Mathlib.Tactic

/-! # Primitive data of the weighted quotient inputs -/

@[expose] public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual input kernel in one color sector of a selected BBF datum.
All labels remain in the original word order. -/
noncomputable def JetKernelOneStepColorDatum.quotientInput
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ s : ℝ) (u : Fin r → FiniteVolumeJetChart Γ) (i : Fin r)
    (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → Q[Γ]) : ℂ :=
  finiteVolumeBBFRescaledInput Γ τ κ s (u i) (d.degree i) (d.color i)
    (α ∘ Fin.cast (d.length i).symm) (x ∘ Fin.cast (d.length i).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Primitive datum for arbitrary weighted quotient inputs, so a
marked incoming chart can occupy any slot. Its individual original
input mass is the complete-word color slice of the chart norm. -/
noncomputable def JetKernelOneStepColorDatum.quotientNormData
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    JetKernelOneStepNormData JetLeg Q[Γ] H
      (fun i => d.degree i + 2) d.retained
      (fun i => finiteVolumeJetChartColorMass Γ (u i) (d.degree i) (d.color i)) lam := by
  let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
  let root := (d.retained_pivot_exists pin).choose
  let pivot := (d.retained_pivot_exists pin).choose_spec.choose
  have hpivot := (d.retained_pivot_exists pin).choose_spec.choose_spec
  refine finiteVolumeJetBBFNormData Γ d.family (fun i => d.degree i + 2)
    d.retained _ d.length (fun i => (d.length i).symm ▸ d.even i) d.external_eq d.capacity
    g ht U V hg hU hV κ s lam hκ hs hgl (d.quotientInput Γ τ κ s u) ?_ pin root pivot hpivot ?_
  · intro i α x t
    rw [JetKernelOneStepColorDatum.quotientInput, JetKernelOneStepColorDatum.quotientInput]
    exact congrArg norm (finiteVolumeBBFRescaledInput_translate Γ τ κ s (u i)
      (d.degree i) (d.color i) (α ∘ Fin.cast (d.length i).symm)
      (x ∘ Fin.cast (d.length i).symm) t)
  · intro i
    let ei := finCongr (d.length i)
    let X := JetLeg × Q[Γ]
    let G := {y : Fin (d.degree i + 2) → X // (y (ei (pivot i))).2 = 0}
    let F := {y : Fin (d.family.words i).length → X // (y (pivot i)).2 = 0}
    let reindex : G ≃ F :=
      { toFun := fun y => ⟨y.val ∘ ei, y.property⟩
        invFun := fun y => ⟨y.val ∘ ei.symm, by simpa [Function.comp_apply] using y.property⟩
        left_inv := by intro y; ext j <;> simp [Function.comp_apply]
        right_inv := by intro y; ext j <;> simp [Function.comp_apply] }
    rw [← reindex.tsum_eq]
    refine le_of_eq ((tsum_congr (fun y => ?_)).trans
      (finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs (u i)
        (d.degree i) (d.color i) (ei (pivot i))))
    have hcast {m n : ℕ} (h : m = n) (z : Fin n → Q[Γ]) :
        finiteVolumeJetBBFPositionWeight Γ κ s (z ∘ Fin.cast h) =
          finiteVolumeJetBBFPositionWeight Γ κ s z := by
      subst n
      rfl
    have hw := hcast (d.length i) (fun j => (y.val j).2)
    change ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
        ((fun j => (y.val j).2) ∘ Fin.cast (d.length i))) *
        ‖d.quotientInput Γ τ κ s u i
          (fun j => (y.val (ei j)).1) (fun j => (y.val (ei j)).2)‖ = _
    rw [hw]
    simp [JetKernelOneStepColorDatum.quotientInput, ei, Function.comp_def]

end TiltedIsing.Impl.RG
