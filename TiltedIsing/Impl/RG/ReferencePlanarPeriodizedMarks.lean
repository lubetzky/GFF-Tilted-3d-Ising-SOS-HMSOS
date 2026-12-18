-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSampledKernel
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTwistIdentification
import Mathlib.Tactic

/-! # The gauged periodization of the planar marks

On the dimer torus the marks are the gauged
periodizations of the planar sampled reference ultraviolet kernels, with
the colour twist (black legs `τ_ω⁻¹`, white legs `τ_ω`,
`τ_ω = e^{i p_ω·} θ`; `finiteVolumeBBFColourTwist`). This file defines that
periodization for the planar initial marks and derives the following from the bulk structure, for an ARBITRARY bulk kernel `V`:

* the anchored chart represents the full quotient kernel: the input at
 a quotient word is the absolutely convergent signed image sum of the bulk
 kernel over all lifts pinned at ANY selected occurrence
 (`referencePlanar_physicalInput_hasSum`);
* antisymmetry under every permutation of the occurrences, including those
 that move the root (`referencePlanar_physicalInput_perm`);
* balance: unbalanced words have input `0`
 (`referencePlanar_physicalInput_eq_zero_of_not_balanced`);
* translation covariance on the quotient: the input is invariant under a
 common translation of the quotient word
 (`referencePlanar_physicalInput_translate`); on lifts, the gauged summand
 is invariant under every lattice translation
 (`finiteVolumeBBF_gaugedBulkInput_translate`, balanced words);
* the norm of the periodized chart is at most the bulk norm, uniformly
 in the quotient and the boundary character
 (`referencePlanar_periodizedMark_norm_le`).

No property of the reference model enters: the bulk `JetKernel` structure
(antisymmetry, support, translation law) is all that is used.
-/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The colour twist has unit modulus when the boundary character does. -/
theorem referencePlanar_colourTwist_norm (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ x, ‖θ x‖ = 1) (l : Fin 4) (x : ℤ × ℤ) :
    ‖finiteVolumeBBFColourTwist p θ l x‖ = 1 := by
  have hτ (w : Fin 2) (v : ℤ × ℤ) : ‖finiteVolumeBBFFlavorTwist p θ w v‖ = 1 := by
    rw [show finiteVolumeBBFFlavorTwist p θ w v =
        finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v from rfl,
      norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  unfold finiteVolumeBBFColourTwist
  split_ifs
  · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
  · exact hτ _ _

/-- The periodization phase on the period lattice: the colour twist of
each non-root leg, restricted to `Γ`. -/
@[expose] noncomputable def referencePlanar_r10Phase (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar (ℤ × ℤ) ℂ) (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) (a : Fin (n + 2) → JetLeg)
    (j : Fin (n + 1)) : AddChar Γ ℂ :=
  (finiteVolumeBBFColourTwist p θ (a j.succ).1).compAddMonoidHom Γ.subtype

theorem referencePlanar_r10Phase_norm (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ x, ‖θ x‖ = 1) (Γ : AddSubgroup (ℤ × ℤ)) :
    ∀ n a j γ, ‖referencePlanar_r10Phase p θ Γ n a j γ‖ = 1 :=
  fun _ a j γ => referencePlanar_colourTwist_norm p θ hθ (a j.succ).1 γ.val

/-- The gauged periodization of a bulk kernel on the quotient by `Γ`,
with boundary character `θ`. -/
@[expose] noncomputable def referencePlanar_periodize {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    FiniteVolumeJetChart Γ :=
  V.periodizedChart Γ (referencePlanar_r10Phase p θ Γ) (referencePlanar_r10Phase_norm p θ hθ Γ)
    κ ρ s hκ hρ hs hV

/-- **The anchored chart represents the full quotient kernel.** At every
quotient word and every selected occurrence, the input of the periodized
kernel is the absolutely convergent signed image sum of the bulk kernel,
twisted by the colour twist, over all lifts pinned at that occurrence. -/
theorem referencePlanar_physicalInput_hasSum {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Q[Γ]) (pivot : Fin (n + 2)) :
    HasSum (fun z : {z : Fin (n + 2) → ℤ × ℤ //
        z pivot = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x pivot} =>
      if jetKernelOneStepWordColorMask b α then
        V.value (n + 2) α z.val * ∏ j, finiteVolumeBBFColourTwist p θ (α j).1 (z.val j)
      else 0)
      (finiteVolumeBBFPhysicalInput Γ (finiteVolumeBBFFlavorTwist p θ) κ ρ s
        (referencePlanar_periodize V Γ θ hθ κ ρ s hκ hρ hs hV) n b α x) :=
  (finiteVolumeBBFPhysicalInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV n b α x pivot
    (referencePlanar_r10Phase_norm p θ hθ Γ)).2

/-- The colour mask is a property of the word, so it commutes with
relabelling the occurrences. -/
theorem referencePlanar_colorMask_perm {n : ℕ} (b : Fin n → Bool) (α : Fin n → JetLeg)
    (π : Equiv.Perm (Fin n)) :
    jetKernelOneStepWordColorMask (b ∘ π) (α ∘ π) ↔ jetKernelOneStepWordColorMask b α := by
  unfold jetKernelOneStepWordColorMask
  constructor
  · intro h j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (π.symm j)
  · intro h j
    exact h (π j)

/-- **Antisymmetry, including permutations that move the root.** -/
theorem referencePlanar_physicalInput_perm {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Q[Γ]) (π : Equiv.Perm (Fin (n + 2))) :
    let u := referencePlanar_periodize V Γ θ hθ κ ρ s hκ hρ hs hV
    finiteVolumeBBFPhysicalInput Γ (finiteVolumeBBFFlavorTwist p θ) κ ρ s u n
        (b ∘ π) (α ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) *
        finiteVolumeBBFPhysicalInput Γ (finiteVolumeBBFFlavorTwist p θ) κ ρ s u n b α x := by
  intro u
  let χ := fun l => finiteVolumeBBFColourTwist p θ l
  let Y := {z : Fin (n + 2) → ℤ × ℤ // z (π 0) = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x (π 0)}
  let Y' := {z : Fin (n + 2) → ℤ × ℤ //
    z 0 = 0 ∧ ∀ i, (z i : Q[Γ]) = (x ∘ π) i - (x ∘ π) 0}
  let F : Y → ℂ := fun z => if jetKernelOneStepWordColorMask b α then
    V.value (n + 2) α z.val * ∏ j, χ (α j).1 (z.val j) else 0
  let F' : Y' → ℂ := fun z => if jetKernelOneStepWordColorMask (b ∘ π) (α ∘ π) then
    V.value (n + 2) (α ∘ π) z.val * ∏ j, χ ((α ∘ π) j).1 (z.val j) else 0
  have hF := referencePlanar_physicalInput_hasSum V Γ θ hθ κ ρ s hκ hρ hs hV n b α x (π 0)
  have hF' := referencePlanar_physicalInput_hasSum V Γ θ hθ κ ρ s hκ hρ hs hV n
    (b ∘ π) (α ∘ π) (x ∘ π) 0
  let e : Y ≃ Y' :=
    { toFun := fun z => ⟨z.val ∘ π, z.property.1, fun i => z.property.2 (π i)⟩
      invFun := fun z => ⟨z.val ∘ π.symm,
        by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using z.property.1,
        fun i => by
          have := z.property.2 (π.symm i)
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this⟩
      left_inv := fun z => Subtype.ext (funext fun i => by simp)
      right_inv := fun z => Subtype.ext (funext fun i => by simp) }
  have hcomp : F' ∘ e = fun z => (Equiv.Perm.sign π : ℂ) * F z := by
    funext z
    simp only [Function.comp_apply, F, F', e, Equiv.coe_fn_mk]
    rw [if_congr (referencePlanar_colorMask_perm b α π) rfl rfl]
    split_ifs
    · rw [V.antisymmetric, mul_assoc]
      congr 2
      exact Fintype.prod_equiv π _ _ (fun j => rfl)
    · rw [mul_zero]
  have h1 : HasSum (F' ∘ e) (finiteVolumeBBFPhysicalInput Γ (finiteVolumeBBFFlavorTwist p θ)
      κ ρ s u n (b ∘ π) (α ∘ π) (x ∘ π)) := (e.hasSum_iff).mpr hF'
  rw [hcomp] at h1
  exact h1.unique (hF.mul_left _)

/-- **Balance.** Unbalanced words have zero periodized input. -/
theorem referencePlanar_physicalInput_eq_zero_of_not_balanced {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ x, ‖θ x‖ = 1) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : V.FiniteAt κ ρ s) (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (hα : ¬ InfraredBalancedLabels (fun i => (α i).1)) (x : Fin (n + 2) → Q[Γ]) :
    finiteVolumeBBFPhysicalInput Γ (finiteVolumeBBFFlavorTwist p θ) κ ρ s
      (referencePlanar_periodize V Γ θ hθ κ ρ s hκ hρ hs hV) n b α x = 0 := by
  have h := referencePlanar_physicalInput_hasSum V Γ θ hθ κ ρ s hκ hρ hs hV n b α x 0
  have hz : ∀ z : {z : Fin (n + 2) → ℤ × ℤ // z 0 = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x 0},
      V.value (n + 2) α z.val = 0 :=
    fun z => V.support (n + 2) α (fun hh => hα hh.2.2) z.val
  simp only [hz, zero_mul, ite_self] at h
  exact h.unique hasSum_zero

/-- **Translation covariance on the quotient.** A common translation of the
quotient word leaves the periodized input unchanged. -/
theorem referencePlanar_physicalInput_translate (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (u : FiniteVolumeJetChart Γ) (n : ℕ)
    (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ])
    (c : Q[Γ]) :
    finiteVolumeBBFPhysicalInput Γ twist κ ρ s u n b α (fun i => x i + c) =
      finiteVolumeBBFPhysicalInput Γ twist κ ρ s u n b α x := by
  simp only [finiteVolumeBBFPhysicalInput, add_sub_add_right_eq_sub]

/-- **Norm.** The periodized chart is bounded by the bulk norm,
uniformly in the period lattice and the boundary character. -/
theorem referencePlanar_periodize_norm_le {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κ ρ s hκ hρ hs hV‖ ≤ V.normAt κ ρ s :=
  (V.periodizedChart_norm_le Γ _ (referencePlanar_r10Phase_norm p θ hθ Γ) κ ρ s hκ hρ hs hV).2

variable [JetSamplingKernel]

/-- The marks on the dimer torus: the gauged
periodization of the planar initial marks. -/
@[expose] noncomputable def referencePlanar_periodizedMark (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → MeasureTheory.VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : (referencePlanar_initialMark D p k μ).FiniteAt κ ρ s) : FiniteVolumeJetChart Γ :=
  referencePlanar_periodize (referencePlanar_initialMark D p k μ) Γ θ hθ κ ρ s hκ hρ hs hV

/-- **C5 for the periodized planar marks**, collected: the marks are
irrelevant bulk kernels; their periodized input at every quotient word is
the image sum at any pivot, antisymmetric under all permutations, zero on
unbalanced words, invariant under common translations, and of norm at most
the bulk norm. -/
theorem referencePlanar_periodizedMark_C5 (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → MeasureTheory.VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : (referencePlanar_initialMark D p k μ).FiniteAt κ ρ s) :
    let V := referencePlanar_initialMark D p k μ
    let u := referencePlanar_periodizedMark D p k μ Γ θ hθ κ ρ s hκ hρ hs hV
    let I := finiteVolumeBBFPhysicalInput Γ (finiteVolumeBBFFlavorTwist p θ) κ ρ s u
    V.IsIrrelevant ∧
    (∀ n b α x (pivot : Fin (n + 2)),
      HasSum (fun z : {z : Fin (n + 2) → ℤ × ℤ //
          z pivot = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x pivot} =>
        if jetKernelOneStepWordColorMask b α then
          V.value (n + 2) α z.val * ∏ j, finiteVolumeBBFColourTwist p θ (α j).1 (z.val j)
        else 0) (I n b α x)) ∧
    (∀ n b α x (π : Equiv.Perm (Fin (n + 2))),
      I n (b ∘ π) (α ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * I n b α x) ∧
    (∀ n b α, ¬ InfraredBalancedLabels (fun i => (α i).1) → ∀ x, I n b α x = 0) ∧
    (∀ n b α x (c : Q[Γ]), I n b α (fun i => x i + c) = I n b α x) ∧
    ENNReal.ofReal ‖u‖ ≤ V.normAt κ ρ s := by
  intro V u I
  exact ⟨referencePlanar_initialMark_isIrrelevant D p k μ,
    fun n b α x pivot =>
      referencePlanar_physicalInput_hasSum V Γ θ hθ κ ρ s hκ hρ hs hV n b α x pivot,
    fun n b α x π => referencePlanar_physicalInput_perm V Γ θ hθ κ ρ s hκ hρ hs hV n b α x π,
    fun n b α hα x =>
      referencePlanar_physicalInput_eq_zero_of_not_balanced V Γ θ hθ κ ρ s hκ hρ hs hV n b α hα x,
    fun n b α x c => referencePlanar_physicalInput_translate Γ _ κ ρ s u n b α x c,
    referencePlanar_periodize_norm_le V Γ θ hθ κ ρ s hκ hρ hs hV⟩

/-! ## Statement

* Source: §5.7.3 [`sec:height-gaussianity`]; the periodization of bulk
 kernels with the colour twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`],
 `finiteVolumeBBFPhysicalInput_hasSum_at_pivot`).
* Lean: `referencePlanar_periodize`, `referencePlanar_periodizedMark`
 (definitions); `referencePlanar_physicalInput_hasSum`,
 `referencePlanar_physicalInput_perm`,
 `referencePlanar_physicalInput_eq_zero_of_not_balanced`,
 `referencePlanar_physicalInput_translate`, `referencePlanar_periodize_norm_le`,
 `referencePlanar_periodizedMark_C5`.
* Quantifier order: for every bulk kernel (resp. every planar measure
 family), lattice `Γ`, unit boundary character `θ`, norm parameters with
 `FiniteAt`, then every word, quotient word, pivot and permutation.
* Premises: `‖θ x‖ = 1` and `FiniteAt` (needed to form the chart; the
 finiteness of the planar marks is the bound, proved separately).
 Neither is a source hypothesis added to a source statement.
* What this means here: the root-pinned chart is the chart of a bulk
 kernel, so its relation to the full quotient kernel (image sum at any
 pivot), antisymmetry including root moves, balance and covariance are
 consequences of the bulk structure, for every boundary character; no
 condition relating the twist to a torus boundary sign is needed (compare
 `finiteVolumeBBFColourTwist_ne_sign_of_fermiPhase`).
-/

end TiltedIsing.Impl.RG
