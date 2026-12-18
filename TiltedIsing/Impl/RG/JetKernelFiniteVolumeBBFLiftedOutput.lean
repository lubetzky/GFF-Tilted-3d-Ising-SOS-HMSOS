-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedWord
import Mathlib.Tactic

/-! # Periodizing the retained row of a selected contraction -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- In a fiber over a complete quotient word, the contracted
occurrences can be lifted independently of the retained positions.
Only the retained pin is held at zero. -/
@[expose] def finiteVolumeBBFOccurrenceLiftEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {m n : ℕ}
    (z : Fin m → L × Q[Γ]) (α : Fin n → L) (x : Fin n → Q[Γ]) (pin : Fin n) :
    let P := fun v : L × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
    let Y := {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i}
    let U := {u : Fin m → L × (ℤ × ℤ) // P ∘ u = z}
    U × Y ≃ {v : {v : Fin (m + n) → L × (ℤ × ℤ) // (v (Fin.natAdd m pin)).2 = 0} //
      P ∘ v.val = Fin.append z (fun i => (α i, x i))} := by
  intro P Y U
  refine
    { toFun := fun t => ⟨⟨Fin.append t.1.val (fun i => (α i, t.2.val i)), by
        simpa only [Fin.append_right] using t.2.property.1⟩, ?_⟩
      invFun := fun v => (⟨fun j => v.val.val (Fin.castAdd n j), ?_⟩,
        ⟨fun i => (v.val.val (Fin.natAdd m i)).2, v.val.property, ?_⟩)
      left_inv := ?_
      right_inv := ?_ }
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_apply, Fin.append_left] using congrFun t.1.property j
    · simp only [Function.comp_apply, Fin.append_right, P, t.2.property.2 j]
  · funext i
    simpa only [Function.comp_apply, Fin.append_left] using congrFun v.property (Fin.castAdd n i)
  · intro i
    have h := congrArg (fun p : L × Q[Γ] => p.2) (congrFun v.property (Fin.natAdd m i))
    simpa only [Function.comp_apply, Fin.append_right, P] using h
  · intro t
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp only [Fin.append_left]
    · apply Subtype.ext
      funext i
      simp only [Fin.append_right]
  · intro v
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      have h := congrFun v.property (Fin.natAdd m j)
      rw [Fin.append_right] at h
      exact Prod.ext (congrArg Prod.fst h).symm rfl

/-- Sum a finite family of quotient fibers, then exchange the absolutely
convergent sum over internal occurrences with the retained positions. -/
theorem finiteVolumeBBF_sum_fibers_eq_outgoing_tsum
    {U Q Y : Type*} [Fintype Q] (pr : U → Q) (f : U × Y → ℂ)
    (hf : ∀ z : Q, Summable (fun v : (pr ⁻¹' {z} : Set U) × Y => ‖f (v.1.val, v.2)‖)) :
    (∑ z : Q, ∑' v : (pr ⁻¹' {z} : Set U) × Y, f (v.1.val, v.2)) =
      ∑' y : Y, ∑' u : U, f (u, y) := by
  let X := fun z : Q => (pr ⁻¹' {z} : Set U) × Y
  let g (p : Σ z, X z) := f (p.2.1.val, p.2.2)
  have hg : Summable (fun p => ‖g p‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hf, Summable.of_finite⟩
  let e : (Σ z, X z) ≃ U × Y :=
    (Equiv.sigmaProdDistrib (fun z => ↑(pr ⁻¹' {z} : Set U)) Y).symm.trans
      ((Equiv.sigmaFiberEquiv pr).prodCongr (Equiv.refl Y))
  have hge : g = f ∘ e := rfl
  have ha : Summable (fun p => ‖f p‖) :=
    e.summable_iff.mp hg
  calc
    _ = ∑' p, g p := by rw [hg.of_norm.tsum_sigma' (fun z => (hf z).of_norm), tsum_fintype]
    _ = ∑' p, f p := e.tsum_eq f
    _ = _ := by
      let E := Equiv.prodComm Y U
      have h := ha.of_norm.comp_injective E.injective
      rw [← E.tsum_eq f]
      exact h.tsum_prod

/-- The pinned lifts projecting to a specified complete quotient word. -/
abbrev FiniteVolumeBBFWordFiber
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {m n : ℕ}
    (z : Fin m → L × Q[Γ]) (α : Fin n → L) (x : Fin n → Q[Γ]) (pin : Fin n) :=
  {v : {v : Fin (m + n) → L × (ℤ × ℤ) // (v (Fin.natAdd m pin)).2 = 0} //
    (fun l : L × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))) ∘ v.val =
      Fin.append z (fun i => (α i, x i))}

/-- Sum first over the finite quotient internal tuples, then over the
pinned complete-word lifts. Absolute summability lets the retained
images be summed outside the bulk internal positions. -/
theorem finiteVolumeBBF_sum_wordFibers
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {m n : ℕ}
    (α : Fin n → L) (x : Fin n → Q[Γ]) (pin : Fin n) (F : (Fin (m + n) → L × (ℤ × ℤ)) → ℂ)
    (hF : ∀ z : Fin m → L × Q[Γ], Summable (fun v : FiniteVolumeBBFWordFiber Γ z α x pin =>
      ‖F v.val.val‖)) :
    (∑ z : Fin m → L × Q[Γ], ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, F v.val.val) =
      ∑' y : {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i},
        ∑' u : Fin m → L × (ℤ × ℤ), F (Fin.append u (fun i => (α i, y.val i))) := by
  let Y := {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i}
  let U := Fin m → L × (ℤ × ℤ)
  let Q := Fin m → L × Q[Γ]
  let pr (u : U) : Q := (fun v : L × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))) ∘ u
  let f (v : U × Y) : ℂ := F (Fin.append v.1 (fun i => (α i, v.2.val i)))
  let E (z : Q) : (pr ⁻¹' {z} : Set U) × Y ≃ FiniteVolumeBBFWordFiber Γ z α x pin :=
    finiteVolumeBBFOccurrenceLiftEquiv Γ z α x pin
  have hs (z : Q) : Summable (fun v : (pr ⁻¹' {z} : Set U) × Y => ‖f (v.1.val, v.2)‖) :=
    (E z).summable_iff.mpr (hF z)
  have he (z : Q) :
      (∑' v : FiniteVolumeBBFWordFiber Γ z α x pin, F v.val.val) =
        ∑' v : (pr ⁻¹' {z} : Set U) × Y, f (v.1.val, v.2) :=
    ((E z).tsum_eq (fun v => F v.val.val)).symm
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset Q)) rfl (fun z _ => he z)
  exact h.trans (finiteVolumeBBF_sum_fibers_eq_outgoing_tsum pr f hs)

/-- Recover the original normalization after grouping the bulk words by
their retained image. -/
theorem finiteVolumeBBF_liftedWordBulk_sum_eq_periodizedContraction
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (α : Fin n → L) (x : Fin n → Q[Γ]) (pin : Fin n)
    (hF : ∀ z : Fin (q + q) → L × Q[Γ], Summable (fun v : FiniteVolumeBBFWordFiber Γ z α x pin =>
      ‖finiteVolumeBBFLiftedWordBulk a K G v.val.val‖)) :
    jetKernelOneStepDatumNormalization a *
      (∑ z : Fin (q + q) → L × Q[Γ], ∑' v : FiniteVolumeBBFWordFiber Γ z α x pin,
        finiteVolumeBBFLiftedWordBulk a K G v.val.val) =
      ∑' y : {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val := by
  rw [finiteVolumeBBF_sum_wordFibers Γ α x pin _ hF, ← tsum_mul_left]
  simp only [finiteVolumeBBFLiftedWordBulk, Fin.append_left,
    jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, jetKernelOneStepOccurrences]

end TiltedIsing.Impl.RG
