-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRetainedContractionPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementSupport
import Mathlib.Tactic

/-! # Finite spatial transfer for the actual shell probes

An occupied family carries its own restored coefficient measures,
fermion placement and source labels. Contracted slots use the actual
normalized band covariance on the common carrier. Surviving slots use
the specified exterior labels and retain their lifted coordinates.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- Fourier pairing transfers a finite sum of compatible shell
placements to connected cumulants of their separately tested incoming
words. The upper-band measures already include their restoration,
and the output slots keep those representatives on the same cell. -/
theorem referenceUV_torusShellPlacements_pair_fourier_of_integrable
    {A : Type*} {r q d : ℕ} (s : Finset A) (b : A → ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL M)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ l, Measurable (φ l))
    (hb : ∀ l x, ‖φ l x‖ ≤ 1)
    (r' q' f' : ∀ a, Fin (b a) → ℕ) [∀ a i, Nonempty (Fin (r' a i+q' a i))]
    (χ' : ∀ a i, Fin (q' a i) → Bool) (β : ∀ a i, Fin (f' a i) → Bool × Bool)
    (j : ∀ a i, Fin (f' a i) ⊕ Fin (q' a i))
    (κ : ∀ a i, Fin (f' a i) → Option (Fin u.card))
    (e : ∀ a, Fin u.card ≃ Σ i, ↥(referenceUV_placedSlots (κ a) i))
    (t : ∀ a, Fin q ≃ Σ i, Fin (q' a i))
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let μ := fun a i => referenceUV_torusRestoredCoefficient (r := r' a i)
      L hL v (χ' a i) (β a i) M k n (j a i)
    let read := (monomialBasis d).coord u
    let C := -referenceUV_bandCovariance L hL h k M
    let E := fun l => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl l)
    let ψ := fun l x => Complex.exp
      (referenceDensityTorusRawFourierPhase L (p l).val (if (α l).2 then x else -x))
    let W := fun a i (x : (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      ExteriorAlgebra.ιMulti ℂ (f' a i) (fun l => (κ a i l).elim
        (referenceUV_positionFieldVector L hL M (β a i l).1 (β a i l).2 (x (.inl l)), 0)
        (fun a => (0, E a)))
    let w := fun a => (∏ i, ((r' a i).factorial : ℝ) * ((q' a i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    let keep := fun a => referenceUV_torusRetainedSlots (referenceUV_placedSlots (κ a)) (e a) (t a)
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ l, ψ l (y (.inl l))) * ∏ l, φ l (y (.inr l))
    let F := fun a i (x : (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      (∏ l : ↥(referenceUV_placedSlots (κ a) i), ψ ((e a).symm ⟨i,l⟩) (x (.inl l.val))) *
        ∏ l : Fin (q' a i), φ ((t a).symm ⟨i,l⟩) (x (.inr l))
    let τ := fun a => referenceUV_coefficientProduct (μ a)
    let D := fun a x => read (gaussianCovarianceJointCumulant C (fun i => W a i (x i)))
    (∀ a ∈ s, ∀ i l, (μ a i).Integrable (fun x => F a i x • basis.coord l (W a i x))) →
    (∀ a ∈ s, (τ a).Integrable (D a)) →
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ a ∈ s, w a •
      ((τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)).map (keep a)]) =
      ∑ a ∈ s, (w a : ℂ) * read (gaussianCovarianceJointCumulant C (fun i =>
        ∑ l, (∫ᵛ x, F a i x • basis.coord l (W a i x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ a i]) • basis l)) := by
  classical
  intro μ read C E ψ W w keep g F τ D hW hD
  have hψ (l) : Measurable (ψ l) := by
    have hc : Continuous (fun x => referenceDensityTorusRawFourierPhase L (p l).val x) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    have h : Continuous (fun x : ℝ × ℝ => if (α l).2 then x else -x) := by
      split_ifs
      · exact continuous_id
      · exact continuous_neg
    exact (Complex.continuous_exp.comp (hc.comp h)).measurable
  have hbψ (l x) : ‖ψ l x‖ ≤ 1 := by
    simp [ψ, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
  exact referenceUV_torusRetainedContractions_pair_of_integrable s w b r' q' f' L hL M k n
    v hv χ' β j (fun a => referenceUV_placedSlots (κ a)) e t C W
    (fun _ => read) basis ψ φ hψ hφ hbψ hb hW hD

end TiltedIsing.Impl.RG
