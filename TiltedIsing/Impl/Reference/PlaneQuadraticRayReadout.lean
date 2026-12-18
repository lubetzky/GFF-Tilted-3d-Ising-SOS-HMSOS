-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMixedLocalSum
import TiltedIsing.Impl.Reference.PlaneTrimLabel
import Mathlib.Tactic

/-! # Local plane kinetic readout from the quadratic momentum ray -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG

/-- The quadratic projection of the signed plane series identifies the local value and slope
of the canonical kernel. The input is the quadratic symbol along the conserved ray near zero. -/
theorem planeLabelLoc_weighted_hasSum_localize_of_quadraticRay
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (col : I → Fin 2 → Bool × Bool) (dirs : I → Fin 2 → List (Fin 2))
    (U : I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (hneut : ∀ l, PlaneFlavourNeutral D (col l))
    (w : Fin 2) (q : ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) (fun _ => q) i = 0)
    {κ ρ s r R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hR : 0 ≤ R) (hu : momentumNorm (D.A q) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) (fun _ : I => 2) κ ρ s r dirs U < ⊤)
    (hsize : PlaneLabelSizeData D (fun _ : I => 2) dirs U R)
    (c : ℂ) (hc : c ≠ 0) (K : JetKernel D.shell.p)
    (hRay : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      c * planeLabelTerm D (fun _ : I => 2) col dirs U 2 l (jetQuadraticLabels w)
        (fun _ => t • q)) (K.symbol 1 (jetQuadraticLabels w) (fun _ => t • q)))
    {κK ρK sK : ℝ} (hK : K.FiniteAt κK ρK sK)
    (hκK : 0 < κK) (hρK : 0 < ρK) (hsK : 0 < sK) :
    HasSum (fun l => c * planeLabelLoc D (fun _ : I => 2) col dirs U 2 l
      (jetQuadraticLabels w) (fun _ => q))
      ((JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol 1
        (jetQuadraticLabels w) (fun _ => q)) := by
  let α := jetQuadraticLabels w
  let f (t : ℝ) := K.symbol 1 α (fun _ => t • q)
  let a := (q.1 : ℂ) * (K.localReadout sK).slope w 0 +
    (q.2 : ℂ) * (K.localReadout sK).slope w 1
  have hd := K.symbolLine_hasDerivAt_zero 1 α (fun _ => q)
    (fun m => hK.pinned_summable hκK.le hρK hsK 0 (fun i => (α i, m i)))
    (fun m => hK.fourier_moment_summable hκK hρK hsK 0 (fun i => (α i, m i)) (fun _ => q))
  have ha : deriv f 0 = a := hK.quadratic_symbolLine_deriv_eq_slope hκK hρK hsK w q
  have hf : HasDerivAt f a 0 := ha ▸ hd.differentiableAt.hasDerivAt
  have hseries : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      planeLabelTerm D (fun _ : I => 2) col dirs U 2 l α (fun _ => t • q)) (c⁻¹ * f t) := by
    filter_upwards [hRay] with t ht
    apply (ht.mul_left c⁻¹).congr_fun
    intro l
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have h := (planeLabelLoc_hasSum_of_mixed_symbolLine D col dirs U hneut α
    (fun _ => q) hcons hκ hρ hs hr hR (fun _ => hu) hmass hsize (fun t => c⁻¹ * f t)
    (c⁻¹ * a) (hf.const_mul c⁻¹) hseries).mul_left c
  have hread : c * (c⁻¹ * f 0 + c⁻¹ * a) =
      (JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol 1 α (fun _ => q) := by
    rw [← mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
      JetKernel.localize_quadratic_symbol, Fin.sum_univ_two]
    simp only [a, f, zero_smul, JetKernel.localReadout]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsK.ne')]
    simp [jetMomentumCoordinate, α]
    ac_rfl
  rwa [hread] at h

private theorem quadraticLabel_cast
    (D : AdaptedInfraredCutoffData) {n : ℕ} (h : n = 2)
    (col : Fin n → Bool × Bool) (dirs : Fin n → List (Fin 2))
    (U : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) (κ ρ s r R : ℝ)
    (α : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    let col₂ : Fin 2 → Bool × Bool := h ▸ col
    let dirs₂ : Fin 2 → List (Fin 2) := h ▸ dirs
    let U₂ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ := h ▸ U
    (PlaneFlavourNeutral D col₂ ↔ PlaneFlavourNeutral D col) ∧
    (IsFiniteMeasure U₂.variation ↔ IsFiniteMeasure U.variation) ∧
    ((planeSlotConst D * R) ^ (∑ k, (dirs₂ k).length) * U₂.variation.real Set.univ =
      (planeSlotConst D * R) ^ (∑ k, (dirs k).length) * U.variation.real Set.univ) ∧
    (ENNReal.ofReal (ρ^2 * (Real.sqrt s)^2 * s^(ordinaryJetOrder dirs₂ + 0) / s^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U₂.variation =
      ENNReal.ofReal (ρ^n * (Real.sqrt s)^n * s^(ordinaryJetOrder dirs + 0) / s^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation) ∧
    (planeLabelTerm D (fun _ : Unit => 2) (fun _ => col₂) (fun _ => dirs₂) (fun _ => U₂)
        2 () α p = planeLabelTerm D (fun _ : Unit => n) (fun _ => col) (fun _ => dirs)
        (fun _ => U) 2 () α p) ∧
    (planeLabelLoc D (fun _ : Unit => 2) (fun _ => col₂) (fun _ => dirs₂) (fun _ => U₂)
        2 () α p = planeLabelLoc D (fun _ : Unit => n) (fun _ => col) (fun _ => dirs)
        (fun _ => U) 2 () α p) := by
  subst n
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩

/-- The degree-two local sum of a full plane expansion is the quadratic local symbol
of its canonical kernel. The restriction drops other degrees and charged zero rows. -/
theorem planeLabelLoc_weighted_hasSum_localize_of_full_quadraticRay
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hneut : ∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0)
    (w : Fin 2) (q : ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) (fun _ => q) i = 0)
    {κ ρ s r R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hR : 0 ≤ R) (hu : momentumNorm (D.A q) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U < ⊤)
    (hsize : PlaneLabelSizeData D deg dirs U R)
    (c : ℂ) (hc : c ≠ 0) (K : JetKernel D.shell.p)
    (hRay : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      c * planeLabelTerm D deg col dirs U 2 l (jetQuadraticLabels w)
        (fun _ => t • q)) (K.symbol 1 (jetQuadraticLabels w) (fun _ => t • q)))
    {κK ρK sK : ℝ} (hK : K.FiniteAt κK ρK sK)
    (hκK : 0 < κK) (hρK : 0 < ρK) (hsK : 0 < sK) :
    HasSum (fun l => c * planeLabelLoc D deg col dirs U 2 l
      (jetQuadraticLabels w) (fun _ => q))
      ((JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol 1
        (jetQuadraticLabels w) (fun _ => q)) := by
  classical
  let α := jetQuadraticLabels w
  let S : Set I := {l | deg l = 2 ∧ PlaneFlavourNeutral D (col l)}
  let col₂ (l : S) : Fin 2 → Bool × Bool := l.2.1 ▸ col l.1
  let dirs₂ (l : S) : Fin 2 → List (Fin 2) := l.2.1 ▸ dirs l.1
  let U₂ (l : S) : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ := l.2.1 ▸ U l.1
  have hCast (l : S) (p : Fin 2 → ℝ × ℝ) :=
    quadraticLabel_cast D l.2.1 (col l.1) (dirs l.1) (U l.1) κ ρ s r R α p
  letI (l : S) : IsFiniteMeasure (U₂ l).variation := ((hCast l (fun _ => q)).2.1).mpr (hsize.1 l)
  have hNeutral₂ (l : S) : PlaneFlavourNeutral D (col₂ l) := (hCast l (fun _ => q)).1.mpr l.2.2
  have hMass₂ : nativeJetPlaneFamilyMass (m := 0) (fun _ : S => 2) κ ρ s r dirs₂ U₂ < ⊤ := by
    unfold nativeJetPlaneFamilyMass at hmass ⊢
    refine (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
      (f := (Subtype.val : S → I)) Subtype.val_injective _)).trans_lt hmass
    exact ENNReal.tsum_le_tsum fun l => (hCast l (fun _ => q)).2.2.2.1.le
  have hSize₂ : PlaneLabelSizeData D (fun _ : S => 2) dirs₂ U₂ R := by
    refine ⟨fun l => inferInstance, fun N => ?_⟩
    by_cases hN : 2 = N
    · subst N
      have hinj : Function.Injective (Subtype.val : S → I) := Subtype.val_injective
      refine ((hsize.2 2).comp_injective hinj).congr ?_
      intro l
      simpa only [Function.comp_apply, l.2.1, ite_true] using
        ((hCast l (fun _ => q)).2.2.1).symm
    · simp only [hN, ite_false]
      exact summable_zero
  have hSupportTerm (p : Fin 2 → ℝ × ℝ) :
      Function.support (fun l => c * planeLabelTerm D deg col dirs U 2 l α p) ⊆ S := by
    intro l hl
    by_contra hn
    apply hl
    by_cases hd : deg l = 2
    · have hz : U l = 0 := (hneut l).resolve_left (fun h => hn ⟨hd, h⟩)
      simp [planeLabelTerm_of_zero D deg col dirs U 2 l hz]
    · simp [planeLabelTerm, hd]
  have hRay₂ : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      c * planeLabelTerm D (fun _ : S => 2) col₂ dirs₂ U₂ 2 l α (fun _ => t • q))
      (K.symbol 1 α (fun _ => t • q)) := by
    filter_upwards [hRay] with t ht
    exact ((hasSum_subtype_iff_of_support_subset (hSupportTerm (fun _ => t • q))).mpr ht).congr_fun
      (fun l => congrArg (c * ·) ((hCast l (fun _ => t • q)).2.2.2.2.1))
  have hLocal := planeLabelLoc_weighted_hasSum_localize_of_quadraticRay D col₂ dirs₂ U₂ hNeutral₂
    w q hcons hκ hρ hs hr hR hu hMass₂ hSize₂ c hc K hRay₂ hK hκK hρK hsK
  have hSupportLoc :
      Function.support (fun l => c * planeLabelLoc D deg col dirs U 2 l α (fun _ => q)) ⊆ S := by
    intro l hl
    by_contra hn
    apply hl
    by_cases hd : deg l = 2
    · have hz : U l = 0 := (hneut l).resolve_left (fun h => hn ⟨hd, h⟩)
      simp [planeLabelLoc_of_zero D deg col dirs U 2 l hz]
    · simp [planeLabelLoc, hd]
  apply (hasSum_subtype_iff_of_support_subset hSupportLoc).mp
  exact hLocal.congr_fun (fun l => congrArg (c * ·) ((hCast l (fun _ => q)).2.2.2.2.2.symm))

end TiltedIsing.Impl.Reference.Packet7R1
