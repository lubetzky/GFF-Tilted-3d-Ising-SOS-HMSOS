-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHalfScaleCumulant
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedRepresentative
import Mathlib.Tactic

/-! # Physical half-scale bound when both marked legs are contracted -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- If both marked slots are contracted, the centered representative agrees
pointwise with the prescribed ordered physical contraction after restoring
its normalization. Hence the representative's half-scale estimate controls
the actual alternated contraction (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedBilinear_contractedHalfScale_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b ρ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hC : 0 ≤ C) (hb : 0 < b) (hρ : 0 ≤ ρ)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (order : Fin 2 ≃ Fin (d.family.words root).length) (i l : Fin d.pairs)
    (hf : (d.family.words root).get (order 0) = sourceBlackBlock d.pairs d.external i)
    (hl : (d.family.words root).get (order 1) = sourceWhiteBlock d.pairs d.external l)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let q := d.pairs
    let n := d.external
    let _Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let bound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    let F := jetKernelOneStepNormalizedContraction a g.value
      (sourceRGRawLocalizedBilinearInput d root order U)
    let raw (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
      ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepAlternating F α x
    let out (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
      (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
        (s / 2) ^ jetWordOrder u.1 *
        ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
    Summable out ∧
      (∑' u, out u) ≤ (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
        (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
        (bound * N root) := by
  classical
  intro a q n Z H Y g' hrow count bound F raw out
  obtain ⟨W, hMass, hTest⟩ := d.contractedBilinear_halfScaleCumulant_of_rows
    S hC hb hρ hR hL hRL hD root pivot (order 0) (order 1) i l hf hl
    (sourceRGOrderedMarkedChildren d root order U) N ζ
    (hInputs.orderedMarkedChildren order) hrow
  let c := jetKernelOneStepDatumNormalization (q := q) (n := n) a
  have hFW (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      F α x = c * (s : ℂ) ^ 2 * W α x := by
    let test (y : Fin n → ℤ × ℤ) : ℂ := if y = x then 1 else 0
    have ht (y) : ‖test y‖ ≤ (1 : ℝ) := by by_cases hy : y = x <;> simp [test, hy]
    have hW := hTest α test zero_le_one ht
    have h := d.localizedBilinear_retainedTest_eq_representative_of_hasSum
      g S hs₁ hb.le root order pivot U hInputs α test ht (W α)
    simp only [hf, hl, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite,
      Option.elim_some, Pi.zero_apply] at h
    have heq := h hW
    simpa [F, c, test, mul_ite] using heq
  have hAlt (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      jetKernelOneStepAlternating F α x =
        ((s ^ 2 : ℝ) : ℂ) * (c * jetKernelOneStepAlternating W α x) := by
    unfold jetKernelOneStepAlternating
    simp only [hFW]
    rw [Complex.ofReal_pow]
    simp_rw [mul_left_comm _ (c * (s : ℂ) ^ 2)]
    rw [← Finset.mul_sum]
    let f : ℂ := (n.factorial : ℂ)⁻¹
    let total : ℂ := ∑ π : Equiv.Perm (Fin n),
      (Equiv.Perm.sign π : ℂ) * W (α ∘ π) (x ∘ π)
    change f * ((c * (s : ℂ) ^ 2) * total) = (s : ℂ) ^ 2 * (c * (f * total))
    ac_rfl
  let cR : ℝ := ((r + 1).factorial : ℝ)⁻¹ * (n.factorial : ℝ) /
    (∏ v, ((a.words v).length.factorial : ℝ))
  have heq : raw = fun α x =>
      ((s ^ 2 : ℝ) : ℂ) * ((cR : ℂ) * jetKernelOneStepAlternating W α x) := by
    funext α x
    rw [show raw α x = ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepAlternating F α x from rfl, hAlt]
    simp only [cR, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_prod, c, jetKernelOneStepDatumNormalization,
      div_eq_mul_inv]
    ac_rfl
  simpa only [out, heq] using hMass

end TiltedIsing.Impl.RG
