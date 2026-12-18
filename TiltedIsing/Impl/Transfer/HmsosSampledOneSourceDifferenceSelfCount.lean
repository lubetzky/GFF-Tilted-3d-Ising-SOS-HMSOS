-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceColorCount
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfSeries
import Mathlib.Tactic

/-! # Absolute one-input difference sums at the next scale -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The full half-scale positive mass of the contracted self term. The
carry is outside this series. The outgoing jet powers are included in
the rescaled entries of the marked Wick row
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRescaledSelfDifferenceWeight
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ ρ s cΓ : ℝ)
    (ζ : ℂ) (U : SourceRGRawKernel) (z : JetKernelOneStepCanonicalSelfIndex)
    (α : Fin z.datum.external → JetLeg) (x : Fin z.datum.external → ℤ × ℤ) : ℝ :=
  let n := z.datum.external
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  4 * (a * (ρ * Real.sqrt s)) ^ n *
    (sourceAnchoredAreaWeight κ s 0 x *
      sourceRGRescaledColorRowMass g s cΓ z.datum (fun _ => U) α x / (n.factorial : ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- Summing the absolute one-input difference rows requires only the
marked child's total anchored mass in the input norm. The color and
retention sums use the ordinary self-contraction degree reserve
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledSelfDifferenceWeight_summable_of_degreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (U : SourceRGRawKernel) :
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    let F (f : ℕ) := sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 U
    let D (f : ℕ) := ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      ∑' y, F f y
    let X (z : JetKernelOneStepCanonicalSelfIndex) :=
      (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)
    let T (z : JetKernelOneStepCanonicalSelfIndex) (u : X z) :=
      sourceRGRescaledSelfDifferenceWeight g κ ρ s cΓ ζ U z u.1 u.2
    a + τ ≤ 4 / 5 → (∀ f, Summable (F f)) → Summable D →
    Summable (fun z : Σ z, X z => T z.1 z.2) ∧
      (∑' z : Σ z, X z, T z.1 z.2) ≤ 4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, D f := by
  intro a τ F D X T hreserve hF hD
  let N (z : JetKernelOneStepCanonicalSelfIndex) :=
    ∑' y, if jetKernelOneStepWordColorMask (z.2.2.2.val 0) (fun t => (y t).1)
      then F z.1 y else 0
  have hF₀ (f : ℕ) (y : Fin (f + 2) → JetLeg × (ℤ × ℤ)) : 0 ≤ F f y := by
    simp only [F, sourceRGChildMassTerm, ite_true, jetPositionWeight]
    positivity
  have hN z : 0 ≤ N z := tsum_nonneg fun y => by split <;> simp [hF₀]
  have hall (f : ℕ) (i : Fin 1) :
      Summable (sourceRGChildMassTerm (i = 0) (0 : Fin (f + 2)) κ s 0 U) := by
    rw [Fin.eq_zero i]
    simpa only [F, eq_self_iff_true] using hF f
  have hpoint (z : JetKernelOneStepCanonicalSelfIndex) :
      Summable (T z) ∧ (∑' u, T z u) ≤
        4 * (a * (ρ * Real.sqrt s)) ^ z.datum.external *
          ((cΓ * s) ^ z.datum.pairs * N z / ((z.1 + 2).factorial : ℝ)) := by
    rcases z with ⟨f, c, S, b⟩
    let z : JetKernelOneStepCanonicalSelfIndex := ⟨f, c, S, b⟩
    have hi := (sourceRGCenteredColorInputs_of_completeDegreeMass
      (fun _ : Fin 1 => f) (fun _ => f - c.val) S 0 (fun _ => 0)
      κ s 0 (fun _ => U) (fun i hi => (hi (Fin.eq_zero i)).elim) (hall f)).1 b
    have hInputs : CoefficientRgCenteredColorInputs z.datum 0
        (fun i => Fin.cast (z.datum.length i).symm 0) κ s 0 (fun _ => U) (fun _ => N z) := by
      refine ⟨fun i hn => (hn (Fin.eq_zero i)).elim, fun i hn => (hn (Fin.eq_zero i)).elim, ?_⟩
      simpa only [z, N, F, JetKernelOneStepCanonicalSelfIndex.datum, eq_self_iff_true] using hi.markedMass
    have hh := (z.datum.sourceRescaledColorRowMass_of_inputs G 0
      (fun i => Fin.cast (z.datum.length i).symm 0) (fun _ => U)
      (fun _ => N z) (fun _ => hN z) hInputs).2
    let C := 4 * (a * (ρ * Real.sqrt s)) ^ z.datum.external
    have hC : 0 ≤ C := by dsimp only [C, a]; positivity
    have he : (fun u : X z => T z u) = fun u : X z => C *
        (sourceAnchoredAreaWeight κ s 0 u.2 *
          sourceRGRescaledColorRowMass g s cΓ z.datum (fun _ => U) u.1 u.2 /
          (z.datum.external.factorial : ℝ)) := rfl
    change Summable (T z) ∧ _
    rw [he, tsum_mul_left]
    refine ⟨hh.1.mul_left C, mul_le_mul_of_nonneg_left (hh.2.trans ?_) hC⟩
    have hcount : (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => z.datum.degree v + 2 - z.datum.retained v)) : ℝ) ≤ 1 := by
      exact_mod_cast jetKernelOneStep_single_assignment_count _
    have hw : (z.datum.family.words 0).length = z.1 + 2 := z.datum.length 0
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, pow_zero, Nat.sub_zero, mul_one, hw]
    calc
      _ = ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => z.datum.degree v + 2 - z.datum.retained v)) : ℝ) *
          ((cΓ * s) ^ z.datum.pairs * N z)) / ((z.1 + 2).factorial : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_of_le_one_left
          (mul_nonneg (pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _) (hN z)) hcount)
        (by positivity)
  let H (z : JetKernelOneStepCanonicalSelfIndex) := ∑' u, T z u
  have hT (z : JetKernelOneStepCanonicalSelfIndex) (u : X z) : 0 ≤ T z u := by
    unfold T sourceRGRescaledSelfDifferenceWeight sourceRGRescaledColorRowMass
      sourceRGAlternatingMarkedRowMass sourceAnchoredAreaWeight jetPositionWeight
      jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
    positivity
  have hH z : 0 ≤ H z := tsum_nonneg (hT z)
  have hterm (z : JetKernelOneStepCanonicalSelfIndex) :
      H z ≤ (4 / s) * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
        (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z) := by
    have hdeg := z.datum.total_degree
    have hn := z.datum.external_eq
    simp only [Fin.sum_univ_one] at hdeg hn
    change z.1 + 2 = _ at hdeg
    change z.datum.external = z.1 - z.2.1.val at hn
    apply (hpoint z).2.trans_eq
    rw [show 4 * (a * (ρ * Real.sqrt s)) ^ z.datum.external *
        ((cΓ * s) ^ z.datum.pairs * N z / ((z.1 + 2).factorial : ℝ)) =
      4 * (((a * (ρ * Real.sqrt s)) ^ z.datum.external * (cΓ * s) ^ z.datum.pairs) *
        N z / ((z.1 + 2).factorial : ℝ)) by ring,
      sourceRGSelf_legFactor G.scale_pos hρ G.gram_pos.le a hn hdeg
        (by have := Finset.mem_range.mp z.2.1.property; omega)]
    dsimp only [τ]
    field_simp [G.scale_pos.ne']
    <;> ring
  have hDs : Summable (fun f => s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      ∑' y, F f y) := by
    simpa only [D, mul_assoc] using hD.mul_left s
  obtain ⟨hS, hsum⟩ := sourceRGSelf_sum_of_degreeMass G.scale_pos hρ.le (Real.sqrt_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) hρ.le) (div_nonneg (by norm_num) G.scale_pos.le)
    hreserve U H hH hF hDs hterm
  have hAll := (summable_sigma_of_nonneg (fun z : Σ z, X z => hT z.1 z.2)).mpr
    ⟨fun z => (hpoint z).1, hS⟩
  refine ⟨hAll, ?_⟩
  rw [hAll.tsum_sigma' (fun z => (hpoint z).1)]
  refine hsum.trans_eq ?_
  have hscale (f : ℕ) : s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      (∑' y, F f y) = s * D f := mul_assoc _ _ _
  change (4 / s * jetKernelOneStepSelfConstant * τ ^ 2) *
    (∑' f, s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) * ∑' y, F f y) = _
  simp_rw [hscale]
  rw [tsum_mul_left]
  field_simp [G.scale_pos.ne']
  <;> ring

end TiltedIsing.Impl.RG
