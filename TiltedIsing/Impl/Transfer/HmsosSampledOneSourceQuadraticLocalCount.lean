-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticLocal
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedCount
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingEngineering
import Mathlib.Tactic

/-! # Counting the centered quadratic local readout at fixed degrees -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- At fixed complete and retained degrees, sum the norms of the signed
zero-momentum readouts after taking the position sum in each datum.
The centered displacement reserve is charged only to the marked child,
and the finite color sum retains the ordinary complete-degree masses
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawCenteredQuadraticLocal_retained_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ C b R L : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (hC : 0 ≤ C) (hb : 0 < b) (hR : 0 ≤ R) (hL : 1 ≤ L) (hRL : R ≤ L * s)
    (hD : G.HasDisplacementBound R)
    {r : ℕ} (d e : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (hd : d root = 0) (he : ∑ i, e i = 2) (V : SourceRGRawKernel) (ρ : ℝ)
    (i : SourceRGRawSourceIndex) (hi : jetWordOrder i.2.1 = 0) (ζ : ℂ) (label : Fin 2 → Fin 4) :
    let U := Function.update (fun _ => V) root (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    let F v := sourceRGChildMassTerm (v = root) (0 : Fin (d v + 2)) κ s b (U v)
    (∀ v, v ≠ root → ∀ α x t, ‖U v (d v + 2) α (fun l => x l + t)‖ = ‖U v (d v + 2) α x‖) →
    (∀ v, Summable (F v)) →
    let Sel := JetKernelOneStepSelections (fun v => d v + 2) e
    let datum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
    let pivot (S : Sel) (c : JetKernelOneStepColorFiber d e S)
        (v : Fin (r + 1)) : Fin ((datum S c).family.words v).length :=
      Fin.cast ((datum S c).length v).symm 0
    (∀ (S : Sel) (c : JetKernelOneStepColorFiber d e S),
      let a := (datum S c).family
      let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
      let Y v := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) // (y (pivot S c v)).2 = 0}
      ∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
        let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
          (jetKernelOneStepParentEndpoints a h root (pivot S c) y v t) black u
        Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let row (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
      let z := datum S c
      let order : Fin 2 ≃ Fin (z.family.words root).length :=
        finCongr ((by rw [hd, zero_add] : d root + 2 = 2).symm.trans (z.length root).symm)
      let word := sourceRGRawPhysicalBilinearWord z root order U
      jetKernelOneStepAlternatingContraction (q := z.pairs) (n := z.external) z.family g.value
        (Function.update (sourceRGRawMaskedInput z.family z.mask U) root word)
        (fun l => (label (Fin.cast (z.external_eq.trans he) l), JetMultiIndex.zero))
    (∀ S c, Summable (row S c)) ∧
    (∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S,
        ‖((r + 1).factorial : ℂ)⁻¹ * (ζ⁻¹ * ∑' x, row S c x)‖) ≤
      (4 * ‖ζ⁻¹‖ / ((r + 1).factorial : ℝ)) *
        ((∏ v, ((d v + 2).choose (e v) : ℝ)) *
          sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b * ∏ v, ∑' y, F v y) := by
  intro U F htrans hF Sel datum pivot hrow row
  let N (S : Sel) (c : JetKernelOneStepColorFiber d e S) v :=
    ∑' y, if jetKernelOneStepWordColorMask (c.val v) (fun l => (y l).1) then F v y else 0
  let B (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
     s ^ 2 * sourceRGLocalizedDatumBound (datum S c) s L c₁ cΓ C b (N S c)
  have hN (S : Sel) (c : JetKernelOneStepColorFiber d e S) v : 0 ≤ N S c v := by
    apply tsum_nonneg
    intro y
    dsimp only [F, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have hB (S : Sel) (c : JetKernelOneStepColorFiber d e S) : 0 ≤ B S c := by
    have hprod : 0 ≤ ∏ v, N S c v := Finset.prod_nonneg fun v _ => hN S c v
    have hmax : 0 ≤ max C c₁ := hC.trans (le_max_left _ _)
    unfold B sourceRGLocalizedDatumBound
    rw [renormalizedExternalExtractionCost_eq_one]
    positivity [G.scale_pos, G.gram_pos]
  have hterm (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
      Summable (row S c) ∧ ‖∑' x, row S c x‖ ≤ 4 * B S c := by
    let z := datum S c
    have hn : z.external = 2 := z.external_eq.trans he
    let order : Fin 2 ≃ Fin (z.family.words root).length :=
      finCongr ((by rw [hd, zero_add] : d root + 2 = 2).symm.trans (z.length root).symm)
    have hinput : CoefficientRgCenteredColorInputs z root (pivot S c) κ s b U (N S c) :=
      (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root (fun _ => 0) κ s b U htrans hF).1 c
    have h := sourceRGRawCenteredQuadraticLocal_le_of_rows G hs₁ hC hb hR
      (zero_le_one.trans hL) hRL hD z root order (pivot S c) V ρ i hi (N S c)
      (label ∘ Fin.cast hn) hinput (hrow S c)
    have hf : (z.external.factorial : ℝ) = 2 := by rw [hn]; norm_num [Nat.factorial]
    refine ⟨h.1, ?_⟩
    have h' : ‖∑' x, row S c x‖ / (z.external.factorial : ℝ) ≤ 2 * B S c := h.2
    rw [hf, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h'
    exact h'.trans_eq (by ring)
  refine ⟨fun S c => (hterm S c).1, ?_⟩
  let a := 4 * ‖ζ⁻¹‖ / ((r + 1).factorial : ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  calc
    _ ≤ ∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S,
        a * (L ^ (2 * (datum S c).external) * B S c) := by
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun c _ => ?_
      simp only [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : 0 ≤ (((r + 1).factorial : ℝ)⁻¹ * ‖ζ‖⁻¹) := by positivity
      calc
        _ ≤ (((r + 1).factorial : ℝ)⁻¹ * ‖ζ‖⁻¹) * (4 * B S c) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm S c).2 hfac
        _ = a * B S c := by dsimp only [a]; rw [norm_inv, div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (hB S c) (one_le_pow₀ hL)) ha
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sourceRGLocalizedDegreeSum_le_of_completeDegreeMass d e root (fun _ => 0) κ
          G.scale_pos.le (zero_le_one.trans hL) G.line_pos.le G.gram_pos.le U htrans hF) ha

/-- The two retained external legs put every centered zero-momentum
majorant into the same dimensionless counted branching bound. The
factor of the shell scale stays with the marked mass, as in the
outgoing remainder series (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawCenteredQuadraticLocal_selectionSum_le
    {r : ℕ} (d : Fin (r + 1) → ℕ) (E : Finset (Fin (r + 1) → ℕ))
    (q : (Fin (r + 1) → ℕ) → ℕ)
    (hE : ∀ e ∈ E, (∀ i, e i ≤ d i + 2) ∧ (∑ i, e i) = 2 ∧
      (∑ i, (d i + 2)) = 2 * q e + 2 ∧ r ≤ q e)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i)
    {ρ s L c₁ cΓ C b : ℝ} (ζ : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hL : 0 ≤ L) (hcΓ : 0 < cΓ) (hc₁ : 0 ≤ c₁) :
    let A i := (ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * M i
    (∑ e ∈ E, (4 * ‖ζ⁻¹‖ / ((r + 1).factorial : ℝ)) *
      ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
        sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b * ∏ i, M i)) ≤
      (2 * L ^ 4 * (4 * L + 2) / ρ ^ 2) * (s * (2 / b ^ 2)) *
        (jetKernelOneStepCountedBranching (fun i => d i + 2)
          ((ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (max C c₁ / cΓ) *
          ∏ i, A i) := by
  intro A
  let Cmoment := 4 * L ^ 4 / ρ ^ 2
  have hmoment : 0 ≤ Cmoment := by dsimp only [Cmoment]; positivity
  have hbound := sourceRGBilinearOutgoing_selectionSum_le d E (fun _ => 1) q
    (fun e he => by simpa using hE e he) M hM (b := b) (C := C) (Cmoment := Cmoment)
    ζ hρ hρ.le hs hL hcΓ hc₁ hmoment
  dsimp only at hbound
  refine (le_of_eq (Finset.sum_congr rfl (fun e he => ?_))).trans (hbound.trans_eq ?_)
  · have he₂ := (hE e he).2.1
    let f := sourceRGBilinearOutgoingSelectionFactor d e s L c₁ cΓ C b
    have hf : sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b = L ^ 4 * s ^ 2 * f := by
      simp only [sourceRGLocalizedSelectionFactor, f, sourceRGBilinearOutgoingSelectionFactor,
        he₂, show (2 : ℕ) * 2 = 4 by rfl]
      rw [mul_div_assoc]
    have hcoeff : (4 * ‖ζ⁻¹‖ / ((r + 1).factorial : ℝ)) * (L ^ 4 * s ^ 2) =
        Cmoment * (s / 2) * (4 * (ρ * Real.sqrt (s / 2)) ^ 2 * ‖ζ⁻¹‖) *
          ((r + 1).factorial : ℝ)⁻¹ := by
      dsimp only [Cmoment]
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ s / 2)]
      field_simp [hρ.ne'] <;> ring
    simp only [Nat.mul_one, pow_one]
    rw [hf, ← hcoeff]
    ring
  · dsimp only [Cmoment, A]
    ring

end TiltedIsing.Impl.RG
