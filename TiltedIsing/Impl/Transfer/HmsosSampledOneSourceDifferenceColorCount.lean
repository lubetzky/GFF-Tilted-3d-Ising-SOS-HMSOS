-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceRows
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedColors
import Mathlib.Tactic

/-! # Counting positive marked difference rows on the sampled chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- Positive row majorant of one masked, jet-rescaled datum, with the
jet powers on the inputs and the fixed source in the outgoing weight. -/
@[expose] noncomputable def sourceRGRescaledColorRowMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (s cΓ : ℝ) {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (U : Fin r → SourceRGRawKernel) (α : Fin d.external → JetLeg)
    (x : Fin d.external → ℤ × ℤ) : ℝ :=
  sourceRGAlternatingMarkedRowMass d.family (sourceRGRescaledPairing g s).value
    (fun i β y => (s : ℂ) ^ jetWordOrder β *
      sourceRGRawMaskedInput d.family d.mask U i β y) (Real.sqrt (cΓ * s)) α x

/-- A fixed color has the full anchored output estimate for its positive
difference envelope. The color restriction is imposed before taking
absolute masses, so the estimate can be summed without a color loss
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.sourceRescaledColorRowMass_of_inputs
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hN : ∀ i, 0 ≤ N i) (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s 0 U N) :
    let B (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        sourceRGRescaledColorRowMass g s cΓ d U u.1 u.2 / (d.external.factorial : ℝ)
    (∀ α x, Summable (jetKernelOneStepKernelMajorant d.family (sourceRGRescaledPairing g s).value
      (fun i β y => (s : ℂ) ^ jetWordOrder β * sourceRGRawMaskedInput d.family d.mask U i β y)
      (Real.sqrt (cΓ * s)) α x)) ∧
    Summable B ∧ (∑' u, B u) ≤
      (1 / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => d.degree v + 2 - d.retained v)) : ℝ) *
         ((cΓ * s) ^ (d.pairs - r) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  intro B
  let K := sourceRGRawMaskedInput d.family d.mask U
  let K' (i : Fin (r + 1)) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) := (s : ℂ) ^ jetWordOrder α * K i α x
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖K' i α (fun j => x j + t)‖ = ‖K' i α x‖ := by
    by_cases hm : d.mask i α
    · simpa [K', K, sourceRGRawMaskedInput, hm, norm_mul] using
        congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·) (hInputs.ordinaryTranslation i hi α x t)
    · simp [K', K, sourceRGRawMaskedInput, hm]
  have hOrd (i : Fin (r + 1)) (hi : i ≠ root) :
      let Y := {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}
      let f (y : Y) := (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖K' i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
      Summable f ∧ ∑' y, f y ≤ N i := by
    intro Y f
    have he : f = fun y : Y => (s ^ 2)⁻¹ *
        ‖(s : ℂ) ^ jetWordOrder (fun j => (y.val j).1) *
          K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖ *
        jetPositionWeight κ s (fun j => (y.val j).2) := by
      funext y
      dsimp only [f, K']
      ring
    rw [he]
    exact hInputs.ordinaryMass i hi
  have hMark :
      let f (y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) :=
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          ‖K' root (fun j => (y j).1) (fun j => (y j).2)‖
      Summable f ∧ ∑' y, f y ≤ N root := by
    intro f
    have he : f = fun y => jetPositionWeight (κ + 0 * Real.sqrt (Real.sqrt 2)) s
        (Fin.cons 0 (fun j => (y j).2)) *
        ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun j => (y j).1) *
          K root (fun j => (y j).1) (fun j => (y j).2)‖) := by
      funext y
      dsimp only [f, K', sourceAnchoredAreaWeight]
      rw [zero_mul, add_zero]
      ring
    rw [he]
    exact hInputs.markedMass
  have h := (sourceRGRescaledMarkedRowMass_of_shellControl (q := d.pairs) (n := d.external)
    G d.family K' root pivot
    hK N hN hOrd hMark)
  have hcap : (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = v}) =
      fun v => d.degree v + 2 - d.retained v := funext d.capacity
  refine ⟨h.1, h.2.1, h.2.2.trans_eq ?_⟩
  have he := congrArg (fun f : Fin (r + 1) → ℕ =>
    Nat.card (JetKernelOneStepAssignedWickTrees f)) hcap
  exact congrArg (fun m : ℕ => (1 / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
    ((m : ℝ) * ((cΓ * s) ^ (d.pairs - r) * (∏ i, N i) * (c₁ * s) ^ r))) he

set_option backward.isDefEq.respectTransparency false in
/-- Count the positive difference majorants over the complete color and
occurrence fibers at fixed retained degrees. The unrestricted mass is
charged once at each child, including the single anchored mark
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledColorRowMass_colorSum_le_of_completeDegreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d e : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d i + 2))
    (U : Fin (r + 1) → SourceRGRawKernel)
    (hU : ∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun j => x j + t)‖ = ‖U i (d i + 2) α x‖) :
    let F i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (U i)
    (∀ i, Summable (F i)) →
    let Sel := JetKernelOneStepSelections (fun i => d i + 2) e
    let datum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
    let B (S : Sel) (c : JetKernelOneStepColorFiber d e S)
        (u : (Fin (datum S c).external → JetLeg) × (Fin (datum S c).external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        sourceRGRescaledColorRowMass g s cΓ (datum S c) U u.1 u.2 /
          ((datum S c).external.factorial : ℝ)
    let q := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
    (∀ S c, Summable (B S c)) ∧
      (∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, ∑' u, B S c u) ≤
        (∏ i, ((d i + 2).choose (e i) : ℝ)) *
          ((1 / ∏ i, ((d i + 2).factorial : ℝ)) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
              ((cΓ * s) ^ (q - r) * (c₁ * s) ^ r))) * ∏ i, ∑' y, F i y := by
  intro F hF Sel datum B q
  let N (S : Sel) (c : JetKernelOneStepColorFiber d e S) i :=
    ∑' z, if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1) then F i z else 0
  let L : ℝ := (1 / ∏ i, ((d i + 2).factorial : ℝ)) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ((cΓ * s) ^ (q - r) * (c₁ * s) ^ r))
  have hs := G.scale_pos
  have hc₁ := G.line_pos
  have hcΓ := G.gram_pos
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hN (S : Sel) (c : JetKernelOneStepColorFiber d e S) i : 0 ≤ N S c i := by
    apply tsum_nonneg
    intro z
    dsimp only [F, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have hdatum (S : Sel) (c : JetKernelOneStepColorFiber d e S) :
      Summable (B S c) ∧ (∑' u, B S c u) ≤ L * ∏ i, N S c i := by
    let z := datum S c
    have hinputs := (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot κ s 0
      U hU hF).1 c
    have h := (z.sourceRescaledColorRowMass_of_inputs G root
      (fun i => Fin.cast (z.length i).symm (pivot i)) U (N S c) (hN S c) hinputs).2
    have ht : (∑ i, (d i + 2)) = z.pairs + z.pairs + z.external := z.total_degree
    have hn : z.external = ∑ i, e i := z.external_eq
    have hq : z.pairs = q := by dsimp only [q]; omega
    change Summable (B S c) ∧ _ at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    have hd : z.degree = d := rfl
    have he : z.retained = e := rfl
    dsimp only [L]
    simp_rw [z.length]
    rw [hd, he, hq]
    ring
  refine ⟨fun S c => (hdatum S c).1, ?_⟩
  change _ ≤ (∏ i, ((d i + 2).choose (e i) : ℝ)) * L * _
  calc
    _ ≤ ∑ S : Sel, ∑ c : JetKernelOneStepColorFiber d e S, L * ∏ i, N S c i :=
      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun c _ => (hdatum S c).2
    _ ≤ ∑ _ : Sel, L * ∏ i, ∑' y, F i y := by
      apply Finset.sum_le_sum
      intro S _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot κ s 0 U hU hF).2 hL
    _ = _ := by
      simp only [Sel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        jetKernelOneStepSelections_card]
      push_cast
      ring

end TiltedIsing.Impl.RG
