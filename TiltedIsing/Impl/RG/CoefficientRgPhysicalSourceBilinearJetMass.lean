-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearJetCorrection
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetDatum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorMass
import Mathlib.Tactic

/-! # The bilinear jet correction in the source-anchored shell norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The physical jet correction can replace the marked input in the
rescaled Wick bound. It uses the actual source-anchored mass of the
masked marked word, with exactly the existing scale weights on the
derivative labels (eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawBilinearJetCorrection_anchoredMass_le_of_summable
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel) {κ s : ℝ} (hκ : 0 ≤ κ) :
    let n := (d.family.words root).length
    let K (z : Fin n → JetLeg × (ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 (fun t => (z t).2) *
        (s ^ jetWordOrder (fun t => (z t).1) *
          ‖sourceRGRawMaskedInput d.family d.mask U root
            (fun t => (z t).1) (fun t => (z t).2)‖)
    let J (z : Fin n → JetLeg × (ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 (fun t => (z t).2) *
        (s ^ jetWordOrder (fun t => (z t).1) *
          ‖sourceRGRawBilinearJetCorrection d root order U
            (fun t => (z t).1) (fun t => (z t).2)‖)
    0 ≤ s → Summable K → Summable J ∧ ∑' z, J z ≤ ∑' z, K z := by
  intro n K J hs hK
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg)
    (fun _ => ℤ × ℤ)).symm
  let w (x : Fin n → ℤ × ℤ) := jetPositionWeight κ s (Fin.cons 0 x)
  have hw (x) : 1 ≤ w x := by
    unfold w jetPositionWeight
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hw0 : w 0 = 1 := by
    have hz : (Fin.cons (0 : ℤ × ℤ) (fun _ : Fin n => 0) : Fin (n + 1) → ℤ × ℤ) = 0 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change jetPositionWeight κ s (Fin.cons 0 (fun _ : Fin n => 0)) = 1
    simp [hz, jetPositionWeight, jetPositionDiameter, rgIntegerDisplacement]
  let v (a : Fin n → JetLeg) := (((s ^ 2)⁻¹ : ℝ) : ℂ) * (s : ℂ) ^ jetWordOrder a
  have hnorm (a : Fin n → JetLeg) (x : ℂ) :
      ‖v a * x‖ = (s ^ 2)⁻¹ * (s ^ jetWordOrder a * ‖x‖) := by
    rw [show v a * x = (((s ^ 2)⁻¹ : ℝ) : ℂ) * ((s : ℂ) ^ jetWordOrder a * x) by
      unfold v
      rw [mul_assoc]]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  have hterm (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (k : ℂ) :
      ‖v a * k‖ * w x =
        sourceAnchoredAreaWeight κ s 0 x * (s ^ jetWordOrder a * ‖k‖) := by
    rw [hnorm]
    unfold w sourceAnchoredAreaWeight
    ring
  have hKs : Summable (K ∘ e) := e.summable_iff.mpr hK
  obtain ⟨hJs, hle⟩ :=
    sourceRGRawBilinearJetCorrection_jointMass_le_of_summable d root order U w hw hw0 v
      (hKs.congr (fun z => (hterm z.1 z.2 _).symm))
  have hJ' : Summable (J ∘ e) := hJs.congr (fun z => hterm z.1 z.2 _)
  refine ⟨e.summable_iff.mp hJ', ?_⟩
  rw [← e.tsum_eq J, ← e.tsum_eq K]
  simp only [hterm] at hle
  exact hle

set_option backward.isDefEq.respectTransparency false in
/-- The positive-order correction at the source obeys the actual rescaled
Gram and tree-line estimate. The marked child keeps its original norm
budget, and every ordinary child keeps its own factor in the majorant
(eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearJetCorrection_jetTotal_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ b : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 ≤ b)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hN : ∀ i, 0 ≤ N i) (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let J := Function.update U root (sourceRGRawSector
      (sourceRGRawBilinearJetCorrection d root order U))
    let mass (z : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 z.2 *
        (s ^ jetWordOrder z.1 * ‖sourceRGRawColorContraction g (r + 1) d J
          d.external z.1 z.2‖) / (d.external.factorial : ℝ)
    Summable mass ∧ (∑' z, mass z) ≤
      (1 / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((Real.sqrt (cΓ * s)) ^ (2 * (d.pairs - r)) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  intro a J mass
  let K := sourceRGRawMaskedInput a d.mask J
  let L := sourceRGRawMaskedInput a d.mask U
  have hs := G.scale_pos.le
  have hord (i : Fin (r + 1)) (hi : i ≠ root) : K i = L i := by
    funext α x
    simp only [K, L, sourceRGRawMaskedInput, J, Function.update_of_ne hi]
  have hroot : K root = sourceRGRawBilinearJetCorrection d root order U := by
    funext α x
    by_cases hm : d.mask root α
    · simp only [K, J, sourceRGRawMaskedInput, Function.update_self, ite_eq_left hm]
      change sourceRGRawSector (n := (d.family.words root).length)
        (sourceRGRawBilinearJetCorrection d root order U) (d.family.words root).length α x = _
      rw [sourceRGRawSector, dite_eq_left rfl]
    · simp [K, J, sourceRGRawMaskedInput, sourceRGRawBilinearJetCorrection, hm]
  let M (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 (fun t => (z t).2) *
      (s ^ jetWordOrder (fun t => (z t).1) *
        ‖L root (fun t => (z t).1) (fun t => (z t).2)‖)
  let M' (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun t => (z t).2)) *
      ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun t => (z t).1) *
        L root (fun t => (z t).1) (fun t => (z t).2)‖)
  have hCmp z : M z ≤ M' z := by
    let x : Fin ((a.words root).length + 1) → ℤ × ℤ := Fin.cons 0 (fun t => (z t).2)
    have hw : jetPositionWeight κ s x ≤
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hb (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
    unfold M M' sourceAnchoredAreaWeight
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    rw [mul_assoc, mul_left_comm ((s ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hM' : Summable M' ∧ (∑' z, M' z) ≤ N root := hInputs.markedMass
  have hM : Summable M := .of_nonneg_of_le (fun z => by
    unfold M sourceAnchoredAreaWeight jetPositionWeight
    positivity) hCmp hM'.1
  have hMark := sourceRGRawBilinearJetCorrection_anchoredMass_le_of_summable
    d root order U G.kappa_nonneg hs hM
  have h := sourceRGAlternatingDatum_sourceAnchored_jetTotal_le_of_shellControl
    (q := d.pairs) (n := d.external) G a
    (fun i => (d.length i).symm ▸ d.even i) K root pivot
    (fun i hi α x t => by
      rw [hord i hi]
      by_cases hm : d.mask i α
      · simpa [L, sourceRGRawMaskedInput, hm] using hInputs.ordinaryTranslation i hi α x t
      · simp [L, sourceRGRawMaskedInput, hm])
    N hN (fun i hi => by
      rw [hord i hi]
      have hOrd := hInputs.ordinaryMass i hi
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at hOrd
      simpa only [mul_assoc, mul_left_comm (jetPositionWeight κ s _),
        mul_comm _ (jetPositionWeight κ s _)] using hOrd)
    (by
      rw [hroot]
      exact ⟨hMark.1, hMark.2.trans ((hM.tsum_le_tsum hCmp hM'.1).trans hM'.2)⟩)
  have he (z : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :
      sourceRGRawColorContraction g (r + 1) d J d.external z.1 z.2 =
        jetKernelOneStepAlternatingContraction a g.value K z.1 z.2 := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction a g.value K) d.external z.1 z.2 = _
    rw [sourceRGRawSector, dite_eq_left rfl]
  simpa only [mass, he] using h

end TiltedIsing.Impl.RG
