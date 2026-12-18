-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickAlternatedForm
public import TiltedIsing.Impl.RG.JetKernelTreePhysicalJoint
import Mathlib.Tactic

/-!
# The complete pinned mass in physical jet coordinates

The spatial sum uses unit Gram rows and scale-rescaled jets.
A fixed datum has finitely many labels and tree histories, so restoring
the physical factors preserves the positive summability needed by
the signed full form.
-/

public section
open Classical
open scoped BigOperators ENNReal InnerProductSpace
namespace TiltedIsing.Impl.RG

private theorem history_norm_le_scaled {k q : ℕ} (h : ContractionHistory q k)
    (C D : Matrix (Fin q) (Fin q) ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hCD : ∀ i j, ‖C i j‖ ≤ b * ‖D i j‖) :
    ‖contractionCovarianceProduct C h‖ ≤ b ^ k * ‖contractionCovarianceProduct D h‖ := by
  induction k generalizing q with
  | zero => simp [contractionCovarianceProduct]
  | succ k ih =>
    cases q with
    | zero => exact nomatch h
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionCovarianceProduct, norm_mul]
      calc
        _ ≤ (b * ‖D i j‖) *
            (b ^ k * ‖contractionCovarianceProduct (D.submatrix i.succAbove j.succAbove) h‖) :=
          mul_le_mul (hCD i j) (ih h _ _ (fun u v => hCD (i.succAbove u) (j.succAbove v)))
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring

private theorem wickMajorant_le_scaled {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C D : Matrix (Fin q) (Fin q) ℂ) (R b : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hCD : ∀ i j, ‖C i j‖ ≤ b * ‖D i j‖) :
    let B := ∑ S ∈ wickSpanningTrees (V := Fin s),
      b ^ S.toList.length * R ^ (2 * (q - S.toList.length))
    jetKernelOneStepWickMajorant a C R ≤ B * jetKernelOneStepWickMajorant a D 1 := by
  let W (S : Finset (ForestPair (Fin s))) := b ^ S.toList.length * R ^ (2 * (q - S.toList.length))
  let B := ∑ S ∈ wickSpanningTrees (V := Fin s), W S
  change _ ≤ B * _
  unfold jetKernelOneStepWickMajorant
  simp only [one_pow, mul_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  apply Finset.sum_le_sum
  intro c _
  have hW : W S ≤ B := Finset.single_le_sum (f := W) (fun _ _ => by dsimp [W]; positivity) hS
  calc
    _ ≤ (b ^ S.toList.length * ‖contractionCovarianceProduct D c‖) *
        R ^ (2 * (q - S.toList.length)) :=
      mul_le_mul_of_nonneg_right (history_norm_le_scaled c C D b hb hCD) (pow_nonneg hR _)
    _ = W S * ‖contractionCovarianceProduct D c‖ := by dsimp [W]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)

/-- The actual positive table on physical slots is summable when the
underlying inputs have finite jet norm and the shell satisfies G1–G2.
The scale-rescaled table is its dominating summable table
after multiplying by a finite constant for the fixed datum. -/
theorem jetWickPhysical_pinned_majorant_summable
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (g : JetKernelOneStepPairingData p) (A B : JetLeg × (ℤ × ℤ) → E)
    (κ ρ s c₁ cΓ R : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hR : 0 ≤ R)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
    Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask K) R (fun _ _ => 1) v.val) := by
  dsimp only
  let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
  let X := {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
    (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0}
  let G := jetKernelOneStepUnitPairing s cΓ g.value
  let K' i := (K i).rescaleJets s
  let U := jetKernelOneStepMaskedInput d.family d.mask K
  let U' := jetKernelOneStepMaskedInput d.family d.mask K'
  let M (v : X) := jetKernelOneStepCompleteMajorant d.family G U' 1
    (fun _ x => (s ^ 2)⁻¹ * jetPositionWeight κ s x) v.val
  have hM : Summable M := by
    have hh := jetKernelTreePhysical_joint_complete_summable d g A B κ ρ s c₁ cΓ
      hρ hκ hs hc₁ hcΓ hg hA hB hgs hgl (fun _ => Unit) (fun i _ => K i)
      (fun i => by simpa [JetKernel.FiniteAt] using hK i)
    have he : Function.Injective (fun v : X => ((fun _ : Fin (r + 1) => ()), v)) :=
      fun _ _ h => congrArg (fun w => w.2) h
    have hsmul (L : JetKernel p) : L.smul 1 = L := by
      apply JetKernel.ext_value
      funext n a x
      exact one_mul _
    simpa only [G, U', K', hsmul, M, Function.comp_def] using hh.comp_injective he
  let c (l m : JetLeg) := ‖((cΓ * s : ℝ) : ℂ) * (s : ℂ) ^ l.2.order * (s : ℂ) ^ m.2.order‖
  let cG := ∑ l : JetLeg, ∑ m : JetLeg, c l m
  have hcG : 0 ≤ cG := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcs : ((cΓ * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hcΓ hs).ne'
  have hG (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ cG * ‖G l m‖ := by
    have heq : g.value l m =
        (((cΓ * s : ℝ) : ℂ) * (s : ℂ) ^ l.1.2.order * (s : ℂ) ^ m.1.2.order) * G l m := by
      unfold G jetKernelOneStepUnitPairing jetKernelOneStepJetPairing
      field_simp
    rw [heq, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Finset.single_le_sum (f := c l.1) (fun _ _ => norm_nonneg _) (Finset.mem_univ m.1)).trans
      (Finset.single_le_sum (f := fun l => ∑ m, c l m)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ l.1))
  let cK (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg) :=
    ‖((s : ℂ) ^ jetWordOrder a)⁻¹‖
  let D (i : Fin (r + 1)) := ∑ a, cK i a
  have hU (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) : ‖U i a x‖ ≤ D i * ‖U' i a x‖ := by
    have heq : U i a x = ((s : ℂ) ^ jetWordOrder a)⁻¹ * U' i a x := by
      simp only [U, U', K', jetKernelOneStepMaskedInput]
      split_ifs
      · rw [JetKernel.rescaleJets, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsC), one_mul]
      · rw [mul_zero]
    rw [heq, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := cK i) (fun _ _ => norm_nonneg _) (Finset.mem_univ a))
      (norm_nonneg _)
  let WB := ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
    cG ^ S.toList.length * R ^ (2 * (d.pairs - S.toList.length))
  have hWB : 0 ≤ WB := Finset.sum_nonneg (fun _ _ => by positivity)
  change Summable (fun v : X => _)
  apply (hM.mul_left ((∏ i, D i) * WB * s ^ 2)).of_nonneg_of_le
  · intro v
    unfold jetKernelOneStepCompleteMajorant
    apply mul_nonneg (mul_nonneg zero_le_one (norm_nonneg _))
    unfold jetKernelOneStepWickMajorant
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  · intro v
    let C₁ := jetKernelOneStepCovariance g.value (fun i => v.val (Fin.castAdd d.external i))
    let C₂ := jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd d.external i))
    have hW := wickMajorant_le_scaled d.family C₁ C₂ R cG hR hcG (fun _ _ => hG _ _)
    have hp : ‖jetKernelOneStepInputProduct d.family U v.val‖ ≤
        (∏ i, D i) * ‖jetKernelOneStepInputProduct d.family U' v.val‖ := by
      simp only [jetKernelOneStepInputProduct, norm_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact hU i _ _
    have hww : 1 ≤ jetPositionWeight κ s
        (fun i => (v.val (Fin.natAdd (d.pairs + d.pairs) i)).2) :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    have hpos : 0 ≤ jetKernelOneStepWickMajorant d.family C₂ 1 := by
      unfold jetKernelOneStepWickMajorant
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    change 1 * ‖jetKernelOneStepInputProduct d.family U v.val‖ *
      jetKernelOneStepWickMajorant d.family C₁ R ≤ _
    rw [one_mul]
    calc
      _ ≤ ((∏ i, D i) * ‖jetKernelOneStepInputProduct d.family U' v.val‖) *
          (WB * jetKernelOneStepWickMajorant d.family C₂ 1) :=
        mul_le_mul hp hW (by
          unfold jetKernelOneStepWickMajorant
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
          (mul_nonneg (Finset.prod_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => norm_nonneg _))) (norm_nonneg _))
      _ ≤ ((∏ i, D i) * ‖jetKernelOneStepInputProduct d.family U' v.val‖) *
          (WB * jetKernelOneStepWickMajorant d.family C₂ 1) *
          jetPositionWeight κ s (fun i => (v.val (Fin.natAdd (d.pairs + d.pairs) i)).2) :=
        le_mul_of_one_le_right (by positivity) hww
      _ = _ := by
        let wt := jetPositionWeight κ s
          (fun i => (v.val (Fin.natAdd (d.pairs + d.pairs) i)).2)
        let m := ‖jetKernelOneStepInputProduct d.family U' v.val‖
        let w := jetKernelOneStepWickMajorant d.family C₂ 1
        change ((∏ i, D i) * m) * (WB * w) * wt =
          ((∏ i, D i) * WB * s ^ 2) * ((s ^ 2)⁻¹ * wt * m * w)
        field_simp
        <;> ring

end TiltedIsing.Impl.RG
