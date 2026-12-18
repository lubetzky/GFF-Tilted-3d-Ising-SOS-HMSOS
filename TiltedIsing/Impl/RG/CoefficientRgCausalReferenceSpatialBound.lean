-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.JetKernelOneStepMaskedRows
import TiltedIsing.Impl.RG.JetKernelTreeJointMajorant

/-! # Absolute internal sums for complex reference analyticity

Lemma 5.22 [`lem:reference-history-derivatives`]. The pinned BBF estimate bounds the absolute
internal sum of each signed contraction. The bound can be used on a
complex circle with common shell and endpoint bounds.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators ENNReal InnerProductSpace

private theorem referenceWick_rescaled_summand
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (s cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (v : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
    let K' := fun i β y => (s : ℂ) ^ jetWordOrder β * K i β y
    let g' := jetKernelOneStepUnitPairing s cΓ g
    let y := jetKernelOneStepOccurrences v α x
    jetKernelOneStepInputProduct a K y *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g v) =
      ((((cΓ * s : ℝ) : ℂ) ^ q) * ((s : ℂ) ^ jetWordOrder α)⁻¹) *
        (jetKernelOneStepInputProduct a K' y *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g' v)) := by
  intro K' g' y
  let t (l : JetLeg) : ℂ := (s : ℂ) ^ l.2.order
  let b : ℂ := ((cΓ * s : ℝ) : ℂ)
  have ht (l : JetLeg) : t l ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hcΓ hs).ne'
  let B := ∏ i : Fin q, t (v (Fin.castAdd q i)).1
  let W := ∏ i : Fin q, t (v (Fin.natAdd q i)).1
  have hp : jetKernelOneStepInputProduct a K' y =
      (B * W * (s : ℂ) ^ jetWordOrder α) * jetKernelOneStepInputProduct a K y := by
    simp only [jetKernelOneStepInputProduct, K', ← Finset.prod_pow_eq_pow_sum,
      jetWordOrder, Finset.prod_mul_distrib]
    change (∏ i, ∏ j : Fin (a.words i).length, t (y ((a.words i).get j)).1) * _ = _
    rw [jetKernelOneStep_prod_occurrences a (fun i => t (y i).1)]
    simp only [y, jetKernelOneStepOccurrences, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, B, W, t]
  have hg : jetKernelOneStepCovariance g' v =
      fun i j => (b⁻¹ * (t (v (Fin.castAdd q i)).1)⁻¹) *
        (t (v (Fin.natAdd q j)).1)⁻¹ * jetKernelOneStepCovariance g v i j := by
    funext i j
    simp only [g', b, t, jetKernelOneStepCovariance, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing]
    ring
  rw [hp, hg, jetKernelOneStep_cumulant_row_column a heven]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, inv_pow]
  change _ = (b ^ q * ((s : ℂ) ^ jetWordOrder α)⁻¹) *
    ((B * W * (s : ℂ) ^ jetWordOrder α) * jetKernelOneStepInputProduct a K y *
      (((b ^ q)⁻¹ * B⁻¹ * W⁻¹) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g v)))
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht _)
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht _)
  field_simp [pow_ne_zero q hb, pow_ne_zero (jetWordOrder α) (Complex.ofReal_ne_zero.mpr hs.ne')]

set_option backward.isDefEq.respectTransparency false in
/-- Common full chart norm bounds give a uniform absolute spatial bound
for a specified color datum, with its actual masks and signed cumulant.
The constant precedes the shell and kernels, so it works along a path
with those same norms. The output position is pinned at its first leg. -/
theorem coefficientRgReferenceWick_sum_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (κ ρ s c₁ cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (hx : x ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩ = 0)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i) :
    ∃ C : ℝ, ∀ (g : JetKernelOneStepPairingData p)
      (_ : JetKernelTreeShellControl g κ s c₁ cΓ)
      (K : Fin (r + 1) → JetKernel p),
      (∀ i, (K i).normAt κ ρ s ≤ ENNReal.ofReal (M i)) →
      ∀ T : Finset (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)),
        ∑ v ∈ T, ‖jetKernelOneStepInputProduct d.family
          (jetKernelOneStepMaskedInput d.family d.mask K) (jetKernelOneStepOccurrences v α x) *
            renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value v)‖ ≤ C := by
  let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
  let X := {y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
    (y (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0}
  let w := (s ^ 2)⁻¹ * jetPositionWeight κ s x
  let f : ℂ := (((cΓ * s : ℝ) : ℂ) ^ d.pairs) * ((s : ℂ) ^ jetWordOrder α)⁻¹
  let L (i : Fin (r + 1)) := ρ ^ (d.degree i + 2) * s ^ ((d.degree i + 2 : ℝ) / 2 - 2)
  let B (i : Fin (r + 1)) := (s ^ 2)⁻¹ * (M i / L i)
  let N : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => d.degree i + 2 - d.retained i))
  refine ⟨(‖f‖ / w) * (N * ((∏ i, ((d.degree i + 2).factorial : ℝ) * B i) *
    (c₁ / cΓ) ^ ((r + 1) - 1))), ?_⟩
  intro g S K hK T
  let := S.normedGroup
  let := S.innerSpace
  have hfin (i : Fin (r + 1)) : (K i).FiniteAt κ ρ s := (hK i).trans_lt ENNReal.ofReal_lt_top
  let D := d.unitData g S.left S.right κ ρ s c₁ cΓ hρ S.kappa_nonneg hs S.gram_pos
    S.gram S.left_bound S.right_bound S.line_summable S.line_bound K hfin (fun _ => 1)
  let G := jetKernelOneStepUnitPairing s cΓ g.value
  let U := jetKernelOneStepMaskedInput d.family d.mask (fun i => ((K i).rescaleJets s).smul 1)
  let P (y : X) := jetKernelOneStepCompleteMajorant d.family G U 1
    (fun _ x' => (s ^ 2)⁻¹ * jetPositionWeight κ s x') y.val
  have hP : Summable P ∧ (∑' y, P y) ≤
      N * ((∏ i, ((d.degree i + 2).factorial : ℝ) * d.inputMass K κ s (fun _ => 1) i) *
        (c₁ / cΓ) ^ ((r + 1) - 1)) :=
    jetKernelTreePrimitive_complete_bound D (div_nonneg S.line_pos.le S.gram_pos.le)
  have hPn (y : X) : 0 ≤ P y := by
    unfold P jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le) (norm_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have hw : 0 < w := mul_pos (inv_pos.mpr (sq_pos_of_pos hs)) (Real.exp_pos _)
  have hm (i : Fin (r + 1)) : d.inputMass K κ s (fun _ => 1) i ≤ B i := by
    let m := (K i).maskedDegreeNorm κ s (d.degree i)
      (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))
    have hL : 0 < L i := mul_pos (pow_pos hρ _) (Real.rpow_pos_of_pos hs _)
    have hprod : ENNReal.ofReal (L i) * m ≤ ENNReal.ofReal (M i) := by
      apply le_trans _ (hK i)
      refine le_trans ?_ (ENNReal.le_tsum (f := fun n : ℕ =>
        ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (K i).degreeNorm κ s n) (d.degree i))
      apply mul_le_mul_right
      exact (K i).maskedDegreeNorm_le κ s _ _
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal (hM i)] at hp
    have hx : m.toReal ≤ M i / L i := (le_div_iff₀ hL).mpr (by rwa [mul_comm])
    simpa only [JetKernelOneStepColorDatum.inputMass, B, norm_one, mul_one] using
      mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (sq_nonneg s))
  let e : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ↪ X :=
    ⟨fun v => ⟨jetKernelOneStepOccurrences v α x, by
      simpa only [jetKernelOneStepOccurrences, Fin.append_right] using hx⟩,
      fun v u huv => by
        funext j
        have h := congrFun (congrArg Subtype.val huv) (Fin.castAdd d.external j)
        simpa only [jetKernelOneStepOccurrences, Fin.append_left] using h⟩
  have hgram := jetKernelOneStep_unit_gram s cΓ hs S.gram_pos g.value S.left S.right
    S.gram S.left_bound S.right_bound
  have hpoint (v : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
      ‖jetKernelOneStepInputProduct d.family (jetKernelOneStepMaskedInput d.family d.mask K)
          (jetKernelOneStepOccurrences v α x) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value v)‖ ≤
        (‖f‖ / w) * P (e v) := by
    have h := referenceWick_rescaled_summand d.family (fun i => (d.length i).symm ▸ d.even i)
      g.value (jetKernelOneStepMaskedInput d.family d.mask K) s cΓ hs S.gram_pos α x v
    have hU : U = fun i β y => (s : ℂ) ^ jetWordOrder β *
        jetKernelOneStepMaskedInput d.family d.mask K i β y := by
      have hsmul (i : Fin (r + 1)) : ((K i).rescaleJets s).smul 1 = (K i).rescaleJets s := by
        apply JetKernel.ext_value
        funext n a y
        exact one_mul _
      simp only [U, hsmul]
      funext i β y
      exact jetKernelOneStepMaskedInput_rescale d.family d.mask K s i β y
    change _ = f * (jetKernelOneStepInputProduct d.family _ _ *
      renormalizedVertexCumulant d.family (jetKernelOneStepCovariance G v)) at h
    rw [← hU] at h
    rw [h, norm_mul, norm_mul (jetKernelOneStepInputProduct d.family U _) _]
    have hc := jetKernelOneStep_cumulant_le_majorant d.family
      (fun i => (d.length i).symm ▸ d.even i) (jetKernelOneStepCovariance G v)
      (fun i => jetKernelOneStepUnitVector s cΓ S.left (v (Fin.castAdd d.pairs i)))
      (fun i => jetKernelOneStepUnitVector s cΓ S.right (v (Fin.natAdd d.pairs i))) 1
      zero_le_one (fun _ _ => hgram.1 _ _) (fun _ => hgram.2.1 _) (fun _ => hgram.2.2 _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
      (norm_nonneg _)).trans_eq ?_
    change _ = (‖f‖ / w) * jetKernelOneStepCompleteMajorant d.family G U 1
      (fun _ x' => (s ^ 2)⁻¹ * jetPositionWeight κ s x') (jetKernelOneStepOccurrences v α x)
    rw [jetKernelOneStepCompleteMajorant_occurrences]
    change _ = (‖f‖ / w) * (w * _)
    conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ hw.ne']
    simp only [jetKernelOneStepKernelMajorant]
  calc
    _ ≤ ∑ v ∈ T, (‖f‖ / w) * P (e v) :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    _ = (‖f‖ / w) * ∑ y ∈ T.map e, P y := by rw [Finset.mul_sum, Finset.sum_map]
    _ ≤ (‖f‖ / w) * ∑' y, P y :=
      mul_le_mul_of_nonneg_left (hP.1.sum_le_tsum _ (fun y _ => hPn y)) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hP.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply mul_le_mul_of_nonneg_right _ (by positivity [S.line_pos, S.gram_pos])
      apply Finset.prod_le_prod₀
      · intro i _
        unfold JetKernelOneStepColorDatum.inputMass
        positivity
      · intro i _
        exact mul_le_mul_of_nonneg_left (hm i) (by positivity)

end TiltedIsing.Impl.RG
