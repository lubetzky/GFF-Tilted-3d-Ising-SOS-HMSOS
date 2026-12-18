-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedOrder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredTestReindex
import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
import Mathlib.Tactic

/-! # Centered cumulant for the ordered physical marked contraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed complete label word the ordered physical subtraction can
be moved from the masked input kernel to the cumulant and its retained
test together. The shell estimate supplies convergence for the localized
word and for the two uncentered sums used in the reindexing. The
centered sum is the one estimated by the half-scale history representatives (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedBilinear_test_eq_centered_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s c₁ cΓ b : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hs₁ : s ≤ 1) (hb : 0 ≤ b) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (U : Fin (r + 1) → SourceRGRawKernel) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (test : (Fin d.external → ℤ × ℤ) → ℂ) {B : ℝ}
    (htest : ∀ x, ‖test x‖ ≤ B) :
    let a := d.family
    let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
    let z (x : X) := fun j => (α j, x j)
    let i := (a.words root).get (order 0)
    let l := (a.words root).get (order 1)
    let center (x : X) := sourceRGMarkedOccurrenceAssignment (z x) i l 0
    let K := sourceRGRawMaskedInput a d.mask (sourceRGOrderedMarkedChildren d root order U)
    let L := sourceRGRawLocalizedBilinearInput d root order U
    let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant (q := d.pairs) (n := d.external) a (fun i j =>
        g.value (v (sourceBlackBlock d.pairs d.external i))
          (v (sourceWhiteBlock d.pairs d.external j))) *
        test (fun j => (v (sourceRetainedBlock d.pairs d.external j)).2)
    let F (x : X) := jetKernelOneStepInputProduct a L (z x) * T (z x)
    let H (x : X) := jetKernelOneStepInputProduct a K (z x) * (T (z x) - T (center x))
    Summable F ∧ Summable H ∧ (∑' x, F x) = ∑' x, H x := by
  classical
  intro a X z i l center K L T F H
  let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
  let γ (v : Fin (r + 1)) (j : Fin (a.words v).length) := α ((a.words v).get j)
  let k (y : Fin 2 → ℤ × ℤ) := K root (γ root) (y ∘ order.symm)
  let O (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    ∏ u ∈ Finset.univ.erase root, K u (γ u) (fun j => (v ((a.words u).get j)).2)
  have hil : i ≠ l := by
    intro he
    have he' := order.injective (((firstTreeOccurrenceWord_nodup a root).injective_get) he)
    exact (by decide : (0 : Fin 2) ≠ 1) he'
  have hp (x : X) : (fun j => x ((a.words root).get j)) = P x ∘ order.symm := by
    have hP (t : Fin 2) : P x t = x ((a.words root).get (order t)) := by
      fin_cases t <;> rfl
    funext j
    rw [Function.comp_apply, hP, order.apply_symm_apply]
  have hprod (x : X) : jetKernelOneStepInputProduct a K (z x) = k (P x) * O (z x) := by
    unfold jetKernelOneStepInputProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    change K root (γ root) (fun j => x ((a.words root).get j)) * O (z x) = _
    rw [hp]
  have hprodL (x : X) : jetKernelOneStepInputProduct a L (z x) =
      (k (P x) - sourceBilinearLocal k (P x)) * O (z x) := by
    have hL := sourceRGRawLocalizedBilinearInput_eq_orderedSubtraction d root order U
    change L = Function.update K root (fun η y =>
      let W (u : Fin 2 → ℤ × ℤ) := K root η (u ∘ order.symm)
      W (y ∘ order) - sourceBilinearLocal W (y ∘ order)) at hL
    rw [hL, jetKernelOneStepInputProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    have hy : (fun t : Fin 2 => x ((a.words root).get (order t))) = P x := by
      funext t
      fin_cases t <;> rfl
    change (Function.update K root _ root (γ root) (fun j => x ((a.words root).get j))) *
      (∏ u ∈ Finset.univ.erase root, Function.update K root _ u (γ u)
        (fun j => x ((a.words u).get j))) = _
    rw [Function.update_self]
    change (k (fun t => x ((a.words root).get (order t))) -
      sourceBilinearLocal k (fun t => x ((a.words root).get (order t)))) * _ = _
    rw [hy]
    congr 1
    exact Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  have hO (x : X) : O (center x) = O (z x) := by
    apply Finset.prod_congr rfl
    intro u hu
    congr 1
    funext j
    exact congrArg Prod.snd (sourceRGCenteredMarkedWord_ordinarySlot a (z x) root u
      (Finset.ne_of_mem_erase hu) (order 0) (order 1) j 0)
  have hz : Function.Injective z := by
    intro x y he
    funext j
    exact congrArg Prod.snd (congrFun he j)
  obtain ⟨htrans, hOrd, hmass⟩ :=
    (hU.orderedMarkedChildren order).unweightedMasses_of_scale G.scale_pos hs₁ hb
  have hk : Summable k := by
    let e (y : Fin 2 → ℤ × ℤ) (j : Fin (a.words root).length) := (γ root j, y (order.symm j))
    have he : Function.Injective e := by
      intro y y' h
      funext j
      simpa only [e, order.symm_apply_apply] using congrArg Prod.snd (congrFun h (order j))
    apply Summable.of_norm
    refine ((hmass.comp_injective he).mul_left (s ^ 2)).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    intro y
    change ‖k y‖ ≤ s ^ 2 * (sourceAnchoredAreaWeight κ s 0 (y ∘ order.symm) * ‖k y‖)
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    unfold sourceAnchoredAreaWeight jetPositionWeight
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ G.scale_pos.ne'), one_mul]
    exact Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
  have hL (x : X) : F x = (k (P x) - sourceBilinearLocal k (P x)) * (O (z x) * T (z x)) := by
    unfold F
    rw [hprodL, mul_assoc]
  have hR (x : X) : H x = k (P x) * (O (z x) * T (z x) - O (center x) * T (center x)) := by
    unfold H
    rw [hprod, hO, ← mul_sub, mul_assoc]
  let _ : NormedAddCommGroup G.gramSpace := G.normedGroup
  let _ : InnerProductSpace ℂ G.gramSpace := G.innerSpace
  let R := Real.sqrt (cΓ * s)
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hA (v : JetLeg × (ℤ × ℤ)) : ‖G.left v‖ ≤ R :=
    (G.left_bound v).trans (mul_le_of_le_one_right hR₀ (pow_le_one₀ G.scale_pos.le hs₁))
  have hB (v : JetLeg × (ℤ × ℤ)) : ‖G.right v‖ ≤ R :=
    (G.right_bound v).trans (mul_le_of_le_one_right hR₀ (pow_le_one₀ G.scale_pos.le hs₁))
  let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    renormalizedVertexCumulant (q := d.pairs) (n := d.external) a (fun i j =>
      g.value (v (sourceBlackBlock d.pairs d.external i))
        (v (sourceWhiteBlock d.pairs d.external j)))
  have hphase {n : ℕ} (v : Fin n → JetLeg × (ℤ × ℤ)) :
      sourceRGRetainedTestAngle v 0 = 0 := by
    simp [sourceRGRetainedTestAngle]
  have htestMul (c : ℂ) (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
      ‖c * T v‖ ≤ ‖c * V v‖ * B := by
    change ‖c * (V v * test _)‖ ≤ _
    rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (htest _) (norm_nonneg _)
  have hmajor := sourceRGCompleteMajorant_summable_of_shellControl G hs₁ a K root pivot
    htrans hOrd hmass
  have hu : Summable (fun x => ‖jetKernelOneStepInputProduct a K (z x) * V (z x)‖) := by
    have h := sourceRGCompleteTest_summable_of_anchoredMajorant
      (q := d.pairs) (n := d.external) a
      (fun j => (d.length j).symm ▸ d.even j) g.value K G.left G.right
      hR₀ G.kappa_nonneg G.scale_pos G.gram hA hB hmajor z hz 1 0
    simpa only [V, hphase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using h
  have huT : Summable (fun x => ‖k (P x) * (O (z x) * T (z x))‖) := by
    refine (hu.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    rw [← mul_assoc, ← hprod]
    exact htestMul _ _
  let K₀ := Function.update K root (fun _ x => if x = 0 then 1 else 0)
  let e (x : {x : X // P x = 0}) := z x.val
  have hpin_prod (x : {x : X // P x = 0}) :
      jetKernelOneStepInputProduct a K₀ (e x) = O (e x) := by
    unfold jetKernelOneStepInputProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    change K₀ root (γ root) (fun j => x.val ((a.words root).get j)) * _ = _
    have hz₀ : (fun j => x.val ((a.words root).get j)) = 0 := by
      rw [hp, x.property]
      rfl
    rw [hz₀]
    simp only [K₀, Function.update_self, ite_true, one_mul]
    exact Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  have hmajor₀ := sourceRGCompleteMajorant_pin_summable_of_shellControl G hs₁ a K root pivot
    htrans hOrd
  have hpin : Summable (fun x : {x : X // P x = 0} => ‖O (e x) * V (e x)‖) := by
    have h := sourceRGCompleteTest_summable_of_anchoredMajorant
      (q := d.pairs) (n := d.external) a
      (fun j => (d.length j).symm ▸ d.even j) g.value K₀ G.left G.right
      hR₀ G.kappa_nonneg G.scale_pos G.gram hA hB hmajor₀ e
      (fun _ _ he => Subtype.ext (hz he)) 1 0
    simpa only [V, hphase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hpin_prod]
      using h
  have hpinT : Summable (fun x : {x : X // P x = 0} => ‖O (e x) * T (e x)‖) :=
    (hpin.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => htestMul _ _)
  obtain ⟨hF, hH, hsum⟩ :=
    sourceRGMarkedBilinear_test_reindex_of_pinned hil α hk (fun v => O v * T v)
      huT hpinT
  refine ⟨hF.congr (fun x => (hL x).symm), hH.congr (fun x => (hR x).symm), ?_⟩
  exact (tsum_congr hL).trans (hsum.trans (tsum_congr fun x => (hR x).symm))

end TiltedIsing.Impl.RG
