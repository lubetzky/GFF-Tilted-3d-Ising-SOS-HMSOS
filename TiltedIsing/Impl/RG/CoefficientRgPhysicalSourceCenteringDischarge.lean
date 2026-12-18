-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorTest
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePinnedTest
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredTest
import Mathlib.Tactic

/-! # Summability in the centered two-leg pairing -/

public section

namespace TiltedIsing.Impl.RG

/-- The actual centered Wick identity follows from the shell control and
the input masses. A unit kernel at zero pays for the test with the
two marked positions pinned, so the estimate does not divide by the
marked coefficient (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearTest_absolute_and_centered_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (hi : (α ((d.family.words root).get (b 0))).1.val % 2 = 0)
    (hl : (α ((d.family.words root).get (b 1))).1.val % 2 ≠ 0)
    (hm : d.mask root (fun j => α ((d.family.words root).get j)))
    (U : Fin (r + 1) → SourceRGRawKernel) (k : Fin d.external → ℂ) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let i : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 0)
    let l : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 1)
    let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
    let z (x : X) := fun j => (α j, x j)
    let w (x : X) := sourceRGMarkedOccurrenceAssignment (z x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let K (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput a d.mask U root
      (fun j => α ((a.words root).get j)) (y ∘ b.symm)
    let J (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a *
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U u
          (fun j => α ((a.words u).get j)) (fun j => (v ((a.words u).get j)).2)
    let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock d.pairs d.external) k : ℂ))
    let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
    let L := sourceRGRawMaskedInput a d.mask U
    ∀ (pivot : (v : Fin (r + 1)) → Fin (a.words v).length),
      (∀ v, v ≠ root → ∀ a x t, ‖L v a (fun j => x j + t)‖ = ‖L v a x‖) →
      (∀ v, v ≠ root →
        Summable fun y : {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
          (y (pivot v)).2 = 0} =>
          (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
            ‖L v (fun j => (y.val j).1) (fun j => (y.val j).2)‖) →
      (Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          ‖L root (fun j => (y j).1) (fun j => (y j).2)‖) →
    (Summable fun x => ‖(K (P x) - sourceBilinearLocal K (P x)) * (J (w x) * V (z x))‖) ∧
    ((∑' x, (K (P x) - sourceBilinearLocal K (P x)) * (J (w x) * (T (z x) * V (z x)))) =
      ∑' x, T (w x) * sourceRGCenteredColorTerm g d root (b 0) (b 1) k U (z x)) := by
  classical
  intro a i l X z w P K J T V L pivot hcov hOrd hMark
  let _ : NormedAddCommGroup G.gramSpace := G.normedGroup
  let _ : InnerProductSpace ℂ G.gramSpace := G.innerSpace
  let c := jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a
  let R := Real.sqrt (cΓ * s)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hA (v : JetLeg × (ℤ × ℤ)) : ‖G.left v‖ ≤ R :=
    (G.left_bound v).trans (mul_le_of_le_one_right hR (pow_le_one₀ G.scale_pos.le hs₁))
  have hB (v : JetLeg × (ℤ × ℤ)) : ‖G.right v‖ ≤ R :=
    (G.right_bound v).trans (mul_le_of_le_one_right hR (pow_le_one₀ G.scale_pos.le hs₁))
  have hz : Function.Injective z := by
    intro x y h
    funext j
    exact congrArg Prod.snd (congrFun h j)
  have hroot (x : X) : P x ∘ b.symm = fun j => x ((a.words root).get j) := by
    have hP (j : Fin 2) : P x j = x ((a.words root).get (b j)) := by
      fin_cases j <;> rfl
    funext j
    rw [Function.comp_apply, hP, b.apply_symm_apply]
  have hord (x : X) (v : Fin (r + 1)) (hv : v ∈ Finset.univ.erase root)
      (j : Fin (a.words v).length) :
      w x ((a.words v).get j) = z x ((a.words v).get j) :=
    sourceRGCenteredMarkedWord_ordinarySlot a (z x) root v
      (Finset.ne_of_mem_erase hv) (b 0) (b 1) j 0
  let O (x : X) := ∏ v ∈ Finset.univ.erase root,
    L v (fun j => (z x ((a.words v).get j)).1) (fun j => (z x ((a.words v).get j)).2)
  have hJ (x : X) : J (w x) = c * O x := by
    unfold J O c
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    simp only [hord x v hv]
    rfl
  have hprod (x : X) : jetKernelOneStepInputProduct a L (z x) = K (P x) * O x := by
    rw [jetKernelOneStepInputProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    change L root (fun j => α ((a.words root).get j))
      (fun j => x ((a.words root).get j)) * O x =
        L root (fun j => α ((a.words root).get j)) (P x ∘ b.symm) * O x
    exact congrArg (fun y => L root (fun j => α ((a.words root).get j)) y * O x)
      (hroot x).symm
  have hword :
      Function.Injective (fun y : Fin 2 → ℤ × ℤ =>
        fun j : Fin (a.words root).length => (α ((a.words root).get j), y (b.symm j))) := by
    intro y y' h
    funext j
    simpa only [b.symm_apply_apply] using congrArg Prod.snd (congrFun h (b j))
  have hK : Summable K := by
    apply Summable.of_norm
    have hmass := (hMark.comp_injective hword).mul_left (s ^ 2)
    apply hmass.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro y
    change ‖K y‖ ≤ s ^ 2 * (sourceAnchoredAreaWeight κ s 0 (y ∘ b.symm) * ‖K y‖)
    have hw : 1 ≤ s ^ 2 * sourceAnchoredAreaWeight κ s 0 (y ∘ b.symm) := by
      unfold sourceAnchoredAreaWeight jetPositionWeight
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ G.scale_pos.ne'), one_mul]
      exact Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
    calc
      ‖K y‖ = 1 * ‖K y‖ := (one_mul _).symm
      _ ≤ (s ^ 2 * sourceAnchoredAreaWeight κ s 0 (y ∘ b.symm)) * ‖K y‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  have hmajor := sourceRGCompleteMajorant_summable_of_shellControl G hs₁ a L root pivot
    hcov hOrd hMark
  have htest := sourceRGCompleteTest_summable_of_anchoredMajorant a
    (fun j => (d.length j).symm ▸ d.even j) g.value L G.left G.right
    hR G.kappa_nonneg G.scale_pos G.gram hA hB hmajor z hz c k
  have hF : Summable fun x => ‖K (P x) * (J (w x) * (T (z x) * V (z x)))‖ := by
    refine htest.congr fun x => ?_
    change ‖c * (jetKernelOneStepInputProduct a L (z x) * (T (z x) * V (z x)))‖ = _
    rw [hprod, hJ]
    congr 1
    ac_rfl
  let L₀ := Function.update L root (fun _ x => if x = 0 then 1 else 0)
  have hmajor₀ := sourceRGCompleteMajorant_pin_summable_of_shellControl G hs₁ a L root pivot
    hcov hOrd
  let e (x : {x : X // P x = 0}) := z x.val
  have htest₀ := sourceRGCompleteTest_summable_of_anchoredMajorant a
    (fun j => (d.length j).symm ▸ d.even j) g.value L₀ G.left G.right
    hR G.kappa_nonneg G.scale_pos G.gram hA hB hmajor₀ e
    (fun _ _ he => Subtype.ext (hz he)) c k
  have h₀ : Summable fun x : {x : X // P x = 0} => ‖J (w x) * (T (z x) * V (z x))‖ := by
    refine htest₀.congr fun x => ?_
    change ‖c * (jetKernelOneStepInputProduct a L₀ (z x) * (T (z x) * V (z x)))‖ = _
    have hzero : (fun j => x.val ((a.words root).get j)) = 0 := by
      rw [← hroot x.val, x.property]
      rfl
    have hprod₀ : jetKernelOneStepInputProduct a L₀ (z x) = O x := by
      rw [jetKernelOneStepInputProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
      change L₀ root (fun j => α ((a.words root).get j))
        (fun j => x.val ((a.words root).get j)) * _ = _
      rw [hzero]
      simp only [L₀, Function.update_self, ite_true, one_mul]
      apply Finset.prod_congr rfl
      intro v hv
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [hprod₀, hJ, mul_assoc]
  have hT (x : X) : ‖T (z x)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hf : Summable fun x => ‖K (P x) * (J (w x) * V (z x))‖ := by
    simpa only [norm_mul, hT, one_mul] using hF
  have hp : Summable fun x : {x : X // P x = 0} => ‖J (w x) * V (z x)‖ := by
    simpa only [norm_mul, hT, one_mul] using h₀
  have hc : Summable fun x => ‖sourceBilinearLocal K (P x) * (J (w x) * V (z x))‖ := by
    let A : Set X := {x | P x = 0}
    let f (x : X) := ‖∑' y, K y‖ * ‖J (w x) * V (z x)‖
    have hh : Summable (A.indicator f) :=
      (summable_subtype_iff_indicator (s := A) (f := f)).mp (hp.mul_left _)
    refine hh.congr (fun x => ?_)
    by_cases hx : P x = 0
    · simp [A, f, hx, sourceBilinearLocal]
    · simp [A, hx, sourceBilinearLocal]
  refine ⟨(hf.add hc).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_), ?_⟩
  · rw [sub_mul]
    exact norm_sub_le _ _
  · exact d.bilinearTest_tsum_eq_centeredColorTerm_of_summable g root b α hi hl hm U k hK hF h₀

/-- The centered Fourier identity follows from the shell control and the
ordinary and marked input masses (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearTest_tsum_eq_centeredColorTerm_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (hi : (α ((d.family.words root).get (b 0))).1.val % 2 = 0)
    (hl : (α ((d.family.words root).get (b 1))).1.val % 2 ≠ 0)
    (hm : d.mask root (fun j => α ((d.family.words root).get j)))
    (U : Fin (r + 1) → SourceRGRawKernel) (k : Fin d.external → ℂ) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let i : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 0)
    let l : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 1)
    let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
    let z (x : X) := fun j => (α j, x j)
    let w (x : X) := sourceRGMarkedOccurrenceAssignment (z x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let K (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput a d.mask U root
      (fun j => α ((a.words root).get j)) (y ∘ b.symm)
    let J (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a *
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U u
          (fun j => α ((a.words u).get j)) (fun j => (v ((a.words u).get j)).2)
    let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock d.pairs d.external) k : ℂ))
    let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
    let L := sourceRGRawMaskedInput a d.mask U
    ∀ (pivot : (v : Fin (r + 1)) → Fin (a.words v).length),
      (∀ v, v ≠ root → ∀ a x t, ‖L v a (fun j => x j + t)‖ = ‖L v a x‖) →
      (∀ v, v ≠ root →
        Summable fun y : {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
          (y (pivot v)).2 = 0} =>
          (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
            ‖L v (fun j => (y.val j).1) (fun j => (y.val j).2)‖) →
      (Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          ‖L root (fun j => (y j).1) (fun j => (y j).2)‖) →
    (∑' x, (K (P x) - sourceBilinearLocal K (P x)) * (J (w x) * (T (z x) * V (z x)))) =
      ∑' x, T (w x) * sourceRGCenteredColorTerm g d root (b 0) (b 1) k U (z x) := by
  intro a i l X z w P K J T V L pivot hcov hOrd hMark
  exact (d.bilinearTest_absolute_and_centered_of_shellControl
    g G hs₁ root b α hi hl hm U k pivot hcov hOrd hMark).2

end TiltedIsing.Impl.RG
