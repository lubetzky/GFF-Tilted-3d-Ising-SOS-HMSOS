-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquetteClass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteMaskSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Ordered spatial row of a raw inherited plaquette contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped InnerProductSpace

private theorem onePair_orderedRawRow (g : JetKernelOneStepPairingData chartCellFermi)
    {κ b s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    (K : JetKernel chartCellFermi) (hK : K.FiniteAt κ b s)
    (i : PrintedPreparedPlaquetteOnePair) {R : ℝ}
    (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    let F (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
      K.value 4 (fun j => (v j).1) (fun j => (v j).2) * g.value (v 0) (v 1) *
        (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
    (∀ π, Summable (maskOrderedRow i (F π))) ∧
      (JetKernel.oneStepCanonicalSelf g i.val K).lowForm 0 φ =
        (1 / 48 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑' v, maskOrderedRow i (F π) v := by
  classical
  intro F
  letI := G.normedGroup
  letI := G.innerSpace
  let A (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  have hA (l : JetLeg) : 0 ≤ A l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  let T := 1 + ∑ l, A l
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hA l)
  have hAT (l : JetLeg) : A l ≤ T :=
    (Finset.single_le_sum (f := A) (fun l _ => hA l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hC (x y : JetLeg × Position) : ‖g.value x y‖ ≤ T ^ 2 := by
    rw [G.gram, sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((G.left_bound x).trans (hAT x.1))
        ((G.right_bound y).trans (hAT y.1)) (norm_nonneg _) hT.le)
  let d := i.val.datum
  have hp : d.pairs = 1 := (plaquetteOnePair_degrees i).1
  have hn : d.external = 2 := (plaquetteOnePair_degrees i).2
  let h4 := plaquetteOnePairCast i
  have hSlot : Fin.natAdd (d.pairs + d.pairs) (⟨0, by omega⟩ : Fin d.external) =
      Fin.cast h4.symm 2 := by
    apply Fin.ext
    change d.pairs + d.pairs + 0 = 2
    omega
  have hpin := jetWickPhysical_pinned_majorant_summable d g G.left G.right κ b s c₁ cΓ T hb
    G.kappa_nonneg G.scale_pos G.line_pos.le G.gram_pos hT.le G.gram G.left_bound G.right_bound
    G.line_summable G.line_bound (fun _ => K) (fun _ => hK)
  have hpin' : Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
        (v (Fin.cast h4.symm 2)).2 = 0} =>
      jetKernelOneStepCompleteMajorant d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
    rw [← hSlot]
    exact hpin
  refine ⟨fun π => ?_, ?_⟩
  · exact orderedPair_masked_summable g K hp hn h4 d.family d.mask T hT hC φ hφ π hpin'
  · have H := onePair_masked_lowForm_of_pinned_cast g K hp hn h4 d.family d.nonconstant
      (fun j => (d.length j).symm ▸ d.even j) d.mask T hT hC φ hφ hpin'
    refine H.trans (congrArg ((1 / 48 : ℂ) * ·) ?_)
    refine Finset.sum_congr rfl fun π _ => congrArg ((Equiv.Perm.sign π : ℂ) * ·) ?_
    let e := Equiv.arrowCongr (finCongr h4.symm) (Equiv.refl (JetLeg × Position))
    rw [← e.tsum_eq]
    apply tsum_congr
    intro v
    have he (k) : e v k = v (Fin.cast h4 k) := by simp [e, Equiv.arrowCongr_apply]
    have ha : (fun j => (e v ((d.family.words 0).get j)).1) =
        fun j => (v (Fin.cast h4 ((d.family.words 0).get j))).1 :=
      funext fun j => congrArg Prod.fst (he _)
    change (if d.mask 0 (fun j => (e v ((d.family.words 0).get j)).1) then _ else (0 : ℂ)) * _ =
      maskOrderedRow i (F π) v
    rw [ha]
    change (if d.mask 0 (fun j => (v (Fin.cast h4 ((d.family.words 0).get j))).1) then _ else 0) * _ =
      if d.mask 0 (fun j => (v (Fin.cast h4 ((d.family.words 0).get j))).1) then F π v else 0
    simp only [he, Fin.cast_cast, Fin.cast_eq_self, F]
    split_ifs <;> simp

/-- The finite one-pair sum is the two signed retained assignments of
the ordered spatial row. The fixed pair normalizes the masks before
the next comparison can sum over either physical starting site. -/
theorem printedPrepared_onePair_raw_sum (g : JetKernelOneStepPairingData chartCellFermi)
    {κ b s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    (K : JetKernel chartCellFermi) (hK : K.FiniteAt κ b s)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    let F (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
      K.value 4 (fun j => (v j).1) (fun j => (v j).2) * g.value (v 0) (v 1) *
        (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
    let ordered (v : Fin 4 → JetLeg × Position) := (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0
    (∀ π, Summable (fun v => if ordered v then F π v else 0)) ∧
      (∑ i : PrintedPreparedPlaquetteOnePair, (JetKernel.oneStepCanonicalSelf g i.val K).lowForm 0 φ) =
      (1 / 4 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' v, if ordered v then F π v else 0 := by
  classical
  intro F ordered
  let S := JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2)
  let I (x : S) := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) x
  let f (x : S) (c : I x) (π : Equiv.Perm (Fin 2)) :=
    maskOrderedRow (printedPreparedPlaquette_onePairEquiv ⟨x, c⟩) (F π)
  have H (x : S) (c : I x) :=
    onePair_orderedRawRow g G hb K hK (printedPreparedPlaquette_onePairEquiv ⟨x, c⟩) φ hφ
  have hrow (x : S) (c : I x) := (H x c).2
  have hS (x : S) (c : I x) (π : Equiv.Perm (Fin 2)) : Summable (f x c π) := (H x c).1 π
  have hmask (x : S) (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :
      (∑ c : I x, f x c π v) = if ordered v then 2 * F π v else 0 :=
    sum_maskOrderedRow x v (F π)
  refine ⟨?_, ?_⟩
  · intro π
    let x : S := fun _ => ⟨{0, 1}, by change ({0, 1} : Finset (Fin 4)).card = 2; decide⟩
    have h : Summable (fun v => ∑ c : I x, f x c π v) := summable_sum fun c _ => hS x c π
    refine (h.mul_left (1 / 2 : ℂ)).congr fun v => ?_
    rw [hmask x π v]
    split_ifs <;> ring
  have hcard : Fintype.card S = 6 := by
    unfold S
    rw [jetKernelOneStepSelections_card, Fin.prod_univ_one]
    decide
  rw [← printedPreparedPlaquette_onePairEquiv.sum_comp, Fintype.sum_sigma]
  change (∑ x : S, ∑ c : I x, _) = _
  simp_rw [hrow]
  change (∑ x : S, ∑ c : I x, (1 / 48 : ℂ) *
    ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, f x c π v) = _
  have hsum (x : S) : (∑ c : I x, ∑ π : Equiv.Perm (Fin 2),
      (Equiv.Perm.sign π : ℂ) * ∑' v, f x c π v) =
        2 * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑' v, if ordered v then F π v else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun c _ => hS x c π)]
    simp only [hmask]
    have hv (v : Fin 4 → JetLeg × Position) :
        (if ordered v then 2 * F π v else 0) = 2 * (if ordered v then F π v else 0) := by
      split_ifs <;> simp
    simp_rw [hv, tsum_mul_left]
    ring
  simp only [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  ring

/-- Apply the ordered raw one-pair sum to the actual folded native
pairing on a positive shell. The finite bare vertex needs only the
pinned Gram and line majorant at that producing shell. -/
theorem printedPreparedBare_inner_onePair_raw_sum (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ ≤ 1 / 2)
    (a : ℝ) (q : Probe (j + 1) 2) :
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let B := printedPreparedBareTerm a .plaquette
    let φ := preparedParentCellProbe D q
    let F (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
      B.value 4 (fun k => (v k).1) (fun k => (v k).2) * g.value (v 0) (v 1) *
        (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
    let ordered (v : Fin 4 → JetLeg × Position) := (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0
    (∀ π, Summable (fun v => if ordered v then F π v else 0)) ∧
      (∑ i : PrintedPreparedPlaquetteOnePair, (JetKernel.oneStepCanonicalSelf g i.val B).lowForm 0 φ) =
        (1 / 4 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑' v, if ordered v then F π v else 0 := by
  intro g B φ F ordered
  obtain ⟨c₁, cΓ, cap, _, _, hcap, H⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨S⟩ := H (κ := 0) le_rfl hcap.le hj h hz
  let s := infraredScale D j
  let ζ : ℂ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := GMT17NativeShell.one_add_ne_zero_of_small hz
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  have ht := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [(chartTwoStartUnitCandidate D).rescale_oldUnitPair h hζ] at ht
  simp only [zero_mul] at ht
  let G : JetKernelTreeShellControl g 0 s (2 * c₁) (2 * cΓ) := ht
  have hB : B.FiniteAt 0 1 s := by
    have H := barePlaquette_normalized_finiteAt a 0 0 1 s
    have he : B.normalize (1 + ((0 : ℝ) : ℂ)) = B := by
      apply JetKernel.ext_value
      funext n l x
      simp [JetKernel.normalize]
    change (B.normalize (1 + ((0 : ℝ) : ℂ))).FiniteAt 0 1 s at H
    rwa [he] at H
  exact printedPrepared_onePair_raw_sum g G zero_lt_one B hB φ
    (preparedParentCellProbe_summableFirst D (by omega) q)

end TiltedIsing.Impl.Reference.GMT17Printed
