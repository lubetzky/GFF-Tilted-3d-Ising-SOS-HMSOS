-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
import Mathlib.Tactic

/-! # Summing the canonical plaquette masks under the tested Wick sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private abbrev PlaquetteTuple := Fin 4 → JetLeg × Position

private theorem orderedPair_masked_summable
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    {p n : ℕ} (hp : p = 1) (hn : n = 2) (h4 : p + p + n = 4)
    (A : GaussianOccurrenceFamily (Fin 1) (p + p + n))
    (mask : (i : Fin 1) → (Fin (A.words i).length → JetLeg) → Prop)
    (T : ℝ) (hT : 0 < T) (hCov : ∀ x y, ‖g.value x y‖ ≤ T ^ 2)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) (π : Equiv.Perm (Fin 2))
    (hPin : Summable (fun v : {v : Fin (p + p + n) → JetLeg × Position //
        (v (Fin.cast h4.symm 2)).2 = 0} =>
      jetKernelOneStepCompleteMajorant A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K))
        T (fun _ _ => 1) v.val)) :
    Summable (fun v : PlaquetteTuple =>
      if mask 0 (fun j => (v (Fin.cast h4 ((A.words 0).get j))).1) then
        K.value 4 (fun i => (v i).1) (fun i => (v i).2) * g.value (v 0) (v 1) *
          (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
      else 0) := by
  subst p n
  have hEven (i : Fin 1) : Even (A.words i).length := by
    rw [Fin.eq_zero i, jetKernelOneStep_single_word_length A]
    decide
  have hS := jetWickMatchingTerm_permutedLowForm_summable A hEven g mask (fun _ => K)
    (1 : Equiv.Perm (Fin 1)) T hT hCov φ hφ π.symm hPin
  let f (v : PlaquetteTuple) :=
    jetWickMatchingTerm A g.value (jetKernelOneStepMaskedInput A mask (fun _ => K))
      (1 : Equiv.Perm (Fin 1)) v *
      ∏ i : Fin 2, φ.jetValue i (v (Fin.natAdd 2 (π.symm i))).1 (v (Fin.natAdd 2 (π.symm i))).2
  have hF : Summable f := hS.of_norm
  refine (hF.mul_left A.wickSign).congr fun v => ?_
  dsimp only [f]
  rw [← mul_assoc, printedPrepared_onePair_wickSign_mul_matching]
  have hprod : (∏ i : Fin 2,
      φ.jetValue i (v (Fin.natAdd 2 (π.symm i))).1 (v (Fin.natAdd 2 (π.symm i))).2) =
      φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2 := by
    rw [← Equiv.prod_comp π]
    simp only [Equiv.symm_apply_apply, Fin.prod_univ_two]
    rfl
  rw [hprod]
  simp only [Fin.cast_eq_self]
  split_ifs <;> simp

private theorem plaquetteOnePairCast (i : PrintedPreparedPlaquetteOnePair) :
    i.val.datum.pairs + i.val.datum.pairs + i.val.datum.external = 4 := by
  rw [(plaquetteOnePair_degrees i).1, (plaquetteOnePair_degrees i).2]

private noncomputable def maskOrderedRow (i : PrintedPreparedPlaquetteOnePair)
    (F : PlaquetteTuple → ℂ) (v : PlaquetteTuple) : ℂ :=
  if i.val.datum.mask 0 (fun j => (v (Fin.cast (plaquetteOnePairCast i)
    ((i.val.datum.family.words 0).get j))).1) then F v else 0

private noncomputable def bareOrderedPairRow (D : InfraredShellData) (a : ℝ)
    {R : ℝ} (φ : JetLowFamily R 2) (π : Equiv.Perm (Fin 2)) (v : PlaquetteTuple) : ℂ :=
  (printedPreparedBareTerm a .plaquette).value 4 (fun i => (v i).1) (fun i => (v i).2) *
    ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value (v 0) (v 1) *
    (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)

private theorem normalizedOnePair_eq_maskOrderedRow
    (D : InfraredShellData) (a z : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
      (1 + (z : ℂ))).lowForm 0 φ =
    ((1 + (z : ℂ))⁻¹ / 48) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
      ∑' v, maskOrderedRow i (bareOrderedPairRow D a φ π) v := by
  rw [printedPreparedPlaquette_normalizedOnePair_lowForm D a z i φ hφ]
  apply congrArg (((1 + (z : ℂ))⁻¹ / 48) * ·)
  refine Finset.sum_congr rfl fun π _ => congrArg ((Equiv.Perm.sign π : ℂ) * ·) ?_
  let e := Equiv.arrowCongr (finCongr (plaquetteOnePairCast i).symm) (Equiv.refl (JetLeg × Position))
  rw [← e.tsum_eq]
  apply tsum_congr
  intro v
  have he (k) : e v k = v (Fin.cast (plaquetteOnePairCast i) k) := by
    simp [e, Equiv.arrowCongr_apply]
  have ha : (fun j => (e v ((i.val.datum.family.words 0).get j)).1) =
      fun j => (v (Fin.cast (plaquetteOnePairCast i) ((i.val.datum.family.words 0).get j))).1 :=
    funext fun j => congrArg Prod.fst (he _)
  simp only [he, Fin.cast_cast, Fin.cast_eq_self, maskOrderedRow, bareOrderedPairRow]
  rw [ha]
  split_ifs <;> simp

private theorem maskOrderedRow_summable
    (D : InfraredShellData) (a : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) (π : Equiv.Perm (Fin 2)) :
    Summable (maskOrderedRow i (bareOrderedPairRow D a φ π)) := by
  obtain ⟨T, hT, hCov, hPin⟩ := printedPreparedTopPlaquette_pinnedMajorant D a
  let d := i.val.datum
  have hp : d.pairs = 1 := (plaquetteOnePair_degrees i).1
  have hn : d.external = 2 := (plaquetteOnePair_degrees i).2
  have he : Fin.natAdd (d.pairs + d.pairs) (⟨0, by omega⟩ : Fin d.external) =
      Fin.cast (plaquetteOnePairCast i).symm 2 := by
    apply Fin.ext
    change d.pairs + d.pairs + 0 = 2
    omega
  have hP := hPin i
  change Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) →
      JetLeg × Position // (v (Fin.natAdd (d.pairs + d.pairs)
        (⟨0, by omega⟩ : Fin d.external))).2 = 0} =>
    jetKernelOneStepCompleteMajorant d.family _
      (jetKernelOneStepMaskedInput d.family d.mask (fun _ => printedPreparedBareTerm a .plaquette))
      T (fun _ _ => 1) v.val) at hP
  rw [he] at hP
  exact orderedPair_masked_summable _ _ hp hn (plaquetteOnePairCast i) d.family d.mask T hT hCov φ hφ π hP

private theorem sum_maskOrderedRow
    (s : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2))
    (v : PlaquetteTuple) (F : PlaquetteTuple → ℂ) :
    (∑ b : JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) s,
      maskOrderedRow (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) F v) =
      if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then 2 * F v else 0 := by
  exact printedPreparedPlaquette_sum_orderedMasks s v (F v)

/-- The sum over the ordered fast pair is absolutely summable on an
actual low test. A finite sum of the pinned masked rows supplies the
majorant, before separating the fast and retained labels. -/
theorem printedPreparedPlaquette_orderedPair_summable
    (D : InfraredShellData) (a : ℝ)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) (π : Equiv.Perm (Fin 2)) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let B := printedPreparedBareTerm a .plaquette
    Summable (fun v : Fin 4 → JetLeg × Position =>
      if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then
        B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g (v 0) (v 1) *
          (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
      else 0) := by
  classical
  intro g B
  let s : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2) :=
    fun _ => ⟨{0, 1}, by change ({0, 1} : Finset (Fin 4)).card = 2; decide⟩
  let F := bareOrderedPairRow D a φ π
  let f (b : JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) s) :=
    maskOrderedRow (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) F
  have hs : Summable (fun v => ∑ b, f b v) :=
    summable_sum fun b _ => maskOrderedRow_summable D a
      (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) φ hφ π
  refine (hs.mul_left (1 / 2 : ℂ)).congr fun v => ?_
  rw [show (∑ b, f b v) = if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0
      then 2 * F v else 0 from sum_maskOrderedRow s v F]
  change (1 / 2 : ℂ) * (if _ then 2 * F v else 0) = if _ then F v else 0
  split_ifs <;> ring

/-- Summing the tested one-pair addresses first removes their colour
masks, leaving the ordered black–white covariance and both signed
packet assignments. The coefficient includes all six retained selections
and both fast colour masks at each selection. -/
theorem printedPreparedPlaquette_sum_onePair_lowForm
    (D : InfraredShellData) (a z : ℝ)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let B := printedPreparedBareTerm a .plaquette
    let F (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
      B.value 4 (fun i => (v i).1) (fun i => (v i).2) * g (v 0) (v 1) *
        (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
    let ordered (v : Fin 4 → JetLeg × Position) := (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
        (1 + (z : ℂ))).lowForm 0 φ) =
      ((1 + (z : ℂ))⁻¹ / 4) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' v, if ordered v then F π v else 0 := by
  classical
  intro g B F ordered
  let S := JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2)
  let I (s : S) := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) s
  let f (s : S) (b : I s) (π : Equiv.Perm (Fin 2)) :=
    maskOrderedRow (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) (bareOrderedPairRow D a φ π)
  let c : ℂ := (1 + (z : ℂ))⁻¹
  have hrow (s : S) (b : I s) :=
    normalizedOnePair_eq_maskOrderedRow D a z (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) φ hφ
  have hs (s : S) (b : I s) (π : Equiv.Perm (Fin 2)) : Summable (f s b π) :=
    maskOrderedRow_summable D a (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) φ hφ π
  have hmask (s : S) (π : Equiv.Perm (Fin 2)) (v : PlaquetteTuple) :
      (∑ b : I s, f s b π v) = if ordered v then 2 * F π v else 0 := by
    exact sum_maskOrderedRow s v (bareOrderedPairRow D a φ π)
  have hcard : Fintype.card S = 6 := by
    unfold S
    rw [jetKernelOneStepSelections_card, Fin.prod_univ_one]
    decide
  rw [← printedPreparedPlaquette_onePairEquiv.sum_comp]
  rw [Fintype.sum_sigma]
  change (∑ s : S, ∑ b : I s, _) = _
  simp_rw [hrow]
  change (∑ s : S, ∑ b : I s, (c / 48) *
    ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, f s b π v) = _
  have hsum (s : S) : (∑ b : I s, ∑ π : Equiv.Perm (Fin 2),
      (Equiv.Perm.sign π : ℂ) * ∑' v, f s b π v) =
        2 * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑' v, if ordered v then F π v else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun b _ => hs s b π)]
    simp only [hmask]
    have hv (v : PlaquetteTuple) :
        (if ordered v then 2 * F π v else 0) = 2 * (if ordered v then F π v else 0) := by
      split_ifs <;> simp
    simp_rw [hv, tsum_mul_left]
    ring
  simp only [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
