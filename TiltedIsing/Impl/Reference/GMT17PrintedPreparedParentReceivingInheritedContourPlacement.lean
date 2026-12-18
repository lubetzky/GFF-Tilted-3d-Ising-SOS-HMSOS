-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOrdered
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOrdered
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareAnchor
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.JetKernelTreeOccurrenceReindex
import Mathlib.Tactic

/-! # Physical starts of a contour on a positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

private theorem contourOrderedRetained_reindex {m N : ℕ} (g : JetKernelOneStepPairingData chartCellFermi)
    (a : ℝ) (e : BareEndpoint) {R : ℝ} (φ : JetLowFamily R N)
    (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :
    let σ := jetKernelTreeRetainedPermutation m π
    (if PrintedPreparedBareOrdered (v ∘ σ) then
      printedPreparedContourOrderedRow g a e φ π (v ∘ σ) else 0) =
      (Equiv.Perm.sign π : ℂ) *
        (if PrintedPreparedBareOrdered v then
          printedPreparedContourOrderedRow g a e φ (1 : Equiv.Perm (Fin N)) v else 0) := by
  classical
  intro σ
  let B := printedPreparedBareTerm a e
  have hB := B.antisymmetric (m + m + N) (fun i => (v i).1) (fun i => (v i).2) σ
  change B.value (m + m + N) (fun j => (v (σ j)).1) (fun j => (v (σ j)).2) =
      (Equiv.Perm.sign σ : ℂ) * B.value (m + m + N) (fun j => (v j).1) (fun j => (v j).2) at hB
  have hI (i : Fin (m + m)) : σ (Fin.castAdd N i) = Fin.castAdd N i :=
    jetKernelTreeRetainedPermutation_integrated m π i
  have hE (i : Fin N) : σ (Fin.natAdd (m + m) i) = Fin.natAdd (m + m) (π i) :=
    jetKernelTreeRetainedPermutation_external m π i
  have hSign : Equiv.Perm.sign σ = Equiv.Perm.sign π := jetKernelTreeRetainedPermutation_sign m π
  have hP :
      (∏ j : Fin N, φ.jetValue (π j)
        (v (Fin.natAdd (m + m) (π j))).1 (v (Fin.natAdd (m + m) (π j))).2) =
      ∏ j : Fin N, φ.jetValue j
        (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2 :=
    Equiv.prod_comp π (fun j => φ.jetValue j
      (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2)
  unfold PrintedPreparedBareOrdered printedPreparedContourOrderedRow
  simp only [Function.comp_apply, hI, hE, Equiv.Perm.one_apply, hP]
  change (if _ then B.value (m + m + N) _ _ * _ * _ else 0) = _
  rw [hB, hSign]
  split_ifs <;> ring

/-- The packet permutation may be moved through the signed determinant
test while fixing each fast occurrence. Each retained ordering then
contributes the same signed sum. -/
theorem printedPreparedContour_sum_retainedPermutations {m N : ℕ} (g : JetKernelOneStepPairingData chartCellFermi)
    (a : ℝ) (e : BareEndpoint) {R : ℝ} (φ : JetLowFamily R N) :
    let F (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :=
      if PrintedPreparedBareOrdered v then printedPreparedContourOrderedRow g a e φ π v else 0
    (∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v) =
      (N.factorial : ℂ) * ∑' v, F 1 v := by
  classical
  intro F
  have h (π : Equiv.Perm (Fin N)) :
      (Equiv.Perm.sign π : ℂ) * ∑' v, F π v = ∑' v, F 1 v := by
    let σ := jetKernelTreeRetainedPermutation m π
    let E := Equiv.arrowCongr σ.symm (Equiv.refl (JetLeg × Position))
    have hE (v) : E v = v ∘ σ := by
      funext j
      simp [E, Equiv.arrowCongr_apply]
    rw [← E.tsum_eq (F π)]
    simp_rw [hE]
    have hpoint (v : Fin (m + m + N) → JetLeg × Position) :
        F π (v ∘ σ) = (Equiv.Perm.sign π : ℂ) * F 1 v :=
      contourOrderedRetained_reindex g a e φ π v
    simp only [hpoint, tsum_mul_left, ← mul_assoc]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with he | he <;> simp [he]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Only the fast charges remain free in the single ordered packet.
The selected retained colours and the vanishing of nonzero-jet bare
input terms are applied inside the determinant test. -/
theorem printedPreparedContour_orderedRow_chargeSum_of_summable (D : InfraredShellData) {j : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi)
    (a : ℝ) (e : BareEndpoint) {m N : ℕ} (q : Probe j N)
    (h : Summable (fun v : Fin (m + m + N) → JetLeg × Position =>
      if PrintedPreparedBareOrdered v then
        printedPreparedContourOrderedRow g a e (preparedParentCellProbe D q) 1 v else 0)) :
    let α (b : Fin (m + m) → Fin 4) := Fin.append b q.color
    let v (b : Fin (m + m) → Fin 4) (x : Fin (m + m + N) → Position) (i : Fin (m + m + N)) :=
      ((α b i, JetMultiIndex.zero), x i)
    (∑' v : Fin (m + m + N) → JetLeg × Position,
      if PrintedPreparedBareOrdered v then
        printedPreparedContourOrderedRow g a e (preparedParentCellProbe D q) 1 v else 0) =
      ∑ b : Fin (m + m) → Fin 4, ∑' x, if PrintedPreparedBareOrdered (v b x) then
        printedPreparedContourOrderedRow g a e (preparedParentCellProbe D q) 1 (v b x) else 0 := by
  intro α V
  let P := m + m + N
  let F (v : Fin P → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then
      printedPreparedContourOrderedRow g a e (preparedParentCellProbe D q) 1 v else 0
  let E : ((Fin P → JetLeg) × (Fin P → Position)) ≃ (Fin P → JetLeg × Position) :=
    ⟨fun p i => (p.1 i, p.2 i), fun p => (fun i => (p i).1, fun i => (p i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hE : Summable (F ∘ E) := h.comp_injective E.injective
  change (∑' v, F v) = _
  rw [← E.tsum_eq F]
  change (∑' p, (F ∘ E) p) = _
  rw [hE.tsum_prod' hE.prod_factor, tsum_fintype]
  let L (b : Fin (m + m) → Fin 4) (i : Fin P) : JetLeg := (α b i, JetMultiIndex.zero)
  have hL : Function.Injective L := by
    intro b c hbc
    funext i
    simpa [L, α] using congrArg Prod.fst (congrFun hbc (Fin.castAdd N i))
  have hZero (l : Fin P → JetLeg) (hl : l ∉ Set.range L) (x : Fin P → Position) :
      F (E (l, x)) = 0 := by
    by_cases hj : ∀ i, (l i).2 = JetMultiIndex.zero
    · have hColor : ∃ i : Fin N, q.color i ≠ (l (Fin.natAdd (m + m) i)).1 := by
        by_contra! hom
        apply hl
        refine ⟨fun i => (l (Fin.castAdd N i)).1, funext (Fin.addCases ?_ ?_)⟩
        · intro i
          exact Prod.ext (by simp [L, α]) (hj _).symm
        · intro i
          exact Prod.ext (by simpa [L, α] using hom i) (hj _).symm
      obtain ⟨i, hi⟩ := hColor
      have hpacket : (preparedParentCellProbe D q).jetValue i
          (l (Fin.natAdd (m + m) i)) (x (Fin.natAdd (m + m) i)) = 0 := by
        rw [show l (Fin.natAdd (m + m) i) = (_, JetMultiIndex.zero) from Prod.ext rfl (hj _)]
        exact bareOrdered_packet_wrongColor D q i _ _ hi
      have hprod : (∏ j : Fin N, (preparedParentCellProbe D q).jetValue j
          (l (Fin.natAdd (m + m) j)) (x (Fin.natAdd (m + m) j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hpacket
      simp [F, E, printedPreparedContourOrderedRow, hprod]
    · have hK : (printedPreparedBareTerm a e).value P l x = 0 := by
        change (if printedBareAddress (fun i => chartCellSite (l i).1 (x i)) = e then
          (chartCellBare a).value P l x else 0) = 0
        simp [chartCellBare, hj]
      unfold F
      split_ifs
      · unfold printedPreparedContourOrderedRow
        have hv : (printedPreparedBareTerm a e).value (m + m + N)
            (fun j => (E (l, x) j).1) (fun j => (E (l, x) j).2) = 0 := hK
        rw [hv, zero_mul, zero_mul]
      · rfl
  let A (l : Fin P → JetLeg) := ∑' x : Fin P → Position, (F ∘ E) (l, x)
  change (∑ l, A l) = _
  have hsupport : Function.support A ⊆ Set.range L := by
    intro l hl
    by_contra h'
    exact hl (by simp [A, hZero l h'])
  calc
    _ = ∑ l ∈ Finset.univ.image L, A l := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => ?_)
      by_contra hne
      obtain ⟨b, rfl⟩ := hsupport hne
      exact hl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    _ = _ := Finset.sum_image (fun _ _ _ _ h' => hL h')

private theorem contourAnchor_packet_value (D : InfraredShellData) {j p : ℕ} (hj : 1 ≤ j)
    (q : Probe j (p + 1)) (i : Fin (p + 1)) (f : Fin 4) (x : Position) (hf : f = q.color i)
    (hx : chartSiteParity x = ((f.val % 2 : ℕ) : ℤ)) :
    (preparedParentCellProbe D q).jetValue i (f, JetMultiIndex.zero) (chartSiteCell x) =
      packetAt (q.packet i) (x - chartCellSite (q.color i) 0) := by
  subst f
  have hsite := chartCellSite_siteCell hx
  have H := bareCellPacket_at_site D (j := j) hj (q.packet i) (q.color i) (chartSiteCell x)
  rw [hsite] at H
  simpa only [JetLowFamily.jetValue, JetLowFunction.jet_zero, preparedParentCellProbe, ite_true, jetShellSite] using H

private theorem contourDetPacket_anchor_summable (D : InfraredShellData) {j n p : ℕ} (hj : 1 ≤ j)
    (retained : Fin (p + 1) ↪ Fin n) (q : Probe j (p + 1)) (α : Fin n → Fin 4)
    (hColour : ∀ i, α (retained i) = q.color i) (y : Fin n → Position)
    (H : (Fin n → Position) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hH : ∀ x, ‖H x‖ ≤ C) :
    let x (t : Position) (i : Fin n) := chartSiteCell (t + y i)
    Summable (fun t : Position => (H (x t) *
      ∏ i, (preparedParentCellProbe D q).jetValue i
        (α (retained i), JetMultiIndex.zero) (x t (retained i))) *
          ∏ i, chartConstantSiteVector (t + y i) (α i)) := by
  intro x
  let c (t : Position) (i : Fin n) := chartConstantSiteVector (t + y i) (α i)
  let f (t : Position) (i : Fin (p + 1)) :=
    packetAt (q.packet i) (t + y (retained i) - chartCellSite (q.color i) 0)
  let W (t : Position) := ∏ i, c t (retained i) * f t i
  let L (t : Position) := (H (x t) *
    ∏ i, (preparedParentCellProbe D q).jetValue i
      (α (retained i), JetMultiIndex.zero) (x t (retained i))) * ∏ i, c t i
  have hpack : Summable (fun t => C * ‖W t‖) := by
    simpa only [W, c, hColour, f] using
      (bareTranslatedPacket_summable q (fun i => y (retained i))).mul_left C
  have hL (t : Position) : ‖L t‖ ≤ C * ‖W t‖ := by
    by_cases ht : ∀ i, chartSiteParity (t + y i) = ((α i).val % 2 : ℕ)
    · have hf (i : Fin (p + 1)) :
          (preparedParentCellProbe D q).jetValue i (α (retained i), JetMultiIndex.zero)
            (x t (retained i)) = f t i :=
        contourAnchor_packet_value D hj q i _ _ (hColour i) (ht (retained i))
      have hbound := bareAnchor_product_bound retained (c t) (f t)
        (fun i => chartConstantSiteVector_norm_le _ _)
      calc
        _ = ‖H (x t)‖ * ‖(∏ i, f t i) * ∏ j, c t j‖ := by
          change ‖(H (x t) * ∏ i, (preparedParentCellProbe D q).jetValue i
            (α (retained i), JetMultiIndex.zero) (x t (retained i))) * ∏ j, c t j‖ = _
          simp only [hf, mul_assoc, norm_mul]
        _ ≤ C * ‖W t‖ := mul_le_mul (hH _) hbound (norm_nonneg _) hC
    · obtain ⟨i, hi⟩ := not_forall.mp ht
      have hzero : c t i = 0 := ite_eq_right hi
      have hprod : (∏ j, c t j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
      change ‖(H (x t) * ∏ i, (preparedParentCellProbe D q).jetValue i
        (α (retained i), JetMultiIndex.zero) (x t (retained i))) * ∏ j, c t j‖ ≤ _
      rw [hprod, mul_zero, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
  exact (hpack.of_nonneg_of_le (g := fun t => ‖L t‖) (fun _ => norm_nonneg _) hL).of_norm

/-- A fixed complete charge row of the bare unary packet can be moved
to both physical starts with its original fast determinant and retained
packets. The retained charges are the charges selected by the test.
The first retained packet and the shell Gram bound supply the
absolute anchor summability used in the reindexing. -/
theorem printedPreparedContourTerm_detPacket_tsum (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (T : ℝ) (hCov : ∀ x y, ‖g.value x y‖ ≤ T ^ 2)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ}
    (b w : Fin m → Fin (2 * (e.degree + 1)))
    (retained : Fin (p + 1) ↪ Fin (2 * (e.degree + 1)))
    (q : Probe j (p + 1)) (α : Fin (2 * (e.degree + 1)) → Fin 4)
    (hColour : ∀ i, α (retained i) = q.color i) :
    let n := 2 * (e.degree + 1)
    let B (x : Fin n → Position) :=
      (Matrix.of fun i j => g.value ((α (b i), JetMultiIndex.zero), x (b i))
        ((α (w j), JetMultiIndex.zero), x (w j))).det *
        ∏ i, (preparedParentCellProbe D q).jetValue i
          (α (retained i), JetMultiIndex.zero) (x (retained i))
    (∑' x : Fin n → Position, (printedPreparedBareTerm a e).value n
      (fun i => (α i, JetMultiIndex.zero)) x * B x) =
      e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position, B (fun i => chartSiteCell (t + e.sites (σ i))) *
          ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i) := by
  intro n B
  refine printedPreparedBareTerm_weighted_tsum_of_summable a e α B ?_
  let C := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (T ^ 2) ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let H (x : Fin n → Position) :=
    (Matrix.of fun i j => g.value ((α (b i), JetMultiIndex.zero), x (b i))
      ((α (w j), JetMultiIndex.zero), x (w j))).det
  intro σ
  refine contourDetPacket_anchor_summable D hj retained q α hColour (e.sites ∘ σ) H C hC ?_
  intro x
  exact bareMatrix_det_norm_le _ (T ^ 2) (fun i j => hCov _ _)

/-- The determinant, the retained packets and the bare charge weights
at one joint physical translation. Every permutation acts on the full
bare contour before the physical start is summed. -/
@[expose] noncomputable def printedPreparedContourPhysicalChargeSlice (D : InfraredShellData) {j : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ} (q : Probe j (p + 1))
    (hN : m + m + (p + 1) = 2 * (e.degree + 1)) (b : Fin (m + m) → Fin 4) : ℂ :=
    let α : Fin (2 * (e.degree + 1)) → Fin 4 := fun i => Fin.append b q.color (Fin.cast hN.symm i)
    let B := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.castAdd m i))
    let W := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.natAdd m i))
    let R : Fin (p + 1) ↪ Fin (2 * (e.degree + 1)) :=
      ⟨fun i => Fin.cast hN (Fin.natAdd (m + m) i), fun _ _ h => by
        have h' := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] at h'
        exact Fin.ext h'⟩
    let P (x : Fin (2 * (e.degree + 1)) → Position) :=
      (Matrix.of fun i j => g.value ((α (B i), JetMultiIndex.zero), x (B i))
        ((α (W j), JetMultiIndex.zero), x (W j))).det *
        ∏ i, (preparedParentCellProbe D q).jetValue i
          (α (R i), JetMultiIndex.zero) (x (R i))
    e.activity a * ∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position, P (fun i => chartSiteCell (t + e.sites (σ i))) *
          ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i)

/-- A charge slice of the ordered unary row has the same determinant
and retained packets at both physical starts of the contour. The
spatial interchange uses the anchored bare determinant estimate. -/
theorem printedPreparedContour_orderedRow_chargePlacement (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (T : ℝ) (hCov : ∀ x y, ‖g.value x y‖ ≤ T ^ 2)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ} (q : Probe j (p + 1))
    (hN : m + m + (p + 1) = 2 * (e.degree + 1)) (b : Fin (m + m) → Fin 4) :
    (∑' x : Fin (m + m + (p + 1)) → Position,
      printedPreparedContourOrderedRow g a e (preparedParentCellProbe D q) 1
        (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i))) =
      printedPreparedContourPhysicalChargeSlice D g a e q hN b := by
  unfold printedPreparedContourPhysicalChargeSlice
  let α : Fin (2 * (e.degree + 1)) → Fin 4 := fun i => Fin.append b q.color (Fin.cast hN.symm i)
  let B := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.castAdd m i))
  let W := fun i : Fin m => Fin.cast hN (Fin.castAdd (p + 1) (Fin.natAdd m i))
  let R : Fin (p + 1) ↪ Fin (2 * (e.degree + 1)) :=
    ⟨fun i => Fin.cast hN (Fin.natAdd (m + m) i), fun _ _ h => by
      have h' := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] at h'
      exact Fin.ext h'⟩
  let P (x : Fin (2 * (e.degree + 1)) → Position) :=
    (Matrix.of fun i j => g.value ((α (B i), JetMultiIndex.zero), x (B i))
      ((α (W j), JetMultiIndex.zero), x (W j))).det *
      ∏ i, (preparedParentCellProbe D q).jetValue i
        (α (R i), JetMultiIndex.zero) (x (R i))
  change _ = e.activity a * ∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
    ∑' t : Position, P (fun i => chartSiteCell (t + e.sites (σ i))) *
      ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i)
  have hcolour (i : Fin (p + 1)) : α (R i) = q.color i := by
    change Fin.append b q.color (Fin.cast hN.symm (Fin.cast hN (Fin.natAdd (m + m) i))) = q.color i
    simp
  have h := printedPreparedContourTerm_detPacket_tsum D hj g T hCov a e B W R q α hcolour
  change (∑' x : Fin (2 * (e.degree + 1)) → Position,
    (printedPreparedBareTerm a e).value (2 * (e.degree + 1))
      (fun i => (α i, JetMultiIndex.zero)) x * P x) = _ at h
  rw [← h]
  let E := Equiv.arrowCongr (finCongr hN) (Equiv.refl Position)
  rw [← E.tsum_eq]
  apply tsum_congr
  intro x
  have hE (i) : E x i = x (Fin.cast hN.symm i) := by simp [E, Equiv.arrowCongr_apply]
  have hα (i : Fin (m + m + (p + 1))) : α (Fin.cast hN i) = Fin.append b q.color i := by
    simp [α]
  have hK : (printedPreparedBareTerm a e).value (m + m + (p + 1))
      (fun i => (Fin.append b q.color i, JetMultiIndex.zero)) x =
        (printedPreparedBareTerm a e).value (2 * (e.degree + 1))
          (fun i => (α i, JetMultiIndex.zero)) (E x) := by
    have hx (i : Fin (m + m + (p + 1))) : E x (Fin.cast hN i) = x i := by simp [hE]
    simpa only [hx, hα] using bareKernel_value_cast hN (printedPreparedBareTerm a e)
      (fun i => (α i, JetMultiIndex.zero)) (E x)
  rw [printedPreparedContourOrderedRow, hK]
  have hB (i : Fin m) : E x (B i) = x (Fin.castAdd (p + 1) (Fin.castAdd m i)) := by simp [hE, B]
  have hW (i : Fin m) : E x (W i) = x (Fin.castAdd (p + 1) (Fin.natAdd m i)) := by simp [hE, W]
  have hR (i : Fin (p + 1)) : E x (R i) = x (Fin.natAdd (m + m) i) := by
    change E x (Fin.cast hN (Fin.natAdd (m + m) i)) = _
    rw [hE]
    simp
  simp only [P, B, W, Equiv.Perm.one_apply,
    hcolour, hR, hB, hW, hα, Fin.append_left, Fin.append_right, mul_assoc]
  rfl

/-- The raw lower-valence unary contour sum at every receiving
valence, including two and four, on the common physical translations.
The field rescaling and the receiving subtractions can be applied to
this same tested sum. -/
theorem printedPreparedContour_sum_lowerSector_physical (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (g : JetKernelOneStepPairingData chartCellFermi)
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (q : Probe j (2 * (d + 1))) :
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let hN : m + m + N = 2 * (e.degree + 1) := by dsimp [m, N]; omega
      let V (b : Fin (m + m) → Fin 4) (i : Fin (m + m + N)) :=
        ((Fin.append b q.color i, JetMultiIndex.zero), (0 : Position))
      (∑ i : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a e)).lowForm (2 * d) φ) =
        (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          ∑ b : Fin (m + m) → Fin 4, if PrintedPreparedBareOrdered (V b) then
            printedPreparedContourPhysicalChargeSlice D g a e (p := 2 * d + 1) q hN b else 0 := by
  obtain ⟨T, _, hCov, _⟩ := contourShell_pinnedMajorant g G a e
  intro φ m N hN V
  have H := printedPreparedContour_sum_lowerSector_lowForm D hj g G a e d hd q
  let F (v : Fin (m + m + N) → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then printedPreparedContourOrderedRow g a e φ 1 v else 0
  have hF : Summable F := H.1 1
  have hCharge := printedPreparedContour_orderedRow_chargeSum_of_summable D g a e q hF
  change (∑' v, F v) = ∑ b : Fin (m + m) → Fin 4,
    ∑' x : Fin (m + m + N) → Position, F (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i))
    at hCharge
  have hSpace : (∑' v, F v) = ∑ b : Fin (m + m) → Fin 4,
      if PrintedPreparedBareOrdered (V b) then
        printedPreparedContourPhysicalChargeSlice D g a e (p := 2 * d + 1) q hN b else 0 := by
    rw [hCharge]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (∑' x : Fin (m + m + N) → Position, if PrintedPreparedBareOrdered (V b) then
      printedPreparedContourOrderedRow g a e φ 1
        (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i)) else 0) = _
    split_ifs with hb
    · exact printedPreparedContour_orderedRow_chargePlacement D hj g T hCov a e q hN b
    · exact tsum_zero
  let rows (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then printedPreparedContourOrderedRow g a e φ π v else 0
  let C := ∑ b : Fin (m + m) → Fin 4, if PrintedPreparedBareOrdered (V b) then
    printedPreparedContourPhysicalChargeSlice D g a e (p := 2 * d + 1) q hN b else 0
  have hPerm : (∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, rows π v) =
      (N.factorial : ℂ) * ∑' v, F v :=
    printedPreparedContour_sum_retainedPermutations (m := m) g a e φ
  have hRaw := H.2
  rw [printedPreparedBare_orderedCoefficient] at hRaw
  change _ = (pairNormalization m / ((N.factorial : ℂ)^2 * (m.factorial : ℂ)^2)) *
    ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, rows π v at hRaw
  rw [hPerm, hSpace] at hRaw
  have hnf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  refine hRaw.trans ?_
  change (pairNormalization m / ((N.factorial : ℂ)^2 * (m.factorial : ℂ)^2)) *
    ((N.factorial : ℂ) * C) = (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) * C
  field_simp

end TiltedIsing.Impl.Reference.GMT17Printed
