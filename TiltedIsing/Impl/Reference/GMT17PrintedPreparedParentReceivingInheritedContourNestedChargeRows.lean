-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedTested
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import Mathlib.Tactic

/-! # Fast charge rows of the nested shell-one contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The chart row on one original contour word, with the two fast blocks
in shell order followed by the final ordered probe. -/
@[expose] noncomputable def printedPreparedNestedContourRow {p₀ p₁ N : ℕ}
    (g₀ g₁ : JetKernelOneStepPairingData chartCellFermi)
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (q : Probe 2 N)
    (v : Fin (p₀ + p₀ + (p₁ + p₁ + N)) → JetLeg × Position) : ℂ :=
  let v₁ (i : Fin (p₁ + p₁ + N)) := v (Fin.natAdd (p₀ + p₀) i)
  let b₀ (i : Fin (p₀ + p₀)) := v (Fin.castAdd (p₁ + p₁ + N) i)
  let b₁ (i : Fin (p₁ + p₁)) := v₁ (Fin.castAdd N i)
  let p := preparedParentCellProbe D q
  if PrintedPreparedBareOrdered (m := p₀) v ∧ PrintedPreparedBareOrdered (m := p₁) v₁ then
    (printedPreparedBareTerm a e).value (p₀ + p₀ + (p₁ + p₁ + N)) (fun i => (v i).1) (fun i => (v i).2) *
      (jetKernelOneStepCovariance (q := p₀) g₀.value b₀).det *
      (jetKernelOneStepCovariance (q := p₁) g₁.value b₁).det *
      ∏ i : Fin N, p.jetValue i (v₁ (Fin.natAdd (p₁ + p₁) i)).1 (v₁ (Fin.natAdd (p₁ + p₁) i)).2
  else 0

private def nestedContourAppend (p₀ p₁ N : ℕ) (X : Type*) :
    (Fin N → X) × ((Fin (p₀ + p₀) → X) × (Fin (p₁ + p₁) → X)) ≃ (Fin (p₀ + p₀ + (p₁ + p₁ + N)) → X) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv (p₁ + p₁) N)).trans (Fin.appendEquiv (p₀ + p₀) (p₁ + p₁ + N))))

private theorem nestedContourRow_append {p₀ p₁ N : ℕ}
    (g₀ g₁ : JetKernelOneStepPairingData chartCellFermi)
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (q : Probe 2 N)
    (p : (Fin N → JetLeg × Position) ×
      ((Fin (p₀ + p₀) → JetLeg × Position) × (Fin (p₁ + p₁) → JetLeg × Position))) :
    printedPreparedNestedContourRow (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e q (nestedContourAppend p₀ p₁ N _ p) =
      (printedPreparedUnaryDirectedRow (m := p₀) g₀ (printedPreparedBareTerm a e)
          (Fin.append p.2.2 p.1) p.2.1 *
        (if PrintedPreparedBareOrdered (m := p₁) (Fin.append p.2.2 p.1)
          then (jetKernelOneStepCovariance (q := p₁) g₁.value p.2.2).det else 0)) *
        ∏ i, (preparedParentCellProbe D q).jetValue i (p.1 i).1 (p.1 i).2 := by
  let v₁ := Fin.append p.2.2 p.1
  let v := Fin.append p.2.1 v₁
  let P := PrintedPreparedBareOrdered (m := p₀) v
  let Q := PrintedPreparedBareOrdered (m := p₁) v₁
  let K := (printedPreparedBareTerm a e).value (p₀ + p₀ + (p₁ + p₁ + N)) (fun i => (v i).1) (fun i => (v i).2)
  let B₀ := (jetKernelOneStepCovariance (q := p₀) g₀.value p.2.1).det
  let B₁ := (jetKernelOneStepCovariance (q := p₁) g₁.value p.2.2).det
  let T := ∏ i, (preparedParentCellProbe D q).jetValue i (p.1 i).1 (p.1 i).2
  have hv : nestedContourAppend p₀ p₁ N _ p = v := rfl
  rw [hv]
  unfold printedPreparedNestedContourRow printedPreparedUnaryDirectedRow printedPreparedUnaryFixedSiteRow
  dsimp only
  simp only [v, v₁, Fin.append_left, Fin.append_right]
  change (if P ∧ Q then K * B₀ * B₁ * T else 0) =
    ((if P then K * B₀ else 0) * (if Q then B₁ else 0)) * T
  by_cases hp : P <;> by_cases hq : Q <;>
    simp only [hp, hq, and_true, and_false, ite_true, ite_false, zero_mul, mul_zero]

/-- The actual shell-one top-then-inner readout on a single packed word.
The joint series remains summable before either fast charge sum is taken. -/
theorem printedPreparedContour_nestedFast_lowForm_packed (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) {p₀ p₁ d : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hVal : p₀ + p₀ + (p₁ + p₁ + 2 * (d + 1)) = 2 * (e.degree + 1))
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let M := p₁ + p₁ + N
    let O := printedPreparedTopOutput D a
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let F := printedPreparedNestedContourRow (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e q
    let c := (pairNormalization p₁ / (p₁.factorial : ℂ)^2) *
      (pairNormalization p₀ / (p₀.factorial : ℂ)^2)
    Summable F ∧
      (∑ j : PrintedPreparedUnaryValences (p₀ + p₀ + M - 2) M,
        ∑ i : PrintedPreparedUnaryValences (M - 2) N,
        (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d)
          (preparedParentCellProbe D q)) = printedPreparedFibreFactor N * c * ∑' v, F v := by
  intro N M O g₀ s g₁ F c
  have hs := printedPreparedContour_nestedFast_jointTest_summable D a w z hz e hVal q
  have ht := printedPreparedContour_nestedFast_lowForm_jointTsum D a w z hz e hp₀ hp₁ hVal q
  let E := nestedContourAppend p₀ p₁ N (JetLeg × Position)
  have h (p) := nestedContourRow_append (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e q p
  exact ⟨E.summable_iff.mp (hs.congr (fun p => (h p).symm)),
    ht.trans (congrArg ((printedPreparedFibreFactor N * c) * ·) ((tsum_congr (fun p => (h p).symm)).trans (E.tsum_eq F)))⟩

/-- In a mixed contour only the two blocks of fast colours remain free. The
bare endpoint has zero derivative labels and the probe fixes the final
colours before the spatial sum is moved to the physical anchor. -/
theorem printedPreparedNestedContourRow_tsum_colors {p₀ p₁ N : ℕ}
    (g₀ g₁ : JetKernelOneStepPairingData chartCellFermi)
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (q : Probe 2 N)
    (hF : Summable (printedPreparedNestedContourRow (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e q)) :
    let F := printedPreparedNestedContourRow (p₀ := p₀) (p₁ := p₁) g₀ g₁ D a e q
    (∑' v, F v) =
      ∑ b₀ : Fin (p₀ + p₀) → Fin 4, ∑ b₁ : Fin (p₁ + p₁) → Fin 4, ∑' x : Fin (p₀ + p₀ + (p₁ + p₁ + N)) → Position,
        F (fun i => ((Fin.append b₀ (Fin.append b₁ q.color) i, JetMultiIndex.zero), x i)) := by
  classical
  intro F
  let M := p₀ + p₀ + (p₁ + p₁ + N)
  let E : ((Fin M → JetLeg) × (Fin M → Position)) ≃ (Fin M → JetLeg × Position) :=
    ⟨fun p i => (p.1 i, p.2 i), fun p => (fun i => (p i).1, fun i => (p i).2),
      fun _ => rfl, fun _ => rfl⟩
  let C₀ := Fin (p₀ + p₀) → Fin 4
  let C₁ := Fin (p₁ + p₁) → Fin 4
  let L (b : C₀ × C₁) (i : Fin M) : JetLeg :=
    (Fin.append b.1 (Fin.append b.2 q.color) i, JetMultiIndex.zero)
  have hL : Function.Injective L := by
    intro b c he
    apply Prod.ext
    · funext i
      simpa only [L, Fin.append_left] using congrArg Prod.fst (congrFun he (Fin.castAdd (p₁ + p₁ + N) i))
    · funext i
      simpa only [L, Fin.append_left, Fin.append_right] using
        congrArg Prod.fst (congrFun he (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i)))
  have hZero (l : Fin M → JetLeg) (hl : l ∉ Set.range L) (x : Fin M → Position) :
      F (E (l, x)) = 0 := by
    by_cases hj : ∀ i, (l i).2 = JetMultiIndex.zero
    · let r (i : Fin N) := Fin.natAdd (p₀ + p₀) (Fin.natAdd (p₁ + p₁) i)
      have hc : ∃ i : Fin N, q.color i ≠ (l (r i)).1 := by
        by_contra! hom
        apply hl
        refine ⟨(fun i => (l (Fin.castAdd (p₁ + p₁ + N) i)).1, fun i => (l (Fin.natAdd (p₀ + p₀) (Fin.castAdd N i))).1), ?_⟩
        funext i
        refine Fin.addCases ?_ (fun j => Fin.addCases ?_ ?_ j) i
        · intro k
          exact Prod.ext (by simp only [L, Fin.append_left]) (hj _).symm
        · intro k
          exact Prod.ext (by simp only [L, Fin.append_left, Fin.append_right]) (hj _).symm
        · intro k
          exact Prod.ext (by simpa only [L, Fin.append_right] using hom k) (hj _).symm
      obtain ⟨i, hi⟩ := hc
      have hp := bareOrdered_packet_wrongColor D q i _ (x (r i)) hi
      have hz : (preparedParentCellProbe D q).jetValue i (l (r i)) (x (r i)) = 0 := by
        rw [show l (r i) = (_, JetMultiIndex.zero) from Prod.ext rfl (hj _)]
        exact hp
      have hprod : (∏ i, (preparedParentCellProbe D q).jetValue i (l (r i)) (x (r i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      unfold F printedPreparedNestedContourRow
      dsimp only
      split_ifs
      · change _ * (∏ i, (preparedParentCellProbe D q).jetValue i (l (r i)) (x (r i))) = 0
        rw [hprod, mul_zero]
      · rfl
    · have hk : (printedPreparedBareTerm a e).value M l x = 0 := by
        change (if printedBareAddress (fun i => chartCellSite (l i).1 (x i)) = e then
          (chartCellBare a).value M l x else 0) = 0
        simp [chartCellBare, hj]
      unfold F printedPreparedNestedContourRow
      dsimp only
      split_ifs
      · change (printedPreparedBareTerm a e).value M l x * _ * _ * _ = 0
        rw [hk, zero_mul, zero_mul, zero_mul]
      · rfl
  have hE : Summable (F ∘ E) := hF.comp_injective E.injective
  rw [← E.tsum_eq F]
  change (∑' p, (F ∘ E) p) = _
  rw [hE.tsum_prod' hE.prod_factor, tsum_fintype]
  let A (l : Fin M → JetLeg) := ∑' x : Fin M → Position, (F ∘ E) (l, x)
  change (∑ l, A l) = ∑ b₀ : C₀, ∑ b₁ : C₁, A (L (b₀, b₁))
  rw [← Fintype.sum_prod_type (f := fun b : C₀ × C₁ => A (L b))]
  calc
    _ = ∑ l ∈ Finset.univ.image L, A l := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => ?_)
      have hn : l ∉ Set.range L := fun ⟨b, hb⟩ => hl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
      simp only [A, Function.comp_apply, hZero l hn, tsum_zero]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hL h)

end TiltedIsing.Impl.Reference.GMT17Printed
