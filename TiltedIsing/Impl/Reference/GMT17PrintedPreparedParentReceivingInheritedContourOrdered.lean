-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourFinite
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePacket
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedSum
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Ordered tested rows for a bare contour on a positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

private theorem contourShell_pinnedMajorant
    (g : JetKernelOneStepPairingData chartCellFermi)
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) :
    ∃ T : ℝ, 0 < T ∧ (∀ x y, ‖g.value x y‖ ≤ T ^ 2) ∧
      ∀ i : JetKernelOneStepCanonicalSelfIndex,
        let d := i.datum
        let pin : Fin d.external := ⟨0, by
          have hd := d.nonconstant
          change 2 ≤ d.external at hd
          omega⟩
        Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
          (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
          jetKernelOneStepCompleteMajorant d.family g.value
            (jetKernelOneStepMaskedInput d.family d.mask (fun _ => printedPreparedBareTerm a e))
            T (fun _ _ => 1) v.val) := by
  let gramNormedGroup := G.normedGroup
  let gramInnerSpace := G.innerSpace
  let A (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  have hA (l : JetLeg) : 0 ≤ A l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  let T := 1 + ∑ l, A l
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hA l)
  have hAT (l : JetLeg) : A l ≤ T :=
    (Finset.single_le_sum (f := A) (fun _ _ => hA _) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hCov (x y : JetLeg × Position) : ‖g.value x y‖ ≤ T ^ 2 := by
    rw [G.gram, sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((G.left_bound x).trans (hAT x.1))
        ((G.right_bound y).trans (hAT y.1)) (norm_nonneg _) hT.le)
  refine ⟨T, hT, hCov, fun i => ?_⟩
  exact jetWickPhysical_pinned_majorant_summable i.datum g G.left G.right κ 1 s
    c₁ cΓ T zero_lt_one G.kappa_nonneg G.scale_pos G.line_pos.le G.gram_pos
    hT.le G.gram G.left_bound G.right_bound G.line_summable G.line_bound
    (fun _ => printedPreparedBareTerm a e) (fun _ => printedPreparedBareTerm_finiteAt a e κ 1 s)

/-- The bare kernel, fast determinant and ordered probe in one complete
tuple. The black, white and retained blocks have their actual lengths. -/
@[expose] noncomputable def printedPreparedContourOrderedRow {R : ℝ} {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint) (φ : JetLowFamily R N)
    (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) : ℂ :=
  (printedPreparedBareTerm a e).value (m + m + N) (fun j => (v j).1) (fun j => (v j).2) *
    (jetKernelOneStepCovariance
      g.value
      (fun j => v (Fin.castAdd N j))).det *
    ∏ j : Fin N, φ.jetValue (π j) (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2

private theorem contourOrderedRow_reindex {R : ℝ} {m₁ m₂ N₁ N₂ : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (hm : m₁ = m₂) (hn : N₁ = N₂) (φ : JetLowFamily R N₂)
    (π : Equiv.Perm (Fin N₂)) (v : Fin (m₂ + m₂ + N₂) → JetLeg × Position) :
    let hc : m₁ + m₁ + N₁ = m₂ + m₂ + N₂ := by rw [hm, hn]
    let E := finCongr hn
    printedPreparedContourOrderedRow (m := m₁) g a e (fun j => φ (E j))
      (E.trans (π.trans E.symm)) (fun j => v (Fin.cast hc j)) =
      printedPreparedContourOrderedRow (m := m₂) g a e φ π v := by
  subst m₂ N₂
  simp [printedPreparedContourOrderedRow, finCongr]

private theorem contourMaskedRow_reindex {R : ℝ} {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint) (d : JetKernelOneStepColorDatum 1)
    (hm : d.pairs = m) (hn : d.external = N) (φ : JetLowFamily R N)
    (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :
    let hc : d.pairs + d.pairs + d.external = m + m + N := by rw [hm, hn]
    let E := finCongr hn
    let L := Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl (JetLeg × Position))
    printedPreparedBareMaskedRow d rfl
      (printedPreparedContourOrderedRow g a e (fun j => φ (E j)) (E.trans (π.trans E.symm))) (L v) =
      printedPreparedBareMaskedRow d hc (printedPreparedContourOrderedRow g a e φ π) v := by
  intro hc E L
  have hL : L v = fun j => v (Fin.cast hc j) := by
    funext j
    simp [L, Equiv.arrowCongr_apply]
  unfold printedPreparedBareMaskedRow
  rw [hL]
  change (if d.mask 0 (fun j => (v (Fin.cast hc ((d.family.words 0).get j))).1) then
    printedPreparedContourOrderedRow g a e (fun j => φ (E j)) (E.trans (π.trans E.symm))
      (fun j => v (Fin.cast hc j)) else 0) = _
  rw [contourOrderedRow_reindex g a e hm hn φ π v]

private theorem unaryContour_orderedRow_summable
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (g : JetKernelOneStepPairingData chartCellFermi)
    (a : ℝ) (e : BareEndpoint) (i : JetKernelOneStepCanonicalSelfIndex)
    (n : ℕ) (hn : i.datum.external = n + 2) (q : Probe j (n + 2))
    (T : ℝ) (hT : 0 < T)
    (hcov : ∀ l r, ‖g.value l r‖ ≤ T ^ 2)
    (hpin : let d := i.datum
      let pin : Fin d.external := ⟨0, by
        have h := d.nonconstant
        change 2 ≤ d.external at h
        omega⟩
      Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
        (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family
          g.value
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => printedPreparedBareTerm a e))
          T (fun _ _ => 1) v.val))
    (π : Equiv.Perm (Fin i.datum.external)) :
    let d := i.datum
    let φ := preparedParentCellProbe D q
    let ψ : JetLowFamily (chartCellSamplingRadius D j) d.external := fun j => φ (Fin.cast hn j)
    Summable (printedPreparedBareMaskedRow d rfl (printedPreparedContourOrderedRow g a e ψ π)) := by
  intro d φ ψ
  let m := d.pairs
  let K := printedPreparedBareTerm a e
  let E (j : Fin 1) : Even (d.family.words j).length := (d.length j).symm ▸ d.even j
  let P (v : Fin (m + m + d.external) → JetLeg × Position) :=
    ∏ j : Fin d.external, ψ.jetValue (π j)
      (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2
  let F (σ : Equiv.Perm (Fin m)) (v : Fin (m + m + d.external) → JetLeg × Position) :=
    jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) σ v
  have hφ := preparedParentCellProbe_summableFirst D hj q
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hn.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  have hpEq : Fin.cast hn.symm 0 = (⟨0, by
      have h := d.nonconstant
      change 2 ≤ d.external at h
      omega⟩ : Fin d.external) := Fin.ext rfl
  have hpin' : Summable (fun v : {v : Fin (m + m + d.external) → JetLeg × Position //
      (v (Fin.natAdd (m + m) (Fin.cast hn.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
    rw [hpEq]
    exact hpin
  have hS (σ : Equiv.Perm (Fin m)) : Summable (fun v => F σ v * P v) :=
    unary_packet_summable (m := m) hn d.family E g d.mask K T hT hcov ψ hψ hpin' π σ
  have hSum : Summable (fun v => ∑ σ : Equiv.Perm (Fin m),
      d.family.wickSign * (F σ v * P v)) :=
    summable_sum fun σ _ => (hS σ).mul_left _
  refine (hSum.mul_left (pairNormalization m)).congr fun v => ?_
  calc
    _ = pairNormalization m * ((∑ σ : Equiv.Perm (Fin m), d.family.wickSign * F σ v) * P v) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [show (∑ σ : Equiv.Perm (Fin m), d.family.wickSign * F σ v) = _ from
        unary_masked_wick_sum (m := m) (n := d.external) d.family K d.mask g.value v]
      let Q := d.mask 0 (fun j => (v ((d.family.words 0).get j)).1)
      let A := K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
        (jetKernelOneStepCovariance g.value (fun j => v (Fin.castAdd d.external j))).det
      change pairNormalization m * ((pairNormalization m * (if Q then A else 0)) * P v) =
        if Q then A * P v else 0
      by_cases hQ : Q
      · rw [ite_eq_left hQ, ite_eq_left hQ, ← mul_assoc, ← mul_assoc,
          pairNormalization_mul_self, one_mul]
      · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero, zero_mul, mul_zero]

private theorem contourUnary_lowForm (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (G : JetKernelOneStepPairingData chartCellFermi)
    {κ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl G κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) (i : JetKernelOneStepCanonicalSelfIndex) (n : ℕ)
    (hd : i.datum.external = n + 2) (q : Probe j (n + 2)) :
      let d := i.datum
      let m := d.pairs
      let g := G.value
      let K := printedPreparedBareTerm a e
      let φ := preparedParentCellProbe D q
      let ψ : JetLowFamily (chartCellSamplingRadius D j) d.external := fun j => φ (Fin.cast hd j)
      (JetKernel.oneStepCanonicalSelf G i K).lowForm n φ =
        (printedPreparedFibreFactor (n + 2) *
          printedPreparedFibreFactor (m + m + d.external) * pairNormalization m) *
          ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
            ∑' v : Fin (m + m + d.external) → JetLeg × Position,
              if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
                K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
                  (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det *
                  ∏ j : Fin d.external, ψ.jetValue (π j)
                    (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2
              else 0 := by
  obtain ⟨T, hT, hcov, hpin⟩ := contourShell_pinnedMajorant G S a e
  intro d m g K φ ψ
  let heven (j : Fin 1) : Even (d.family.words j).length := (d.length j).symm ▸ d.even j
  let P (π : Equiv.Perm (Fin d.external)) (v : Fin (m + m + d.external) → JetLeg × Position) :=
    ∏ j : Fin d.external, ψ.jetValue (π j)
      (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2
  let F (σ : Equiv.Perm (Fin m)) (v : Fin (m + m + d.external) → JetLeg × Position) :=
    jetWickMatchingTerm d.family g (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) σ v
  have hφ := preparedParentCellProbe_summableFirst D hj q
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hd.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  have hpin' : Summable (fun v : {v : Fin (m + m + d.external) → JetLeg × Position //
      (v (Fin.natAdd (m + m) (Fin.cast hd.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family g
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
    have hpEq : Fin.cast hd.symm 0 = (⟨0, by
        have hnn := d.nonconstant
        change 2 ≤ d.external at hnn
        omega⟩ : Fin d.external) := Fin.ext rfl
    rw [hpEq]
    exact hpin i
  have h := jetWick_output_wick_sum hd d.family d.nonconstant heven G d.mask
    (fun _ => K) T hT hcov ψ hψ hpin'
  have hψ_eq : (fun j => ψ (Fin.cast hd.symm j)) = φ := by
    funext j
    simp [ψ]
  rw [hψ_eq] at h
  change (JetKernel.oneStepMaskedContraction G d.family d.nonconstant heven d.mask
    (fun _ => K)).lowForm n φ = _
  refine h.trans ?_
  have hnorm : jetKernelOneStepDatumNormalization d.family =
      (d.external.factorial : ℂ) / ((m + m + d.external).factorial : ℂ) := by
    rw [jetKernelOneStepDatumNormalization, Fin.prod_univ_one,
      jetKernelOneStep_single_word_length d.family]
    rfl
  have hfac : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
  have hnorm' : (((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family) =
      printedPreparedFibreFactor (m + m + d.external) := by
    rw [hnorm, printedPreparedFibreFactor, show d.external.factorial = (n + 2).factorial by rw [hd]]
    field_simp
  have hs (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin m)) :
      Summable (fun v => F σ v * P π v) :=
    unary_packet_summable (m := m) hd d.family heven G d.mask K T hT hcov ψ hψ hpin' π σ
  let U (v : Fin (m + m + d.external) → JetLeg × Position) :=
    if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
      K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
        (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det
    else 0
  have hdet (v : Fin (m + m + d.external) → JetLeg × Position) :
      (∑ σ : Equiv.Perm (Fin m), d.family.wickSign * F σ v) = pairNormalization m * U v :=
    unary_masked_wick_sum (m := m) (n := d.external) d.family K d.mask g v
  have hsum (π : Equiv.Perm (Fin d.external)) :
      d.family.wickSign * (∑ σ : Equiv.Perm (Fin m), ∑' v, F σ v * P π v) =
        pairNormalization m * ∑' v, U v * P π v := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin m), ∑' v, (d.family.wickSign * F σ v) * P π v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun v => (mul_assoc _ _ _).symm
      _ = ∑' v, ∑ σ : Equiv.Perm (Fin m), (d.family.wickSign * F σ v) * P π v := by
        symm
        apply Summable.tsum_finsetSum
        intro σ _
        simpa only [mul_assoc] using (hs π σ).mul_left d.family.wickSign
      _ = _ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro v
        rw [← Finset.sum_mul, hdet, mul_assoc]
  have hU (π : Equiv.Perm (Fin d.external)) (v : Fin (m + m + d.external) → JetLeg × Position) :
      U v * P π v =
        if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
          K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
            (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det * P π v
        else 0 := by
    unfold U
    split_ifs <;> simp
  have hOut (π : Equiv.Perm (Fin d.external)) :
      (((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
        d.family.wickSign) * (∑ σ : Equiv.Perm (Fin m), ∑' v, F σ v * P π v) =
        (printedPreparedFibreFactor (m + m + d.external) * pairNormalization m) *
          ∑' v, U v * P π v := by
    rw [hnorm', mul_assoc, hsum π, mul_assoc]
  let b := printedPreparedFibreFactor (m + m + d.external) * pairNormalization m
  let c := printedPreparedFibreFactor (n + 2)
  change c * (∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
    ((((n + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
      d.family.wickSign) * ∑ σ : Equiv.Perm (Fin m), ∑' v, F σ v * P π v)) = _
  calc
    _ = c * (∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        (b * ∑' v, U v * P π v)) :=
      congrArg (c * ·) (Finset.sum_congr rfl fun π _ =>
        congrArg ((Equiv.Perm.sign π : ℂ) * ·) (hOut π))
    _ = (c * b) * ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        ∑' v, U v * P π v := by
      rw [mul_assoc c b]
      apply congrArg (c * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      ring
    _ = (c * b) * ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        ∑' v : Fin (m + m + d.external) → JetLeg × Position,
          if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
            K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
              (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))).det * P π v
          else 0 :=
      congrArg ((c * b) * ·) (Finset.sum_congr rfl fun π _ =>
        congrArg ((Equiv.Perm.sign π : ℂ) * ·) (tsum_congr (hU π)))
    _ = _ := congrArg (fun z : ℂ => z * _) (mul_assoc c _ _).symm

private theorem contour_maskedRow_summable (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (g : JetKernelOneStepPairingData chartCellFermi)
    {κ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) (i : JetKernelOneStepCanonicalSelfIndex) (m n : ℕ)
    (hm : i.datum.pairs = m) (hn : i.datum.external = n + 2)
    (q : Probe j (n + 2)) (π : Equiv.Perm (Fin (n + 2))) :
      let φ := preparedParentCellProbe D q
      let hc : i.datum.pairs + i.datum.pairs + i.datum.external = m + m + (n + 2) := by
        rw [hm, hn]
      Summable (printedPreparedBareMaskedRow i.datum hc (printedPreparedContourOrderedRow g a e φ π)) := by
  obtain ⟨T, hT, hcov, hpin⟩ := contourShell_pinnedMajorant g S a e
  intro φ hc
  let d := i.datum
  let ψ : JetLowFamily (chartCellSamplingRadius D j) d.external := fun j => φ (Fin.cast hn j)
  let E := finCongr hn
  let σ : Equiv.Perm (Fin d.external) := E.trans (π.trans E.symm)
  have hS := unaryContour_orderedRow_summable D hj g a e i n hn q T hT hcov (hpin i) σ
  change Summable (printedPreparedBareMaskedRow d rfl (printedPreparedContourOrderedRow g a e ψ σ)) at hS
  let L := Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl (JetLeg × Position))
  refine (L.summable_iff.mpr hS).congr fun v => ?_
  exact contourMaskedRow_reindex g a e d hm hn φ π v

private theorem contour_lowForm_eq_maskedRows (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (g : JetKernelOneStepPairingData chartCellFermi)
    {κ s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) (i : JetKernelOneStepCanonicalSelfIndex) (m n : ℕ)
    (hm : i.datum.pairs = m) (hn : i.datum.external = n + 2)
    (q : Probe j (n + 2)) :
      let φ := preparedParentCellProbe D q
      let hc : i.datum.pairs + i.datum.pairs + i.datum.external = m + m + (n + 2) := by
        rw [hm, hn]
      (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a e)).lowForm n φ =
        (printedPreparedFibreFactor (n + 2) * printedPreparedFibreFactor (m + m + (n + 2)) *
          pairNormalization m) *
          ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
            ∑' v, printedPreparedBareMaskedRow i.datum hc
              (printedPreparedContourOrderedRow g a e φ π) v := by
  intro φ hc
  let d := i.datum
  let ψ : JetLowFamily (chartCellSamplingRadius D j) d.external := fun j => φ (finCongr hn j)
  have Hraw := contourUnary_lowForm D hj g S a e i n hn q
  change _ = (printedPreparedFibreFactor (n + 2) *
      printedPreparedFibreFactor (d.pairs + d.pairs + d.external) * pairNormalization d.pairs) *
      ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        ∑' v, printedPreparedBareMaskedRow d rfl (printedPreparedContourOrderedRow g a e ψ π) v at Hraw
  rw [Hraw]
  have hFactor : (printedPreparedFibreFactor (n + 2) *
      printedPreparedFibreFactor (d.pairs + d.pairs + d.external) * pairNormalization d.pairs) =
      printedPreparedFibreFactor (n + 2) * printedPreparedFibreFactor (m + m + (n + 2)) *
        pairNormalization m := by rw [hc, hm]
  rw [hFactor]
  apply congrArg (fun x : ℂ => (printedPreparedFibreFactor (n + 2) *
    printedPreparedFibreFactor (m + m + (n + 2)) * pairNormalization m) * x)
  let E := finCongr hn
  refine Fintype.sum_equiv E.permCongr _ _ fun σ => ?_
  change (Equiv.Perm.sign σ : ℂ) * (∑' v, printedPreparedBareMaskedRow d rfl
    (printedPreparedContourOrderedRow g a e ψ σ) v) =
      (Equiv.Perm.sign (E.permCongr σ) : ℂ) * (∑' v, printedPreparedBareMaskedRow d hc
        (printedPreparedContourOrderedRow g a e φ (E.permCongr σ)) v)
  simp only [Equiv.Perm.sign_permCongr]
  apply congrArg ((Equiv.Perm.sign σ : ℂ) * ·)
  let L := Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl (JetLeg × Position))
  rw [← L.tsum_eq]
  apply tsum_congr
  intro v
  have hσ : E.trans ((E.permCongr σ).trans E.symm) = σ := by ext j; simp [Equiv.permCongr]
  have he := contourMaskedRow_reindex g a e d hm hn φ (E.permCongr σ) v
  change printedPreparedBareMaskedRow d rfl
    (printedPreparedContourOrderedRow g a e ψ (E.trans ((E.permCongr σ).trans E.symm))) (L v) = _ at he
  rw [hσ] at he
  exact he

/-- The actual lower-valence unary contour sector sums to a single
ordered determinant and the signed retained packet assignments. Both
finite multiplicities arise on the common tuple, with its absolute
summability supplied by the shell Gram and line bounds. -/
theorem printedPreparedContour_sum_lowerSector_lowForm (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (g : JetKernelOneStepPairingData chartCellFermi)
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (q : Probe j (2 * d + 2)) :
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let f := m + m + N
      let F (π : Equiv.Perm (Fin N)) (v : Fin f → JetLeg × Position) :=
        if PrintedPreparedBareOrdered v then printedPreparedContourOrderedRow g a e φ π v else 0
      (∀ π : Equiv.Perm (Fin N), Summable (F π)) ∧
      (∑ i : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a e)).lowForm (2 * d) φ) =
        (printedPreparedFibreFactor N * printedPreparedFibreFactor f * pairNormalization m *
          (f.choose N : ℂ) * ((m + m).choose m : ℂ)) *
          ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v := by
  intro φ m N f F
  let S := JetKernelOneStepSelections (fun _ : Fin 1 => 2 * e.degree + 2) (fun _ => N)
  let I (s : S) := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2 * e.degree) (fun _ => N) s
  let E := unarySectorEquiv e d hd
  let i (s : S) (b : I s) := E ⟨s, b⟩
  let C := printedPreparedFibreFactor N * printedPreparedFibreFactor f * pairNormalization m
  have hf : 2 * e.degree + 2 = f := by dsimp [f, m, N]; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have he : Even (2 * e.degree + 2) := ⟨e.degree + 1, by omega⟩
  have hdeg (s : S) (b : I s) := (i s b).degrees hd
  have hc (s : S) (b : I s) : (i s b).val.datum.pairs + (i s b).val.datum.pairs +
      (i s b).val.datum.external = f := by rw [(hdeg s b).1, (hdeg s b).2]
  let M (s : S) (b : I s) (π : Equiv.Perm (Fin N)) :=
    printedPreparedBareMaskedRow (i s b).val.datum (hc s b) (printedPreparedContourOrderedRow g a e φ π)
  have htest (s : S) (b : I s) :
      (JetKernel.oneStepCanonicalSelf g (i s b).val (printedPreparedBareTerm a e)).lowForm (2 * d) φ =
      C * ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, M s b π v :=
    contour_lowForm_eq_maskedRows D hj g G a e (i s b).val m (2 * d) (hdeg s b).2 (hdeg s b).1 q
  have hM (s : S) (b : I s) (π : Equiv.Perm (Fin N)) : Summable (M s b π) :=
    contour_maskedRow_summable D hj g G a e (i s b).val m (2 * d) (hdeg s b).2 (hdeg s b).1 q π
  have hmask (s : S) (π : Equiv.Perm (Fin N)) (v : Fin f → JetLeg × Position) :
      (∑ b : I s, M s b π v) = ((m + m).choose m : ℂ) * F π v := by
    let db (b : I s) := jetKernelOneStepDatumOfFiber (by decide : 0 < 1)
      (fun _ => 2 * e.degree) (fun _ => N) s b
    have hdb (b : I s) : (db b).pairs + (db b).pairs + (db b).external = f := by
      have H := unarySectorEquiv_datum e d hd ⟨s, b⟩
      exact (congrArg (fun k : JetKernelOneStepColorDatum 1 => k.pairs + k.pairs + k.external) H.symm).trans
        (hc s b)
    calc
      _ = ∑ b : I s, printedPreparedBareMaskedRow (db b) (hdb b)
          (printedPreparedContourOrderedRow g a e φ π) v :=
        Finset.sum_congr rfl fun b _ => bareMaskedRow_datum_congr _ _
          (unarySectorEquiv_datum e d hd ⟨s, b⟩) _ _ _ _
      _ = if PrintedPreparedBareOrdered v then
          ((m + m).choose m : ℂ) * printedPreparedContourOrderedRow g a e φ π v else 0 := by
        have H := printedPreparedBare_sum_orderedMasks s hf hN he (fun j => (v j).1)
          (printedPreparedContourOrderedRow g a e φ π v)
        simpa only [printedPreparedBareMaskedRow, PrintedPreparedBareOrdered, db] using H
      _ = _ := by unfold F; split_ifs <;> simp
  have hcard : Fintype.card S = f.choose N := by
    unfold S
    rw [jetKernelOneStepSelections_card, Fin.prod_univ_one]
    rw [hf]
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.choose_pos (by dsimp [f]; omega))
  have hC : ((m + m).choose m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show m ≤ m + m by omega)).ne'
  refine ⟨fun π => ?_, ?_⟩
  · have hFinite : Summable (fun v => ∑ b : I s₀, M s₀ b π v) :=
      summable_sum fun b _ => hM s₀ b π
    refine (hFinite.mul_left (((m + m).choose m : ℂ)⁻¹)).congr fun v => ?_
    rw [hmask, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  have hsum (s : S) :
      (∑ b : I s, ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, M s b π v) =
        ((m + m).choose m : ℂ) * ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun b _ => hM s b π)]
    simp_rw [hmask, tsum_mul_left]
    ring
  rw [← E.sum_comp, Fintype.sum_sigma]
  change (∑ s : S, ∑ b : I s,
    (JetKernel.oneStepCanonicalSelf g (i s b).val (printedPreparedBareTerm a e)).lowForm (2 * d) φ) = _
  calc
    _ = ∑ s : S, C * (((m + m).choose m : ℂ) *
        ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      calc
        _ = ∑ b : I s, C * ∑ π : Equiv.Perm (Fin N),
            (Equiv.Perm.sign π : ℂ) * ∑' v, M s b π v :=
          Finset.sum_congr rfl fun b _ => htest s b
        _ = _ := by rw [← Finset.mul_sum, hsum]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      dsimp only [C]
      ring

end TiltedIsing.Impl.Reference.GMT17Printed
