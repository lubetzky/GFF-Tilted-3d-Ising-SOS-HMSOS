-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreeEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePairingBranch

import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart

/-! # A common sine branching envelope after the signed displacements

The primitive component estimate sums the signed displacements at each
complete label. Its resulting positive colour profiles can then be summed
over the ordered tuples and the counted Wick data.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem item4_joinedPretrim_finSum_le {p : Fin 2 → ℝ × ℝ} {I : Type}
    [Fintype I] (K : I → JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s) :
    (wickJoinedReweight (JetKernel.finSum K) κ s).pretrimNorm κ b s ≤
      ∑ i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
  have h : wickJoinedReweight (JetKernel.finSum K) κ s =
      JetKernel.finSum (fun i => wickJoinedReweight (K i) κ s) := by
    apply JetKernel.ext_value
    funext n l x
    simp only [wickJoinedReweight, JetKernel.finSum, Finset.mul_sum]
  simp_rw [JetKernel.pretrimNorm_eq_normAt_sqrt_two _ κ b s]
  rw [h]
  exact JetKernel.finSum_normAt_le _ _ _ _ (by positivity)

/-- The literal prepared sine datum is bounded by the product of the
common, component-summed masses on its actual complete child masks.
The signed displacement sum occurs inside the component estimate. -/
theorem KernelChart.item4_sineBranch_pretrim_le_of_colorProfile [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : KernelChart) (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1))
        (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
        JetSamplingKernel.Valid D.shell (j + 2) →
        ∀ {b s c₁ cΓ radius a₀ : ℝ},
        ∀ (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ),
          S.HasDisplacementBound radius → 0 ≤ radius → s = infraredScale D.shell (j + 1) →
          0 < b → (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
          let ζ := 1 + KernelChart.z H
          ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) ≤ a₀ →
          ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
            (ch : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (m : Fin (r + 2) → ℝ),
            (∀ i, (∑ u : sineAddressComponents (ch i),
              ∑ l : Fin (d.degree i + 2) → JetLeg,
                if jetKernelOneStepWordColorMask (d.color i) l then
                  sineBranchDegreeWeight b s (d.degree i + 2) *
                    D.sineInputChargedSlice H R (ch i) u κ s radius l else 0) ≤ m i) →
            let U := D.rootInput H (R.insert (D.oldLocal H))
            let o := (JetKernel.oneStepColorContraction (rescalePairing g ζ) (r + 2) d
              (fun i => U.term (ch i))).smul ((r + 2).factorial : ℂ)⁻¹
            (wickJoinedReweight o κ s).pretrimNorm κ b s ≤ ENNReal.ofReal
              (sineBranchWeight d a₀ (Real.sqrt cΓ / b) (c₁ / cΓ) * ∏ i, m i) := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_canonicalPretrim_le_of_pairing
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hk D hD j H R g hv b s c₁ cΓ radius a₀ S hS hr hs hb hR hline ζ hζ ha r d ch m hm U o
  let I (i : Fin (r + 2)) := sineAddressComponents (ch i)
  let Q (u : (i : Fin (r + 2)) → I i) :=
    ((JetKernel.oneStepColorContraction g (r + 2) d (fun i => D.sineInputComponent H R (ch i) (u i))).smul
      ((r + 2).factorial : ℂ)⁻¹).normalize ζ
  let G (i : Fin (r + 2)) (u : I i) := ∑ l : Fin (d.degree i + 2) → JetLeg,
    if jetKernelOneStepWordColorMask (d.color i) l then
      sineBranchDegreeWeight b s (d.degree i + 2) * D.sineInputChargedSlice H R (ch i) u κ s radius l
    else 0
  have hG i u : 0 ≤ G i u := by
    apply Finset.sum_nonneg
    intro l _
    split_ifs
    · exact mul_nonneg (by unfold sineBranchDegreeWeight; positivity [S.scale_pos])
        (D.sineInputChargedSlice_nonneg H R (ch i) u κ s radius hr l)
    · exact le_rfl
  have hle : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
    le_mul_of_one_le_right hκ.le (by norm_num)
  have ho : o = JetKernel.finSum Q := by
    let Uold := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    have hprepare (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
        U.term i = (Uold.term i).normalize ζ := by
      rcases i with i | i | i | i
      · apply JetKernel.ext_value
        funext n l x
        change (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).value n l x =
          ζ⁻¹ ^ (n / 2) * ((ζ⁻¹)⁻¹ ^ (n / 2) *
            (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).value n l x)
        rw [inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul]
      · rfl
      · rfl
      · rfl
    dsimp only [o]
    simp only [hprepare]
    have he := D.sinePreparedBranch_eq_componentSum_of_pairing hD H R g d ch
      (S.lowerRate hκ.le hle) hb hR hζ
    refine he.trans ?_
    apply JetKernel.ext_value
    funext n l x
    simp only [JetKernel.finSum, Q, JetKernel.smul, JetKernel.normalize]
    apply Finset.sum_congr rfl
    intro u _
    ring
  let w := sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)
  let w' := sineBranchWeight d a₀ (Real.sqrt cΓ / b) (c₁ / cΓ)
  have ha₀ : 0 ≤ 1 / Real.sqrt (2 * ‖ζ‖) := by positivity
  have hw : 0 ≤ w := by dsimp [w, sineBranchWeight]; positivity [S.line_pos, S.gram_pos]
  have hw' : w ≤ w' := by
    unfold w w' sineBranchWeight
    gcongr <;> positivity [S.line_pos, S.gram_pos]
  rw [ho]
  calc
    _ ≤ ∑ u, (wickJoinedReweight (Q u) κ s).pretrimNorm κ b s :=
      item4_joinedPretrim_finSum_le Q κ b s S.scale_pos.le
    _ ≤ ∑ u : (i : Fin (r + 2)) → I i, ENNReal.ofReal (w * ∏ i, G i (u i)) := by
      apply Finset.sum_le_sum
      intro u _
      exact hbound κ hκ hk D H R g hv S hS hr hs hb hR hline d ch u ζ hζ
    _ = ENNReal.ofReal (w * ∏ i, ∑ u, G i u) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg hw
        (Finset.prod_nonneg fun i _ => hG i (u i))), ← Finset.mul_sum, ← Fintype.prod_sum G]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul hw' (Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg (fun u _ => hG i u)) (fun i _ => hm i))
        (Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun u _ => hG i u))) (hw.trans hw')

/-- Sum the common sine bound over all arities and ordered child tuples.
The complete-colour partition is performed at each child degree, before
applying the occurrence and sibling factorial bound. -/
theorem item4_sineBranchEnvelope_sum_of_colorProfile {I : Type}
    (A : I → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
    (C : (i : I) → (n : ℕ) → (Fin (n + 2) → Bool) → ℝ)
    (hC : ∀ i n b, 0 ≤ C i n b) (hCs : ∀ i n, (∑ b, C i n b) ≤ A i n)
    {a τ lam m : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) (hm : 0 ≤ m) (hsmall : lam * m ≤ 1)
    (hMass : (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m) :
    let w := fun t : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I) =>
      sineBranchWeight t.2.1 a τ lam * ∏ i, C (t.2.2 i) (t.2.1.degree i) (t.2.1.color i)
    Summable w ∧ (∑' t, w t) ≤ 2 * lam * m ^ 2 := by
  intro w
  have hw t : 0 ≤ w t := by
    unfold w
    exact mul_nonneg (by unfold sineBranchWeight; positivity)
      (Finset.prod_nonneg fun i _ => hC _ _ _)
  refine item4_branchEnvelope_sum_of_tuple (fun i => ENNReal.ofReal (∑' n, A i n))
    lam m hlam hm hsmall hMass w hw ?_
  intro k ch
  let F (d : JetKernelOneStepColorDatum (k + 2)) := ∏ i, C (ch i) (d.degree i) (d.color i)
  have hF d : 0 ≤ F d := Finset.prod_nonneg fun i _ => hC _ _ _
  have hP d e S :
      (∑ b : JetKernelOneStepColorFiber d e S, F (jetKernelOneStepDatumOfFiber (by omega) d e S b)) ≤
        ∏ i, A (ch i) (d i) := item4_colorFiber_product_le d e S
      (fun i => C (ch i) (d i)) (fun i => hC _ _) (fun i => A (ch i) (d i)) (fun i => hCs _ _)
  have hprod := ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := fun i => ∑' n, A (ch i) n) (fun i _ => tsum_nonneg (hA (ch i)))
  rw [← hprod, ← ENNReal.ofReal_mul (by positivity)]
  simpa only [show k + 2 - 1 = k + 1 by omega] using sineBranchWeight_tsum_le_of_partition
    (by omega : 2 ≤ k + 2) a τ lam ha hτ hlam hreserve
    (fun i => A (ch i)) (fun i => hA (ch i)) (fun i => hAs (ch i)) F hF hP

end TiltedIsing.Impl.RG.Packet3
