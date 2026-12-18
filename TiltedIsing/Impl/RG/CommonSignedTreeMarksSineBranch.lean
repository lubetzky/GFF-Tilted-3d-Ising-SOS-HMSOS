-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchMass

import Mathlib.Tactic

/-! # Propagation of one marked child through a positive sine shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Pool used to evaluate marked tuples. The original addresses and the
individual marked occurrences are kept disjoint. -/
@[expose] def KernelRoots.withMarked {p} (R : KernelRoots p) {M : Type}
    (K : M → JetKernel p) : KernelRoots p :=
  ⟨R.Ix ⊕ M, Sum.elim R.term K, Sum.elim R.initialR (fun _ => true)⟩

/-- At positive depth, the original three prepared local addresses
remain ordinary. Only an occurrence in the propagated family can be
the distinguished child. -/
@[expose] def markPreparedOrdinary {I M : Type} :
    Unit ⊕ Unit ⊕ Unit ⊕ I → Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M)
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl i)) => .inr (.inr (.inl i))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr (.inl i)))

@[expose] def markPreparedDistinguished {I M : Type} (i : M) :
    Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M) :=
  .inr (.inr (.inr (.inr i)))

/-- The signed branch uses the chart's canonical color datum and
prepared covariance, with the original sibling factorial. -/
@[expose] noncomputable def KernelChart.sineMarkedBranch
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {M : Type} (K : M → JetKernel D.p)
    (a : SingleMarkBranchIx (Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) M) : JetKernel D.p :=
  let Q := R.withMarked K
  let U := D.rootInput H (Q.insert (D.oldLocal H))
  let f : Fin (a.1 + 2) → U.Ix :=
    singleMarkChildren markPreparedOrdinary markPreparedDistinguished a.2.2.1 a.2.2.2.1 a.2.2.2.2
  (U.contract (D.pair H)).term (.inr (.inr ⟨a.1, a.2.1, f⟩))

/-- A positive-shell branching sum with a single propagated mark.
The ordinary split activity must be small. The direction is charged
linearly with no smallness condition on its mass. The two bounds
use the same terms before and after the fixed spatial trim. -/
theorem KernelChart.sineMarkedBranch_joinedMass_of_splitBudget (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        {I : Type} (K : I → JetKernel D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ),
          S.HasDisplacementBound radius → 0 ≤ radius →
          s = infraredScale D.shell (j + 1) → 1 ≤ b →
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              (a.elim 1 (fun _ => radius) * s ^ l.2.order) *
              (b.elim 1 (fun _ => radius) * s ^ m.2.order)) →
          let ζ := 1 + KernelChart.z H
          ζ ≠ 0 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          let J := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
          let F (a : J) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
          ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i, wickJoinedNormAt (K i) κ b s) ≤ ENNReal.ofReal m →
          let t := infraredScale D.shell (j + 2)
          let B (a : SingleMarkBranchIx J I) := D.sineMarkedBranch H R K a
          (∑' a, (wickJoinedReweight (B a) κ s).pretrimNorm κ b s) ≤
            ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) ∧
          (∑' a, wickJoinedNormAt (D.rem (j + 2) (B a)) κ b t) ≤
            ENNReal.ofReal (C * (c₁ / cΓ) * x * m) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap₁, hcap₁, htuple⟩ := KernelChart.sinePreparedBranch_tuple_pretrimMass_le_of_joined
  obtain ⟨cap₂, hcap₂, htrim⟩ := D.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt hD
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ (hκcap.trans (min_le_right _ _))
  refine ⟨2 * C, by positivity, ?_⟩
  intro j H R I K hvalid s c₁ cΓ radius b S hS hr hs hb hline ζ hζ hreserve J F x m hx hm hsmall
    hR hF hK t B
  let Q := R.withMarked K
  let V := ((Q.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
  let FQ (a : Unit ⊕ Unit ⊕ Unit ⊕ Q.Ix) :=
    ∑ u : sineAddressComponents a, D.sineInputActivity H Q a u κ b s radius
  have hQ (a : Q.Ix) : wickJoinedNormAt (Q.term a) κ b s < ⊤ := by
    cases a with
    | inl i => exact hR i
    | inr i => exact (ENNReal.le_tsum i).trans_lt (hK.trans_lt ENNReal.ofReal_lt_top)
  have hO (a : J) : FQ (markPreparedOrdinary a) = F a := by
    rcases a with u | u | u | a <;> rfl
  have hM (i : I) : FQ (markPreparedDistinguished i) = wickJoinedNormAt (K i) κ b s := by
    change (∑ u : Unit, D.sineInputActivity H Q (markPreparedDistinguished i) u κ b s radius) = _
    rw [Fintype.sum_unique, D.sineInputActivity_eq_joined_of_none H Q (markPreparedDistinguished i)
      () κ b s radius (zero_lt_one.trans_le hb) S.scale_pos hQ rfl]
    rfl
  have hU (i : V.Ix) :
      (D.rootInput H (Q.insert (D.oldLocal H))).term i = (V.term i).normalize ζ := by
    rcases i with u | u | u | i
    · apply JetKernel.ext_value
      funext n l y
      change _ = (((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹).normalize ζ).value n l y
      simp only [JetKernel.normalize, inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ,
        one_pow, one_mul]
      rfl
    · rfl
    · rfl
    · rfl
  let W (a : SingleMarkBranchIx J I) := (wickJoinedReweight (B a) κ s).pretrimNorm κ b s
  have hW : (∑' a, W a) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
    apply singleMarkBranchSeries_le_of_tuple_mass markPreparedOrdinary markPreparedDistinguished
      FQ (c₁ / cΓ) x m (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall
      (by simpa only [hO] using hF) (by simpa only [hM] using hK) W
    intro r slot mark siblings
    let a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ Q.Ix :=
      singleMarkChildren markPreparedOrdinary markPreparedDistinguished slot mark siblings
    have haMark : a slot = markPreparedDistinguished mark :=
      Fin.insertNth_apply_same (α := fun _ => Unit ⊕ Unit ⊕ Unit ⊕ Q.Ix) slot _ _
    have haSibling (k : Fin (r + 1)) : a (slot.succAbove k) = markPreparedOrdinary (siblings k) :=
      Fin.insertNth_apply_succAbove (α := fun _ => Unit ⊕ Unit ⊕ Unit ⊕ Q.Ix) slot _ _ k
    have hfin (i : Fin (r + 2)) : FQ (a i) < ⊤ := by
      refine Fin.succAboveCases slot ?_ (fun k => ?_) i
      · rw [haMark, hM]
        exact (ENNReal.le_tsum mark).trans_lt (hK.trans_lt ENNReal.ofReal_lt_top)
      · rw [haSibling, hO]
        exact (ENNReal.le_tsum (siblings k)).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top)
    have h := htuple κ hκ (hκcap.trans (min_le_left _ _)) D hD H Q hvalid S hS hr hs
      (zero_lt_one.trans_le hb) hQ hline hζ hreserve a
      (fun i => show FQ (a i) < ⊤ from hfin i)
    have hd (d : JetKernelOneStepColorDatum (r + 2)) :
        B ⟨r, d, slot, mark, siblings⟩ =
          ((V.map (JetKernel.normalize ζ)).contract (D.pair H)).term (.inr (.inr ⟨r, d, a⟩)) := by
      change (JetKernel.oneStepColorContraction (D.pair H) _ d
        (fun i => (D.rootInput H (Q.insert (D.oldLocal H))).term (a i))).smul _ =
        (JetKernel.oneStepColorContraction (D.pair H) _ d (fun i => (V.term (a i)).normalize ζ)).smul _
      exact congrArg (fun L => (JetKernel.oneStepColorContraction (D.pair H) (r + 2) d L).smul
        ((r + 2).factorial : ℂ)⁻¹) (funext fun i => hU (a i))
    change (∑' d : JetKernelOneStepColorDatum (r + 2), (wickJoinedReweight
      ((JetKernel.oneStepColorContraction (D.pair H) (r + 2) d
        (fun i => (V.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, FQ (a i) at h
    simp_rw [W, hd]
    change (∑' d : JetKernelOneStepColorDatum (r + 2), (wickJoinedReweight
      ((JetKernel.oneStepColorContraction (D.pair H) (r + 2) d
        (fun i => (V.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹) κ s).pretrimNorm κ b s) ≤ _
    refine h.trans_eq ?_
    rw [one_div, inv_pow]
    congr 1
  refine ⟨hW, ?_⟩
  calc
    _ ≤ ∑' a, ENNReal.ofReal C * W a := by
      apply ENNReal.tsum_le_tsum
      intro a
      have hfin : W a < ⊤ := (ENNReal.le_tsum a).trans_lt (hW.trans_lt ENNReal.ofReal_lt_top)
      change wickJoinedNormAt (D.rem (j + 2) (B a)) κ b (infraredScale D.shell (j + 2)) ≤
        ENNReal.ofReal C * (wickJoinedReweight (B a) κ s).pretrimNorm κ b s
      rw [hs]
      exact htrim b hb (j + 1) hvalid (B a) (by simpa only [W, hs] using hfin)
    _ = ENNReal.ofReal C * (∑' a, W a) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 * C * (c₁ / cΓ) * x * m) := by
      refine (mul_le_mul_right hW _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC.le]
      congr 1
      ring

end TiltedIsing.Impl.RG.Packet3
