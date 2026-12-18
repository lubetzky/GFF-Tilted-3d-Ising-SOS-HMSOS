-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryCentered
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfRemainderPairing
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep

/-! # Quantitative weighted mass of the outer singleton correction -/

public section

namespace TiltedIsing.Impl.RG

private theorem activeOutgoingMass_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (V U : SourceRGRawKernel)
    (h : Summable (fun z => ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U z‖)) :
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V U
    Summable (fun z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) ∧
    (∑' z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum,
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) ≤
      ∑' z, ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U z‖ := by
  intro w C
  let I := SourceRGRawSourceIndex
  let A := SourceRGRawActiveOutgoingDatum
  let Q := SourceRGRawValidOutgoingDatum
  let B := Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t
  let e : I × A ≃ I × Q := Equiv.prodCongr (Equiv.refl I) sourceRGRawActiveOutgoingDatum_equiv
  let pack (z : I × Q) : B := ⟨z.2.1.val, z.2.2, z.1⟩
  have hpack : Function.Injective pack := by
    rintro ⟨i, ⟨t, q⟩⟩ ⟨i', ⟨t', q'⟩⟩ hEq
    have ht : t = t' := Subtype.ext (congrArg Sigma.fst hEq)
    subst t'
    have hq : (q, i) = (q', i') := (Sigma.mk.inj hEq).2.eq
    cases hq
    rfl
  have hw (i : I) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  let f (z : I × Q) :=
    w z.1 * ‖C (sourceRGRawValidOutgoingDatum_canonical z.2)
      (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖
  have hf (z : I × Q) :
      ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U (pack z)‖ = f z := by
    rcases z with ⟨i, ⟨t, q⟩⟩
    have hv := t.property
    have hc : (sourceRGRawValidOutgoingDatum_canonical ⟨t, q⟩).val =
        ⟨t.val.1, q.datum, t.val.2.1⟩ := rfl
    have he : hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U (pack (i, ⟨t, q⟩)) =
        (w i : ℂ) * C (sourceRGRawValidOutgoingDatum_canonical ⟨t, q⟩)
          (2 * i.1 + 2) i.2.1 i.2.2 := by
      simp only [pack, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_left hv,
        hmsosSampledSourceUncenteredBranchTerm, sourceRGRawActiveOutgoingBranchKernel, C,
        hc, sourceRGRawNormalize, w]
      ring_nf
      rfl
    change ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U (pack (i, ⟨t, q⟩))‖ = _
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  have he (z : I × A) : f (e z) = w z.1 * ‖C z.2
      (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖ := by
    rcases z with ⟨i, a⟩
    change w i * ‖C (sourceRGRawValidOutgoingDatum_canonical (sourceRGRawActiveOutgoingDatum_counted a))
      (2 * i.1 + 2) i.2.1 i.2.2‖ = _
    rw [sourceRGRawActiveOutgoingDatum_leftInverse a]
  have hfSum : Summable f := (h.comp_injective hpack).congr hf
  refine ⟨(hfSum.comp_injective e.injective).congr he, ?_⟩
  calc
    _ = ∑' z, f (e z) := tsum_congr fun z => (he z).symm
    _ = ∑' z, f z := e.tsum_eq f
    _ = ∑' z, ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U (pack z)‖ :=
      tsum_congr fun z => (hf z).symm
    _ ≤ _ := (h.comp_injective hpack).tsum_le_tsum_of_inj pack hpack
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) h

set_option backward.isDefEq.respectTransparency false in
private theorem outgoingWeightedMass_le_jointWeightedMass
    {I : Type*} {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (R : SourceRGRawKernel) (C : I → SourceRGRawKernel) :
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let term (i : SourceRGRawSourceIndex) (a : I) :=
      (w i : ℂ) * C a (2 * i.1 + 2) i.2.1 i.2.2
    Summable (fun z : SourceRGRawSourceIndex × I =>
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) →
    (∀ i, Summable (term i) →
      (w i : ℂ) * R (2 * i.1 + 2) i.2.1 i.2.2 = ∑' a, term i a) →
    Summable (fun i : SourceRGRawSourceIndex => w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖) ∧
    (∑' i : SourceRGRawSourceIndex, w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖) ≤
      ∑' z : SourceRGRawSourceIndex × I,
        w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖ := by
  intro w term hMass hSum
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hNorm (z : SourceRGRawSourceIndex × I) : ‖term z.1 z.2‖ =
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖ := by
    rw [show ‖term z.1 z.2‖ = ‖(w z.1 : ℂ)‖ * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖
      from norm_mul _ _, Complex.norm_real, Real.norm_of_nonneg (hw z.1)]
  have hJoint : Summable (fun z : SourceRGRawSourceIndex × I => ‖term z.1 z.2‖) :=
    hMass.congr fun z => (hNorm z).symm
  have hle (i : SourceRGRawSourceIndex) :
      w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖ ≤ ∑' a, ‖term i a‖ := by
    rw [← Real.norm_of_nonneg (hw i), ← Complex.norm_real, ← norm_mul,
      hSum i (hJoint.prod_factor i).of_norm]
    exact norm_tsum_le_tsum_norm (hJoint.prod_factor i)
  have h := hJoint.prod.of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) hle
  refine ⟨h, (h.tsum_le_tsum hle hJoint.prod).trans_eq ?_⟩
  exact hJoint.tsum_prod.symm.trans (tsum_congr hNorm)

/-- The correction with positive ordinary order has weighted mass
proportional to the ordinary endpoint norm. -/
theorem sourceRGRawPositiveBranching_weightedMass_le_of_discMass
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
      (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
      (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
      (U : SourceRGRawKernel)
      (hU : Summable fun i : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖),
      let R := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U)
      let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
      let m (i : SourceRGRawSourceIndex) := w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖
      Summable m ∧ (∑' i, m i) ≤ B * (2 * (c₁ / cΓ * (V.normAt κ ρ s).toReal) *
        (s * ∑' i : HmsosSampledSourceCoefficient,
          hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)) := by
  obtain ⟨B, hB, hSeries⟩ := sourceRGRawUncenteredBranchSeries_le_of_ordinaryReserve hκ
  refine ⟨B, hB, ?_⟩
  intro p g ρ s c₁ cΓ G hρ ζ hReserve V hV hSmall U hU R w m
  obtain ⟨hsum, hbound⟩ := hSeries G hρ ζ hReserve V hV hSmall U hU
  obtain ⟨hActive, hActiveBound⟩ := activeOutgoingMass_le g ζ κ ρ s hρ.le G.scale_pos.le V.value U hsum
  obtain ⟨hm, hmBound⟩ := outgoingWeightedMass_le_jointWeightedMass hρ G.scale_pos
    R (sourceRGRawActiveOutgoingBranchKernel g ζ V.value U) hActive
    (fun i hi => hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
      g ζ κ ρ s V.value U i hi)
  exact ⟨hm, hmBound.trans (hActiveBound.trans hbound)⟩

/-- In positive output degree the unary correction only sees the incoming
degrees above two, so subtracting the quadratic bare kernel leaves it unchanged. -/
theorem sourceRGRawNormalizedSelf_sub_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (U Q : SourceRGRawKernel) (hQ : ∀ n, n ≠ 2 → ∀ α x, Q n α x = 0)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawNormalizedSelf g ζ (sourceRGRawSub U Q) n α x =
      sourceRGRawNormalizedSelf g ζ U n α x := by
  unfold sourceRGRawNormalizedSelf sourceRGRawNormalize
  apply congrArg (fun v : ℂ => ζ⁻¹ ^ (n / 2) * v)
  apply tsum_congr
  intro z
  by_cases he : n = z.datum.external
  · have hdeg : (z.datum.family.words 0).length ≠ 2 := by
      have ht := z.datum.total_degree
      simp only [Fin.sum_univ_one] at ht
      rw [z.datum.length]
      have hs := z.pairs_pos
      omega
    have hInputs : sourceRGRawMaskedInput z.datum.family z.datum.mask
        (fun _ => sourceRGRawSub U Q) =
        sourceRGRawMaskedInput z.datum.family z.datum.mask (fun _ => U) := by
      funext i a y
      have hi := Fin.eq_zero i
      subst i
      simp only [sourceRGRawMaskedInput, sourceRGRawSub, hQ _ hdeg, sub_zero]
    unfold sourceRGRawColorContraction
    rw [hInputs]
  · change (if h : n = z.datum.external then _ else 0) =
      (if h : n = z.datum.external then _ else 0)
    rw [dite_eq_right he, dite_eq_right he]

/-- Full weighted mass of the unary correction is bounded by incoming disc
mass with the spatial constant uniform over the shell and the input. -/
theorem sourceRGRawNormalizedSelf_weightedMass_le_of_discMass
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {s c₁ cΓ ρ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
      (hρ : 0 < ρ) (ζ : ℂ)
      (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
      (U : SourceRGRawKernel)
      (hU : Summable fun i : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖),
      let R := sourceRGRawNormalizedSelf g ζ U
      let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
      let m (i : SourceRGRawSourceIndex) := w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖
      Summable m ∧ (∑' i, m i) ≤
        2 * C * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 *
          (s * ∑' i : HmsosSampledSourceCoefficient,
            hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) := by
  obtain ⟨C, hC, hSeries⟩ := sourceRGRawSelfRemainderSeries_le_of_degreeMass hκ
  refine ⟨C, hC, ?_⟩
  intro p g s c₁ cΓ ρ G hρ ζ hreserve U hU R w m
  obtain ⟨hF, hP, hPbound⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  let F (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let Q (n : ℕ) := ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) * ∑' y, F n y
  let P (n : ℕ) := if 2 ≤ n then Q (n - 2) else 0
  have hPN (n : ℕ) : 0 ≤ P n := by
    unfold P
    split
    · have hF₀ (y) : 0 ≤ F (n - 2) y := by
        unfold F sourceRGChildMassTerm jetPositionWeight
        simp only [ite_true]
        positivity
      unfold Q
      exact mul_nonneg (by positivity) (tsum_nonneg hF₀)
    · exact le_rfl
  have hShift (n : ℕ) : P (n + 2) = Q n := by simp [P]
  have hInj : Function.Injective (fun n : ℕ => n + 2) := fun _ _ h => Nat.add_right_cancel h
  have hD : Summable (fun n => s * Q n) :=
    ((hP.comp_injective hInj).mul_left s).congr fun n =>
      congrArg (s * ·) (hShift n)
  have hDBound : (∑' n, s * Q n) ≤
      s * (∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) := by
    simp_rw [← hShift, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (((hP.comp_injective hInj).tsum_le_tsum_of_inj _ hInj
        (fun n _ => hPN n) (fun _ => le_rfl) hP).trans hPbound) G.scale_pos.le
  have hD' : Summable (fun f : ℕ => s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
        ∑' y, F f y) := hD.congr fun f => (mul_assoc _ _ _).symm
  obtain ⟨hrow, hsum, hbound⟩ := hSeries G hρ ζ U hreserve hF hD'
  let K (z : JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum (fun _ => U))
  let h (z : JetKernelOneStepCanonicalSelfIndex × SourceRGRawSourceIndex) :=
    ‖(w z.2 : ℂ) * K z.1 (2 * z.2.1 + 2) z.2.2.1 z.2.2.2‖
  have hh : Summable h := (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrow, hsum⟩
  have hNorm (z : SourceRGRawSourceIndex × JetKernelOneStepCanonicalSelfIndex) :
      h (z.2, z.1) = w z.1 * ‖K z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖ := by
    have hw : 0 ≤ w z.1 := by
      unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        sourceRGRawSourceWeight jetPositionWeight
      split <;> positivity [G.scale_pos]
    simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  obtain ⟨hm, hmBound⟩ := outgoingWeightedMass_le_jointWeightedMass hρ G.scale_pos R K
    (hh.prod_symm.congr hNorm) (fun i _ => by
      simp only [R, K, sourceRGRawNormalizedSelf, sourceRGRawNormalize, ← tsum_mul_left])
  refine ⟨hm, hmBound.trans ?_⟩
  have hSwap : (∑' z : SourceRGRawSourceIndex × JetKernelOneStepCanonicalSelfIndex,
      w z.1 * ‖K z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) = ∑' z, h z :=
    (tsum_congr fun z => (hNorm z).symm).trans ((Equiv.prodComm _ _).tsum_eq h)
  rw [hSwap, hh.tsum_prod]
  simp_rw [mul_assoc s] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left hDBound ?_)
  exact mul_nonneg (mul_nonneg (by positivity) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _)

end TiltedIsing.Impl.RG
