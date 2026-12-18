-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumChannel
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumAllocation
import Mathlib.Tactic

/-! # Signed Taylor mass for a complete native vacuum datum -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Filter Lozenge
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- At one vacuum datum the actual Taylor row is absolutely summable in
its lattice coordinates. Its majorant counts Wick histories and allocations
evaluated on the given physical tuple, including the sector where all
marks remain on one child. -/
theorem runningVacuumTaylorRow_sum_le_of_fixedMarkBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ (infraredScale T.native.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (cap : ℕ → ℕ → ℝ)
    (r : ℕ) (datum : SourceRGVacuumColorDatum (r + 1))
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin m), 2 ≤ f → (M.val.card = 1 → l = m) →
      B f l (fun k => (e (i k)).val) ≤ cap f l) :
    let s := infraredScale T.native.shell j
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    T.RunningVacuumFixedMarkBudget j κ B →
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let q := firstTreeRoleCount (jetKernelOneStepInputRole datum.selection
        (fun i j => jetKernelOneStepColorRepresentative (datum.color i j))) .fastBlack
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      ((s ^ 2) ^ r *
        sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
            T.sourceField j A ⟨r, datum, M, z⟩) e‖
    let f (i : Fin (r + 1)) := (datum.family.words i).length
    let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
    let N (o : S) (i : Fin (r + 1)) :=
      if count o i = 0 then
        (U.maskedDegreeNorm κ s (datum.degree i) (fun α => datum.mask i (fun j => α (Fin.cast (datum.length i) j)))).toReal
      else cap (f i) (count o i)
    Summable row ∧ (∑' z, row z) ≤
      ∑ o : S, (∏ i, ((count o i).factorial : ℝ)) / ((m.factorial : ℝ) * (r + 1).factorial) *
        ∑ h : JetKernelOneStepWickHistories datum.family.blackVertex datum.family.whiteVertex,
          (Cgram * s) ^ (q - h.1.val.toList.length) *
          ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
          ∏ i, N o i := by
  intro s hAnalytic hMarked U q S row f count N
  have hDelta (n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference
        T.native T.shells T.prescription T.compensated T.sourceField j A n a x) 0 := by
    have h := (hAnalytic E n a x).sub (analyticAt_const (v :=
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value n a x))
    exact h.congr (Eventually.of_forall fun A => by
      simp only [runningSourceInput, sourceRGRawAdd, Pi.sub_apply, add_sub_cancel_left])
  obtain ⟨counts, labels, hDerivative⟩ :=
    T.runningVacuumTerm_taylorReadout_eq_allocations_of_analytic j r datum M e hDelta
  let J := JetKernelOneStepWickHistories datum.family.blackVertex datum.family.whiteVertex
  let K (o : S) (i : Fin (r + 1)) (α : Fin (datum.family.words i).length → JetLeg)
      (x : Fin (datum.family.words i).length → ℤ × ℤ) :=
    T.runningVacuumChild j (datum.mask i) α x (fun j => (e (labels o i j).val).val)
  let W := (s ^ 2) ^ r *
    sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)
  let power (o : S) := (∏ i, ((count o i).factorial : ℝ)) /
    ((m.factorial : ℝ) * (r + 1).factorial)
  let X (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    jetKernelOneStepOccurrences z (fun i => (Fin.cast datum.vacuum i).elim0)
      (fun i => (Fin.cast datum.vacuum i).elim0)
  let channel (o : S) (h : J) (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    W * ‖jetKernelOneStepDatumNormalization datum.family *
      (jetKernelOneStepInputProduct datum.family (K o) (X z) *
        renormalizedVertexBBFChannel datum.family
          (jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value z) h.1.val h.2.val)‖
  let bound (o : S) (h : J) :=
    (Cgram * s) ^ (q - h.1.val.toList.length) *
      ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
      ∏ i, N o i
  have hcount : ∀ o i, counts o i = count o i := fun o i => by
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels o i)
  have hW : 0 ≤ W := by unfold W sourceRGFixedMarkOutgoingWeight; positivity
  have hp (o : S) : 0 ≤ power o := by dsimp only [power]; positivity
  have hchannel (o : S) (h : J) : Summable (channel o h) ∧ (∑' z, channel o h z) ≤ bound o h := by
    let root := o.val rootMark
    have ho := (Finset.mem_filter.mp o.property).2
    have hroot : root ∈ M.val := (ho _).mpr ⟨rootMark, rfl⟩
    let pins := (Finset.univ : Finset {v : Fin (r + 1) // v ≠ root}).filter (fun i => i.val ∈ M.val)
    let mark (i : pins) : Fin m := ((ho i.val.val).mp (Finset.mem_filter.mp i.property).2).choose
    have hm (i : pins) : o.val (mark i) = i.val.val :=
      ((ho i.val.val).mp (Finset.mem_filter.mp i.property).2).choose_spec
    have hpins : pins.card = M.val.card - 1 := by
      have hmap : pins.map ⟨Subtype.val, Subtype.val_injective⟩ = M.val.erase root := by
        ext i
        simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v.property, (Finset.mem_filter.mp hv).2⟩
        · intro hi
          exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
      rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := pins),
        hmap, Finset.card_erase_of_mem hroot]
    have hrest : Fintype.card {v : {v : Fin (r + 1) // v ≠ root} // v ∉ pins} =
        r + 1 - M.val.card := by
      have hc : Fintype.card {v : Fin (r + 1) // v ≠ root} = r := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        simp
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hc, hpins]
      have := Finset.card_pos.mpr ⟨root, hroot⟩
      omega
    have hWick := T.runningVacuumChannel_sum_le_of_fixedMarkBudget j σ hσ hMarkedNorm hρ hU B G hpoint datum.vacuum datum.family datum.degree datum.length datum.mask h
      root o.val (Subtype.val ∘ e) (counts o) (labels o) rootMark rfl pins mark hm hAnalytic hMarked
    let N' (i : Fin (r + 1)) :=
      if counts o i = 0 then
        (U.maskedDegreeNorm κ s (datum.degree i)
          (fun α => datum.mask i (fun j => α (Fin.cast (datum.length i) j)))).toReal
      else B (f i) (counts o i) (fun k => (e (labels o i k).val).val)
    have hWick' : Summable (channel o h) ∧ (∑' z, channel o h z) ≤
        (Cgram * s) ^ (q - h.1.val.toList.length) *
          ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) * ∏ i, N' i := by
      simpa only [Finset.prod_const, Finset.card_univ, hpins, hrest, channel, W, K, X, N', f, s,
        q, U, Function.comp_def] using hWick
    refine ⟨hWick'.1, hWick'.2.trans ?_⟩
    unfold bound
    apply mul_le_mul_of_nonneg_left _ (by
      have := G.scale_pos
      have := G.gram_pos
      have := G.line_pos
      have := hCpoint
      positivity)
    apply Finset.prod_le_prod₀
    · intro i _
      unfold N'
      split_ifs with hci
      · exact ENNReal.toReal_nonneg
      · have hi := (hMarked (f i) (counts o i)
          (fun k => (e (labels o i k).val).val) (by change 2 ≤ (datum.family.words i).length; rw [datum.length]; omega) hci).2
        exact nonneg_of_mul_nonneg_right ((tsum_nonneg fun z => by
          exact T.runningSourceFixedRow_nonneg j κ (fun _ => True) _ z).trans hi) (by positivity)
    · intro i _
      by_cases hz : counts o i = 0
      · have hz' : count o i = 0 := (hcount o i).symm.trans hz
        simp only [N', N, hz, hz', ite_true, le_refl]
      · have hz' : count o i ≠ 0 := fun hh => hz ((hcount o i).trans hh)
        simp only [N', N, hz, hz', ite_false]
        let incl : Fin (counts o i) ↪ Fin m :=
          ⟨fun k => (labels o i k).val, Subtype.val_injective.comp (labels o i).injective⟩
        have hSingle (hM : M.val.card = 1) : counts o i = m := by
          have hOwner := (Finset.mem_filter.mp o.property).2
          have hi : i ∈ M.val := (hOwner i).mpr ⟨(labels o i ⟨0, Nat.pos_of_ne_zero hz⟩).val,
            (labels o i ⟨0, Nat.pos_of_ne_zero hz⟩).property⟩
          exact (hcount o i).trans (sourceRGVacuum_sourceCount_eq_of_singleChild M.val o.val
            hOwner hi hM)
        exact (hCap (f i) (counts o i) incl
          (by change 2 ≤ (datum.family.words i).length; rw [datum.length]; omega) hSingle).trans_eq
          (congrArg (cap (f i)) (hcount o i))
  let major (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) := ∑ o : S, power o * ∑ h : J, channel o h z
  have hsMajor : Summable major :=
    summable_sum fun o _ => (summable_sum fun h _ => (hchannel o h).1).mul_left (power o)
  have hDom (z) : row z ≤ major z := by
    have hd := hDerivative z
    dsimp only at hd
    have hwick :
        (∑ t ∈ wickSpanningTrees (V := Fin (r + 1)),
          ∑ h ∈ compatibleContractionHistories t.toList datum.family.blackVertex datum.family.whiteVertex,
            renormalizedVertexBBFChannel datum.family
              (jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value z) t h) =
        ∑ h : J, renormalizedVertexBBFChannel datum.family
          (jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value z) h.1.val h.2.val := by
      rw [Fintype.sum_sigma]
      refine (Finset.sum_coe_sort _ _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro t _
      exact (Finset.sum_coe_sort _ _).symm
    rw [hwick] at hd
    let C := jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value z
    have hsplit :
      coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
            T.sourceField j A ⟨r, datum, M, z⟩) e =
      ∑ o : S, ∑ h : J, (power o : ℂ) * (jetKernelOneStepDatumNormalization datum.family *
        (jetKernelOneStepInputProduct datum.family (K o) (X z) *
          renormalizedVertexBBFChannel datum.family C h.1.val h.2.val)) := by
      rw [hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.prod_mul_distrib]
      simp only [power, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod,
        Complex.ofReal_natCast, hcount]
      simp only [jetKernelOneStepInputProduct, K, X, C]
      conv_lhs =>
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      ring
    change W * ‖_‖ ≤ _
    rw [hsplit]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans ?_
    dsimp only [major]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro o _
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [channel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp o)]
    ring
  have hrow := hsMajor.of_nonneg_of_le (fun z => mul_nonneg hW (norm_nonneg _)) hDom
  refine ⟨hrow, (hrow.tsum_le_tsum hDom hsMajor).trans ?_⟩
  dsimp only [major]
  rw [Summable.tsum_finsetSum (fun o _ =>
    (summable_sum fun h _ => (hchannel o h).1).mul_left (power o))]
  apply Finset.sum_le_sum
  intro o _
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun h _ => (hchannel o h).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => (hchannel o h).2) (hp o)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
