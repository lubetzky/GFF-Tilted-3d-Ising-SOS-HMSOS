-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialAllocation
import Mathlib.Tactic

/-! # Spatial mass of the actual first running vacuum rows -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- The sum over internal configurations of an actual first-shell Taylor
row is bounded by its finite sum over source allocations and compatible
Wick histories. One source anchors the contraction, and each other
sourced child supplies a pinned merger factor. The source factorials
remain on the allocated blocks (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem movingFirstStepVacuumTaylorRow_sum_le_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale D.shell 0
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    let U := sourceRGSampledSourceFreeInput D shells H V 0
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      ((s ^ 2) ^ r *
        Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (fun j => (e j).val)))) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) 0 A ⟨r, d, M, z⟩) e‖
    let f (i : Fin (r + 1)) := (d.family.words i).length
    let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
    let N (o : S) (i : Fin (r + 1)) :=
      if count o i = 0 then
        (U.maskedDegreeNorm κ s (d.degree i) (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (f i) (count o i) / (f i).factorial
    Summable row ∧ (∑' z, row z) ≤
      ∑ o : S, (∏ i, ((count o i).factorial : ℝ)) / ((m.factorial : ℝ) * (r + 1).factorial) *
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          (Cgram * s) ^ (q - h.1.val.toList.length) *
          ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
          ∏ i, N o i := by
  intro s w U q S row f count N
  obtain ⟨counts, labels, hDerivative⟩ :=
    sourceRGRunningVacuumTerm_zero_taylorReadout_eq_mixedChildren_of_markedNorm D shells H V
      w a₀ c ρm hρm (hMarked.trans_lt hB) r d M e
  let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let K (o : S) (i : Fin (r + 1)) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedInitialChild w U (d.mask i) α x (fun j => (e (labels o i j).val).val)
  let W := (s ^ 2) ^ r *
    Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (fun j => (e j).val)))
  let power (o : S) := (∏ i, ((count o i).factorial : ℝ)) /
    ((m.factorial : ℝ) * (r + 1).factorial)
  let X (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
  let channel (o : S) (h : J) (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    W * ‖jetKernelOneStepDatumNormalization d.family *
      (jetKernelOneStepInputProduct d.family (K o) (X z) *
        renormalizedVertexBBFChannel d.family
          (jetKernelOneStepCovariance (sourceRGPairing D shells 0).value z) h.1.val h.2.val)‖
  let bound (o : S) (h : J) :=
    (Cgram * s) ^ (q - h.1.val.toList.length) *
      ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
      ∏ i, N o i
  have hcount : ∀ o i, counts o i = count o i := fun o i => by
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels o i)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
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
    have hb := movingFirstStepVacuumChannel_sum_le_of_budgets Q Kf L₀ M₀ sites y
      a₀ c ρm hρm B hB hMarked D shells H V hρ G hpoint hs₁ hScale hU d.vacuum d.family d.degree d.length d.mask h root o.val
      (fun j => (e j).val) (counts o) (labels o) rootMark rfl pins mark hm
    dsimp only at hb
    simp only [Finset.prod_const, Finset.card_univ, hpins, hrest, hcount] at hb
    exact hb
  let major (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) := ∑ o : S, power o * ∑ h : J, channel o h z
  have hsMajor : Summable major :=
    summable_sum fun o _ => (summable_sum fun h _ => (hchannel o h).1).mul_left (power o)
  have hDom (z) : row z ≤ major z := by
    have hd := hDerivative z
    dsimp only at hd
    have hwick :
        (∑ t ∈ wickSpanningTrees (V := Fin (r + 1)),
          ∑ h ∈ compatibleContractionHistories t.toList d.family.blackVertex d.family.whiteVertex,
            renormalizedVertexBBFChannel d.family
              (jetKernelOneStepCovariance (sourceRGPairing D shells 0).value z) t h) =
        ∑ h : J, renormalizedVertexBBFChannel d.family
          (jetKernelOneStepCovariance (sourceRGPairing D shells 0).value z) h.1.val h.2.val := by
      rw [Fintype.sum_sigma]
      refine (Finset.sum_coe_sort _ _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro t _
      exact (Finset.sum_coe_sort _ _).symm
    rw [hwick] at hd
    let C := jetKernelOneStepCovariance (sourceRGPairing D shells 0).value z
    have hsplit :
      coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) 0 A ⟨r, d, M, z⟩) e =
      ∑ o : S, ∑ h : J, (power o : ℂ) * (jetKernelOneStepDatumNormalization d.family *
        (jetKernelOneStepInputProduct d.family (K o) (X z) *
          renormalizedVertexBBFChannel d.family C h.1.val h.2.val)) := by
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

end TiltedIsing.Impl.RG

end
