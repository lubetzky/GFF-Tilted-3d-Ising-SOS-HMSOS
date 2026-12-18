-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumAllocation
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumChannel
import Mathlib.Tactic

/-! # Summing the signed vacuum allocation rows at fixed marks -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty child in a one-child allocation carries the whole
physical source tuple. -/
theorem sourceRGVacuum_sourceCount_eq_of_singleChild {m r : ℕ}
    (M : Finset (Fin r)) (o : Fin m → Fin r)
    (ho : ∀ i, i ∈ M ↔ ∃ k, o k = i)
    {i : Fin r} (hi : i ∈ M) (hM : M.card = 1) :
    Fintype.card {k : Fin m // o k = i} = m := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hM
  have hi' : i = v := by rwa [hv, Finset.mem_singleton] at hi
  have h (k : Fin m) : o k = i := by
    have hk := (ho (o k)).mpr ⟨k, rfl⟩
    rw [hv, Finset.mem_singleton] at hk
    exact hk.trans hi'.symm
  let p : {k : Fin m // o k = i} ≃ Fin m :=
    ⟨Subtype.val, fun k => ⟨k, h k⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  exact (Fintype.card_congr p).trans (Fintype.card_fin m)

/-- At one vacuum datum the actual Taylor row is absolutely summable in
its lattice coordinates. Its majorant counts Wick histories and allocations
evaluated on the given physical tuple, including the sector where all
marks remain on one child. -/
theorem sourceRGRunningVacuumTaylorRow_sum_le_of_fixedMarkBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D shells H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (cap : ℕ → ℕ → ℝ)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin m), 2 ≤ f → (M.val.card = 1 → l = m) →
      B f l (fun k => (e (i k)).val) ≤ cap f l) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D shells H V w j κ B →
    let U := sourceRGSourceFreeInput D shells H V j
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      ((s ^ 2) ^ r *
        sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) j A ⟨r, d, M, z⟩) e‖
    let f (i : Fin (r + 1)) := (d.family.words i).length
    let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
    let N (o : S) (i : Fin (r + 1)) :=
      if count o i = 0 then
        (U.maskedDegreeNorm κ s (d.degree i) (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal
      else cap (f i) (count o i)
    Summable row ∧ (∑' z, row z) ≤
      ∑ o : S, (∏ i, ((count o i).factorial : ℝ)) / ((m.factorial : ℝ) * (r + 1).factorial) *
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          (Cgram * s) ^ (q - h.1.val.toList.length) *
          ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
          ∏ i, N o i := by
  intro s w hAnalytic hMarked U q S row f count N
  obtain ⟨counts, labels, hDerivative⟩ :=
    sourceRGRunningVacuumTerm_taylorReadout_eq_mixedChildren_of_analytic D shells H V
      w j r d M e (hAnalytic E)
  let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let K (o : S) (i : Fin (r + 1)) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedRunningChild D shells H V w j (d.mask i) α x (fun j => (e (labels o i j).val).val)
  let W := (s ^ 2) ^ r *
    sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)
  let power (o : S) := (∏ i, ((count o i).factorial : ℝ)) /
    ((m.factorial : ℝ) * (r + 1).factorial)
  let X (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
  let channel (o : S) (h : J) (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    W * ‖jetKernelOneStepDatumNormalization d.family *
      (jetKernelOneStepInputProduct d.family (K o) (X z) *
        renormalizedVertexBBFChannel d.family
          (jetKernelOneStepCovariance (sourceRGPairing D shells j).value z) h.1.val h.2.val)‖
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
    have hWick := sourceRGRunningVacuumChannel_sum_le_of_fixedMarkBudget Q Kf L₀ M₀ sites y
      D shells H V j hρ hU B G hpoint d.vacuum d.family d.degree d.length d.mask h
      root o.val (Subtype.val ∘ e) (counts o) (labels o) rootMark rfl pins mark hm hAnalytic hMarked
    let N' (i : Fin (r + 1)) :=
      if counts o i = 0 then
        (U.maskedDegreeNorm κ s (d.degree i)
          (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal
      else B (f i) (counts o i) (fun k => (e (labels o i k).val).val)
    have hWick' : Summable (channel o h) ∧ (∑' z, channel o h z) ≤
        (Cgram * s) ^ (q - h.1.val.toList.length) *
          ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) * ∏ i, N' i := by
      simpa only [Finset.prod_const, Finset.card_univ, hpins, hrest, channel, W, K, X, N', f, s, w,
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
          (fun k => (e (labels o i k).val).val) (by change 2 ≤ (d.family.words i).length; rw [d.length]; omega) hci).2
        exact nonneg_of_mul_nonneg_right ((tsum_nonneg fun z => by
          unfold sourceRGMixedRunningFixedMarkRow
          positivity).trans hi) (by positivity)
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
          (by change 2 ≤ (d.family.words i).length; rw [d.length]; omega) hSingle).trans_eq
          (congrArg (cap (f i)) (hcount o i))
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
              (jetKernelOneStepCovariance (sourceRGPairing D shells j).value z) t h) =
        ∑ h : J, renormalizedVertexBBFChannel d.family
          (jetKernelOneStepCovariance (sourceRGPairing D shells j).value z) h.1.val h.2.val := by
      rw [Fintype.sum_sigma]
      refine (Finset.sum_coe_sort _ _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro t _
      exact (Finset.sum_coe_sort _ _).symm
    rw [hwick] at hd
    let C := jetKernelOneStepCovariance (sourceRGPairing D shells j).value z
    have hsplit :
      coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) j A ⟨r, d, M, z⟩) e =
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

set_option backward.isDefEq.respectTransparency false in
/-- At a vacuum datum with one marked child, any connecting factor
already present in the tuple norm appears exactly once in the signed
Taylor bound. This includes the two-source case where the two marks
entered in the same child. -/
theorem sourceRGRunningVacuumTaylorRow_sum_le_of_singleChildBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D shells H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (cap : ℕ → ℕ → ℝ) (carry : ℝ)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    (hSingle : M.val.card = 1)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin m), 2 ≤ f → (M.val.card = 1 → l = m) →
      B f l (fun k => (e (i k)).val) ≤ carry * cap f l) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D shells H V w j κ B →
    let U := sourceRGSourceFreeInput D shells H V j
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      ((s ^ 2) ^ r *
        sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) j A ⟨r, d, M, z⟩) e‖
    let f (i : Fin (r + 1)) := (d.family.words i).length
    let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
    let N (o : S) (i : Fin (r + 1)) :=
      if count o i = 0 then
        (U.maskedDegreeNorm κ s (d.degree i) (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal
      else cap (f i) (count o i)
    Summable row ∧ (∑' z, row z) ≤ carry *
      ∑ o : S, (∏ i, ((count o i).factorial : ℝ)) / ((m.factorial : ℝ) * (r + 1).factorial) *
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          (Cgram * s) ^ (q - h.1.val.toList.length) *
          ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
          ∏ i, N o i := by
  classical
  intro s w hAnalytic hMarked U q S row f count N
  have h := sourceRGRunningVacuumTaylorRow_sum_le_of_fixedMarkBudget Q Kf L₀ M₀ sites y
    D shells H V j hρ hCpoint G hpoint hU B (fun f l => carry * cap f l)
    r d M rootMark e hCap hAnalytic hMarked
  let B' (o : S) (i : Fin (r + 1)) :=
    if count o i = 0 then
      (U.maskedDegreeNorm κ s (d.degree i)
        (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal
    else carry * cap (f i) (count o i)
  have hProduct (o : S) : (∏ i, B' o i) = carry * ∏ i, N o i := by
    have hCount (i : Fin (r + 1)) : count o i = 0 ↔ i ∉ M.val := by
      rw [Fintype.card_eq_zero_iff]
      have ho := (Finset.mem_filter.mp o.property).2 i
      exact ⟨fun hc hi => by
        obtain ⟨k, hk⟩ := ho.mp hi
        exact hc.false ⟨k, hk⟩, fun hi => ⟨fun k => hi (ho.mpr ⟨k.val, k.property⟩)⟩⟩
    have he (i : Fin (r + 1)) : B' o i = (if i ∈ M.val then carry else 1) * N o i := by
      by_cases hmem : i ∈ M.val
      · have hz : count o i ≠ 0 := fun h => (hCount i).mp h hmem
        simp only [B', N, hz, hmem, ite_false, ite_true]
      · have hz := (hCount i).mpr hmem
        simp only [B', N, hz, hmem, ite_false, ite_true, one_mul]
    simp_rw [he]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, hSingle, pow_one]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  change (∑ o : S, (∏ i, ((count o i).factorial : ℝ)) /
      ((m.factorial : ℝ) * (r + 1).factorial) *
    ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card)) *
        ∏ i, B' o i) = _
  simp_rw [hProduct]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [mul_left_comm carry]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

end TiltedIsing.Impl.RG

end
