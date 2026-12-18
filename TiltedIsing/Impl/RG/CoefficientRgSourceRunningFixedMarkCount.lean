-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkDegree
public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Counted outgoing rows with source positions fixed -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- An absolute Wick row for an outgoing field word with physical source
positions fixed. All fermion positions, including the retained ones,
are summed in the fixed-mark mass. -/
@[expose] noncomputable def sourceRGOutgoingFixedMarkColorRow
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) : ℝ :=
  let s := infraredScale D.shell j
  let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value
    (fun k => z (Fin.castAdd d.external k))
  let ext := fun k => z (sourceRetainedBlock d.pairs d.external k)
  let X := Set.range (fun k => rgIntegerDisplacement (ext k).2) ∪
    Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1))
  let K (i : Fin (r + 1)) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedRunningChild D g H V w j (d.mask i) α x
      (fun k => e (labels i k).val)
  (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
    (‖jetKernelOneStepDatumNormalization d.family * ((s : ℂ) ^ jetWordOrder (fun k => (ext k).1) *
      (jetKernelOneStepInputProduct d.family K z *
        renormalizedVertexBBFChannel d.family C h.1.val h.2.val))‖ / (d.external.factorial : ℝ))

private theorem fixedMarkRow_tsum_cast
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {f f' m : ℕ} (he : f = f')
    (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge) :
    (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e z) =
      ∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ
        (fun α => mask (fun k => α (Fin.cast he k))) e z := by
  subst f'
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Count compatible Wick histories for a canonical color datum at fixed
physical source positions. A child carrying a mark other than the root
is pinned, so `l` marked children give `l - 1` factors `Cpoint * s^3`.
The complete-field factorial has already canceled in the child masses. -/
theorem sourceRGOutgoingFixedMarkColorRow_histories_le_of_fixedMarkBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r + 1)) (rootMark : Fin m) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    let marked := Finset.univ.image owner
    let row := sourceRGOutgoingFixedMarkColorRow D g H V w j κ d owner e count labels
    let mass (i : Fin (r + 1)) :=
      if count i = 0 then
        ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s (d.degree i)
          (jetKernelOneStepWordColorMask (d.color i))).toReal
      else (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ
        (jetKernelOneStepWordColorMask (d.color i)) (fun k => e (labels i k).val) z) /
          ((d.degree i + 2).factorial : ℝ)
    (∀ h, Summable (row h)) ∧
      (∑ h, ∑' z, row h z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
        ((Cgram * s) ^ (d.pairs - r) *
          ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card)) *
          ∏ i, mass i) := by
  classical
  intro s w hAnalytic hB marked row mass
  let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let root := owner rootMark
  let pivot (i : Fin (r + 1)) : Fin (d.family.words i).length := ⟨0, by have := d.length i; omega⟩
  let pins := (Finset.univ : Finset {v : Fin (r + 1) // v ≠ root}).filter (fun i => i.val ∈ marked)
  have ho (i : Fin (r + 1)) : i ∈ marked ↔ ∃ k, owner k = i := by simp [marked]
  have hroot : root ∈ marked := (ho _).mpr ⟨rootMark, rfl⟩
  let mark (i : pins) : Fin m := ((ho i.val.val).mp (Finset.mem_filter.mp i.property).2).choose
  have hm (i : pins) : owner (mark i) = i.val.val :=
    ((ho i.val.val).mp (Finset.mem_filter.mp i.property).2).choose_spec
  have hpins : pins.card = marked.card - 1 := by
    have hmap : pins.map ⟨Subtype.val, Subtype.val_injective⟩ = marked.erase root := by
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
      r + 1 - marked.card := by
    have hc : Fintype.card {v : Fin (r + 1) // v ≠ root} = r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hc, hpins]
    have := Finset.card_pos.mpr ⟨root, hroot⟩
    omega
  let P (i : Fin (r + 1)) :=
    {z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
  let Z (i : Fin (r + 1)) := {k : Fin m // owner k = i} → ℤ × ℤ
  let W (i : Fin (r + 1)) (z : P i × Z i) :=
    let α := fun k => (z.1.val k).1
    let x := fun k => (z.1.val k).2
    let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
      Set.range (fun k => rgIntegerDisplacement (z.2 k))
    if ∃ t : ℤ × ℤ, ∀ k, z.2 k = selectedPatchFourierCoord (e k.val).1 + t then
      ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j (d.mask i) α x
        (fun k => (selectedPatchFourierCoord (z.2 (labels i k)), (e (labels i k).val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    else 0
  have hChild (i : Fin (r + 1)) :
      Summable (W i) ∧ (∑' z, W i z) ≤ ((d.family.words i).length.factorial : ℝ) * mass i := by
    let O := Fin (count i) → ℤ × ℤ
    let E : (P i × Z i) ≃ (P i × O) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    let tuple (k : Fin (count i)) := e (labels i k).val
    let eligible : Set (P i × O) := {z | ∃ t : ℤ × ℤ,
      ∀ k, z.2 k = selectedPatchFourierCoord (tuple k).1 + t}
    let W₀ := eligible.indicator
      (sourceRGMixedRunningRootedRow D g H V w j κ (pivot i) (d.mask i) (fun k => (tuple k).2))
    have hEq (z : P i × Z i) : W i z = W₀ (E z) := by
      have hSecond (k : Fin (count i)) : (E z).2 k = z.2 (labels i k) := by
        change z.2 ((labels i).symm.symm k) = _
        rw [Equiv.symm_symm]
      have hFirst : (E z).1 = z.1 := rfl
      have hRange : Set.range (fun k => rgIntegerDisplacement (z.2 (labels i k))) =
          Set.range (fun k => rgIntegerDisplacement (z.2 k)) := by
        exact (labels i).surjective.range_comp
          (fun k => rgIntegerDisplacement (z.2 k))
      have hel : E z ∈ eligible ↔ ∃ t : ℤ × ℤ, ∀ k,
          z.2 k = selectedPatchFourierCoord (e k.val).1 + t := by
        change (∃ t, ∀ k, (E z).2 k = selectedPatchFourierCoord (tuple k).1 + t) ↔ _
        simp only [hSecond, tuple]
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨t, fun k => ?_⟩
          obtain ⟨l, rfl⟩ := (labels i).surjective k
          exact ht l
        · rintro ⟨t, ht⟩
          exact ⟨t, fun k => ht (labels i k)⟩
      simp only [W, W₀, Set.indicator, hel, sourceRGMixedRunningRootedRow, hFirst, hSecond, hRange, tuple, s]
    have h := sourceRGRunningFixedMarkChildMass_le_of_fixedMarkBudget Q Kf L M sites y
      D g H V j G.kappa_nonneg hρ hU B (d.degree i) (d.length i) (pivot i) (d.mask i) tuple hAnalytic hB
    change Summable W₀ ∧ (∑' z, W₀ z) ≤ ((d.family.words i).length.factorial : ℝ) * _ at h
    have hmask : (fun α => d.mask i (fun k => α (Fin.cast (d.length i) k))) =
        jetKernelOneStepWordColorMask (d.color i) :=
      funext fun α => propext (d.mask_original i α)
    have hfixed :
        (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ (d.mask i) tuple z) =
          ∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ
            (jetKernelOneStepWordColorMask (d.color i)) tuple z := by
      rw [fixedMarkRow_tsum_cast D g H V w j κ (d.length i) (d.mask i) tuple, hmask]
    rw [show W i = W₀ ∘ E from funext hEq]
    refine ⟨E.summable_iff.mpr h.1, (E.tsum_eq W₀).trans_le ?_⟩
    have hh := h.2
    change (∑' z, W₀ z) ≤ ((d.family.words i).length.factorial : ℝ) *
      (if count i = 0 then ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s
          (d.degree i) (fun α => d.mask i (fun k => α (Fin.cast (d.length i) k)))).toReal
        else (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ (d.mask i) tuple z) /
          ((d.family.words i).length.factorial : ℝ)) at hh
    simpa only [hmask, hfixed, d.length, tuple, mass] using hh
  let K := (Cgram * s) ^ (d.pairs - r) *
    ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card)) *
    ∏ i, mass i
  have hrow (h : Hist) : Summable (row h) ∧ (∑' z, row h z) ≤ K := by
    have ht : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      rw [Fintype.card_fin] at hc
      rw [Finset.length_toList]
      omega
    have he := sourceRGRunningFieldChannel_sum_le_of_fixedMarkMasses Q Kf L M sites y D g H V j
      G hpoint (q := d.pairs) (n := d.external) d.family d.mask h root pivot owner e count labels
      rootMark rfl pins mark hm
      mass hAnalytic (fun i => by
        have hcoord (u : ℤ × ℤ) :
            selectedPatchFourierCoord (selectedPatchFourierCoord u) = u := by
          ext <;> simp [selectedPatchFourierCoord]
        dsimp only [Prod.fst]
        simp only [hcoord]
        exact hChild i)
    change Summable (row h) ∧ (∑' z, row h z) ≤
      (Cgram * s) ^ (d.pairs - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {v : {v : Fin (r + 1) // v ≠ root} // v ∉ pins}, Cint * s) *
        ∏ i, mass i at he
    simpa only [ht, K, Finset.prod_const, Finset.card_univ, hpins, hrest] using he
  have hmass (i : Fin (r + 1)) : 0 ≤ mass i := by
    dsimp only [mass]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact div_nonneg (tsum_nonneg fun z => by
        unfold sourceRGMixedRunningFixedMarkRow
        positivity) (by positivity)
  have hK : 0 ≤ K := by
    have := G.scale_pos
    have := G.gram_pos
    have := G.line_pos
    dsimp only [K]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hmass i)
  refine ⟨fun h => (hrow h).1, ?_⟩
  apply (Finset.sum_le_sum fun h _ => (hrow h).2).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hK
  have hc := jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
  have he : (fun v => Nat.card {k : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex k = v}) =
      (fun i => d.degree i + 2 - d.retained i) := funext d.capacity
  have hTree := congrArg (fun c : Fin (r + 1) → ℕ =>
    Nat.card (JetKernelOneStepAssignedWickTrees c)) he
  have hCount : Fintype.card Hist ≤
      Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) :=
    (Nat.card_eq_fintype_card (α := Hist)).symm.trans_le (hc.trans_eq hTree)
  exact_mod_cast hCount

end TiltedIsing.Impl.RG

end
