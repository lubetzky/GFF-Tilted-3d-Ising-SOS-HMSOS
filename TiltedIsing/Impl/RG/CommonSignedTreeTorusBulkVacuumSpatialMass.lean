-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumColourMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
import Mathlib.Tactic

/-! # Paying the bulk vacuum source displacement before summing the connected rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem allocatedRawVacuum_spatial_mass {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p)
    {κ s Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖g.value l b‖ * jetKernelOneStepLineWeight κ s (l.2 - b.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order)))
    {r q n m : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (rootMark : Fin m) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (pins : Finset {v : Fin (r + 1) // v ≠ owner rootMark})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : Pt),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (N : Fin (r + 1) → ℝ) :
    let child (i : Fin (r + 1)) (y : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} ×
      ({j : Fin m // owner j = i} → Pt)) :=
      let α := Prod.fst ∘ y.1.val
      let x := Prod.snd ∘ y.1.val
      let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ y.2)
      ‖(s : ℂ) ^ jetWordOrder α * K i α x
        (fun j => (selectedPatchFourierCoord (y.2 j), (e j.val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ i, Summable (child i) ∧ (∑' y, child i y) ≤ ((a.words i).length.factorial : ℝ) * N i) →
    let row (z : Fin (q + q) → JetLeg × Pt) :=
      let u := jetKernelOneStepOccurrences z (fun i => (Fin.cast hn i).elim0)
        (fun i => (Fin.cast hn i).elim0)
      Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepDatumNormalization a *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun j => e j.val)) u *
            renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value z) h.1.val h.2.val)‖
    Summable row ∧ (∑' z, row z) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ owner rootMark} // i ∉ pins}, Cint * s) *
        (∏ i, N i) / (s ^ 2) ^ r := by
  subst n
  intro child hChild row
  let K' (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt)
      (v : {j : Fin m // owner j = i} → CoefficientRgEdge) := (s : ℂ) ^ jetWordOrder α * K i α x v
  have hK' i α x v t :
      ‖K' i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K' i α x v‖ := by
    simp only [K', norm_mul, hK]
  let ω := Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e))
  let zext (z : Fin (q + q) → JetLeg × Pt) :=
    jetKernelOneStepOccurrences z (Fin.elim0 : Fin 0 → JetLeg) (Fin.elim0 : Fin 0 → Pt)
  let d : ℝ := ‖jetKernelOneStepDatumNormalization a‖
  let S := SourceMergerRowBounds.ofRescaled G hpoint
  have hP := jetKernelOneStep_sourceAllocation_sum_le_of_childMasses S a h
    (owner rootMark) pivot owner e rootMark rfl pins mark hm K' hK'
    (fun i => ((a.words i).length.factorial : ℝ) * N i) hChild
  have hz (z : Fin (q + q) → JetLeg × Pt) : zext z = z := by
    simpa only [zext, jetKernelOneStepOccurrences, Fin.cast_eq_self, Function.comp_def] using
      Fin.append_right_nil z (fun i : Fin 0 => (Fin.elim0 i, Fin.elim0 i)) rfl
  have hz' (z : Fin (q + q) → JetLeg × Pt) (i : Fin (q + q)) : zext z (Fin.castAdd 0 i) = z i := by
    simp only [Fin.castAdd_zero, hz, Fin.cast_eq_self]
  let F (z : Fin (q + q) → JetLeg × Pt) :=
      (s ^ 2) ^ r * ω *
        ‖jetKernelOneStepInputProduct a (fun i α x => K' i α x (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value
              (fun i => z (Fin.castAdd 0 i))) h.1.val h.2.val‖
  let L := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ owner rootMark} // i ∉ pins}, Cint * s)
  have hF : Summable F ∧ (∑' z, F z) ≤ L * ∏ i, ((a.words i).length.factorial : ℝ) * N i := hP
  have hc : 0 < (s ^ 2) ^ r := by positivity [G.scale_pos]
  have hrel (z : Fin (q + q) → JetLeg × Pt) : row z = (d / (s ^ 2) ^ r) * F z := by
    have he := sourceRGFieldChannel_norm_eq_rescaled g G.scale_pos a h (zext z)
      (fun i α x => K i α x (fun j => e j.val))
    simp only [hz', jetWordOrder, Finset.sum_of_isEmpty, pow_zero, one_mul] at he
    change ω * ‖jetKernelOneStepDatumNormalization a *
      (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun j => e j.val)) (zext z) *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value z) h.1.val h.2.val)‖ = _
    have hnorm :
        ‖jetKernelOneStepInputProduct a (fun i α x => K' i α x (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value
            (fun i => z (Fin.castAdd 0 i))) h.1.val h.2.val‖ =
        ‖jetKernelOneStepInputProduct a (fun i α x => K i α x (fun j => e j.val)) (zext z) *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value z) h.1.val h.2.val‖ := by
      simpa only [hz, K', jetWordOrder, Fin.castAdd_zero, Fin.cast_eq_self] using he
    dsimp only [F]
    rw [hnorm, norm_mul]
    field_simp [hc.ne']
    exact mul_right_comm _ _ _
  rw [show row = _ from funext hrel]
  refine ⟨hF.1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hF.2 (div_nonneg (norm_nonneg _) hc.le)).trans_eq ?_
  let P : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have hd : d = P⁻¹ := by
    simpa only [d, P, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, norm_one, one_div] using
      jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  change d / (s ^ 2) ^ r * (L * ∏ i, ((a.words i).length.factorial : ℝ) * N i) =
    (L * ∏ i, N i) / (s ^ 2) ^ r
  rw [hd, Finset.prod_mul_distrib]
  change P⁻¹ / (s ^ 2) ^ r * (L * (P * ∏ i, N i)) = (L * ∏ i, N i) / (s ^ 2) ^ r
  field_simp [hPne]

/-- Restrict a source-label array to one child without permuting the
source positions of that child. -/
@[expose] noncomputable def bulkVacuumAllocatedWord {m r : ℕ}
    (owner : Fin m → Fin r) (i : Fin r)
    (v : {j : Fin m // owner j = i} → CoefficientRgEdge) : SourceWord :=
  (List.ofFn (id : Fin m → Fin m)).filterMap (fun j => if h : owner j = i then some (v ⟨j,h⟩) else none)

private theorem bulkVacuumAllocatedWord_map {m r : ℕ} (owner : Fin m → Fin r) (i : Fin r)
    (v : {j : Fin m // owner j = i} → CoefficientRgEdge) (f : CoefficientRgEdge → CoefficientRgEdge) :
    bulkVacuumAllocatedWord owner i (f ∘ v) = (bulkVacuumAllocatedWord owner i v).map f := by
  unfold bulkVacuumAllocatedWord
  rw [List.map_filterMap]
  congr 1
  funext j
  by_cases he : owner j = i <;> simp [he]

private theorem bulkVacuumAllocatedWord_get {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) (i : Fin r) :
    bulkVacuumAllocatedWord owner i (fun j => e.get j.val) = subword e owner i := by
  unfold bulkVacuumAllocatedWord subword
  rw [show (List.ofFn fun k => (owner k, e.get k)) =
      (List.ofFn (id : Fin e.length → Fin e.length)).map (fun k => (owner k, e.get k)) from
    List.ofFn_comp' (id : Fin e.length → Fin e.length) (fun k => (owner k, e.get k)), List.filterMap_map]
  congr 1

/-- The relative mass of one allocated raw child, with the original
colour mask and all source offsets measured from its first field. -/
@[expose] noncomputable def bulkVacuumRawChild
    (U : SourceWord → Raw) (κ s : ℝ) {r m : ℕ}
    (owner : Fin m → Fin (r + 1)) (d : SourceRGVacuumColorDatum (r + 1))
    (i : Fin (r + 1)) (edgeType : Fin m → Fin 3) :
    let t : Fin (d.family.words i).length := ⟨0, by rw [d.length]; omega⟩
    {z : Fin (d.family.words i).length → JetLeg × Pt // (z t).2 = 0} ×
      ({j : Fin m // owner j = i} → Pt) → ℝ :=
  fun y =>
    let α := Prod.fst ∘ y.1.val
    let x := Prod.snd ∘ y.1.val
    let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ y.2)
    let edge (j : {j : Fin m // owner j = i}) := (selectedPatchFourierCoord (y.2 j), edgeType j.val)
    ‖(s : ℂ) ^ jetWordOrder α *
      (if d.mask i α then U (bulkVacuumAllocatedWord owner i edge) (d.family.words i).length α x else 0)‖ *
      Real.exp (κ * Real.sqrt (s * Metric.diam X))

/-- The vacuum spatial estimate expressed on the complete concrete bulk
row, with the allocation and connected factorials present. All physical
source positions enter the same diameter, so the estimate applies to
split as well as contact source images. -/
theorem bulkVacuumBBFRow_spatial_mass_le_of_childMasses {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {κ s Cint Cgram Cpoint : ℝ} (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖g.value l b‖ * jetKernelOneStepLineWeight κ s (l.2 - b.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order)))
    (e : SourceWord) (rootMark : Fin e.length)
    (hU : ∀ f t n α x,
      ‖U (f.map (fun u => (u.1 + selectedPatchFourierCoord t, u.2))) n α (fun j => x j + t)‖ =
        ‖U f n α x‖)
    (r : ℕ) (owner : Fin e.length → Fin (r + 1)) (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (N : Fin (r + 1) → ℝ) :
    let a := d.family
    let pivot (i : Fin (r + 1)) : Fin (a.words i).length :=
      ⟨0, by change 0 < (d.family.words i).length; rw [d.length]; omega⟩
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Pt) (v : {j : Fin e.length // owner j = i} → CoefficientRgEdge) :=
      if d.mask i α then U (bulkVacuumAllocatedWord owner i v) (a.words i).length α x else 0
    let child (i : Fin (r + 1)) := bulkVacuumRawChild U κ s owner d i (fun j => (e.get j).2)
    (∀ i, Summable (child i) ∧ (∑' y, child i y) ≤ ((a.words i).length.factorial : ℝ) * N i) →
    let M := Finset.univ.image owner
    let q := (∑ i, (d.degree i + 2)) / 2
    let spatial := (Cgram * s) ^ (q - r) *
      ((Cpoint * s ^ 3) ^ (M.card - 1) * (Cint * s) ^ (r + 1 - M.card))
    let row (z : BulkVacuumOccurrences d) :=
      Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e.get)) *
        ‖bulkVacuumBBFRow g U e ⟨r, d, owner, z, h⟩‖
    Summable row ∧ (∑' z, row z) ≤ sourceAllocationFactor owner * (spatial * ∏ i, N i) /
      (((r + 1).factorial : ℝ) * (s ^ 2) ^ r) := by
  intro a pivot K child hChild M q spatial row
  let root := owner rootMark
  have hroot : root ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let pins := (Finset.univ : Finset {v : Fin (r + 1) // v ≠ root}).filter (fun i => i.val ∈ M)
  let mark (i : pins) : Fin e.length :=
    (Finset.mem_image.mp (Finset.mem_filter.mp i.property).2).choose
  have hm (i : pins) : owner (mark i) = i.val.val :=
    (Finset.mem_image.mp (Finset.mem_filter.mp i.property).2).choose_spec.2
  have hpins : pins.card = M.card - 1 := by
    have hmap : pins.map ⟨Subtype.val, Subtype.val_injective⟩ = M.erase root := by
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
      r + 1 - M.card := by
    have hc : Fintype.card {v : Fin (r + 1) // v ≠ root} = r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hc, hpins]
    have := Finset.card_pos.mpr ⟨root, hroot⟩
    omega
  have hK (i) (α) (x) (v) (t : Pt) :
      ‖K i α (fun j => x j + t) (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ =
        ‖K i α x v‖ := by
    unfold K
    split_ifs
    · rw [show (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2)) =
        (fun u : CoefficientRgEdge => (u.1 + selectedPatchFourierCoord t, u.2)) ∘ v from rfl,
        bulkVacuumAllocatedWord_map]
      exact hU _ _ _ _ _
    · rfl
  have hWord (i : Fin (r + 1)) :
      bulkVacuumAllocatedWord owner i (fun j => e.get j.val) = subword e owner i :=
    bulkVacuumAllocatedWord_get e owner i
  have hK' (i) (α) (x) : K i α x (fun j => e.get j.val) =
      sourceRGRawMaskedInput d.family d.mask (fun i => U (subword e owner i)) i α x := by
    simp only [K, sourceRGRawMaskedInput, hWord, a]
  have hSp := allocatedRawVacuum_spatial_mass g G hpoint d.vacuum a h owner e.get
    rootMark pivot pins mark hm K hK N hChild
  let q' := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  have hq : q' = q := by
    have he := d.sum_degree_eq
    dsimp only [q', q]
    dsimp only at he
    omega
  have hlen : h.1.val.toList.length = r := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  simp only [Finset.prod_const, Finset.card_univ, hpins, hlen, hK'] at hSp
  change Fintype.card {v : {v : Fin (r + 1) // v ≠ owner rootMark} // v ∉ pins} =
    r + 1 - M.card at hrest
  rw [hrest] at hSp
  have hconst : 0 ≤ sourceAllocationFactor owner / ((r+1).factorial : ℝ) :=
    div_nonneg (sourceAllocationFactor_le_one owner).1 (by positivity)
  have hratio :
      ‖(((r + 1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
          ∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ))‖ =
        sourceAllocationFactor owner / ((r+1).factorial : ℝ) := by
    rw [mul_assoc, ← sourceAllocationFactor_eq_subword e owner, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (sourceAllocationFactor_le_one owner).1, div_eq_mul_inv, mul_comm]
  have hSum := hSp.1.mul_left (sourceAllocationFactor owner / ((r+1).factorial : ℝ))
  let raw (z : BulkVacuumOccurrences d) :=
    let u := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e.get)) *
      ‖jetKernelOneStepDatumNormalization d.family *
        (jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask
          (fun i => U (subword e owner i))) u *
        renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value z) h.1.val h.2.val)‖
  have hRow (z : BulkVacuumOccurrences d) : row z =
      (sourceAllocationFactor owner / ((r+1).factorial : ℝ)) * raw z := by
    dsimp only [row, bulkVacuumBBFRow, raw]
    rw [norm_mul, norm_mul, hratio, norm_mul (jetKernelOneStepDatumNormalization d.family)]
    ring
  rw [show row = _ from funext hRow]
  refine ⟨hSum, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hSp.2 hconst).trans_eq ?_
  dsimp only [spatial]
  rw [show (firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack) = q from hq]
  ring

end TiltedIsing.Impl.RG.Packet3

