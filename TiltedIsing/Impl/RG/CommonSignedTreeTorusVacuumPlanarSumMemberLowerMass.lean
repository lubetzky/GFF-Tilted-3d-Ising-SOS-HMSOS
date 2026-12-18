-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberSpatialMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeJointMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
import Mathlib.Tactic

/-! # Finite-section native mass at zero and one source slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Weak51

-- The two identical tags encode one marked child for the existing rooted
-- estimate. For an ordinary child the tag pins its first field occurrence.
private noncomputable def taggedInput (U : SourceWord → Raw) (pin : Bool) : SourceWord → Raw
  | [] => U []
  | [e, f] => fun n a x =>
    if e = f then
      if pin then
        if hn : 0 < n then
          if e.1 = selectedPatchFourierCoord (x ⟨0, hn⟩) then U [] n a x else 0
        else 0
      else U [e] n a x
    else 0
  | _ => fun _ _ _ => 0

private theorem fourierCoord_add (x y : Pt) :
    selectedPatchFourierCoord (x+y) = selectedPatchFourierCoord x + selectedPatchFourierCoord y := by
  ext <;> simp [selectedPatchFourierCoord, add_comm]

private theorem fourierCoord_injective : Function.Injective (selectedPatchFourierCoord : Pt → ℤ × ℤ) := by
  intro x y h
  have h₁ := congrArg (Prod.fst : ℤ × ℤ → ℤ) h
  have h₂ := congrArg (Prod.snd : ℤ × ℤ → ℤ) h
  exact Prod.ext h₁ (neg_injective h₂)

private theorem taggedInput_translate (U : SourceWord → Raw) (pin : Bool)
    (hU : ∀ u t n α z,
      ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α (fun i => z i+t)‖ =
        ‖U u n α z‖) (u : SourceWord) (t : Pt) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖taggedInput U pin (u.map (fun e => (e.1 + selectedPatchFourierCoord t,e.2)))
      n a (fun i => x i+t)‖ = ‖taggedInput U pin u n a x‖ := by
  let shift (e : CoefficientRgEdge) := (e.1 + selectedPatchFourierCoord t,e.2)
  have hinj : Function.Injective shift := by
    intro e f h
    have h₁ := congrArg (Prod.fst : CoefficientRgEdge → ℤ × ℤ) h
    have h₂ := congrArg (Prod.snd : CoefficientRgEdge → Fin 3) h
    exact Prod.ext (add_right_cancel h₁) h₂
  rcases u with _ | ⟨e, _ | ⟨f, _ | ⟨j, u⟩⟩⟩
  · exact hU [] t n a x
  · rfl
  · change ‖taggedInput U pin [shift e, shift f] n a (fun i => x i+t)‖ =
      ‖taggedInput U pin [e, f] n a x‖
    simp only [taggedInput, hinj.eq_iff]
    by_cases hef : e = f
    · simp only [ite_eq_left hef]
      cases pin
      · exact hU [e] t n a x
      · simp only [ite_true]
        split
        next hn =>
          rw [fourierCoord_add]
          simp only [shift, add_left_inj]
          split
          · exact hU [] t n a x
          · rfl
        next => rfl
    · simp only [ite_eq_right hef]
  · rfl

private theorem summable_of_eq_zero_outside {I J : Type*} {P : I → Prop}
    {f : I → ℝ} {g : J → ℝ} (map : {i // P i} → J) (hinj : Function.Injective map)
    (hg : Summable g) (hEq : ∀ i, f i.val = g (map i)) (hZero : ∀ i, ¬ P i → f i = 0) :
    Summable f := by
  have hs := (hg.comp_injective hinj).congr fun i => (hEq i).symm
  refine (summable_subtype_iff_indicator.mp hs).congr ?_
  intro i
  by_cases hi : P i
  · exact Set.indicator_of_mem hi _
  · exact (Set.indicator_of_notMem hi _).trans (hZero i hi).symm

private theorem twoSlotWord (n : ℕ) (z : CorrectionPositiveWord n 2) (typ : Fin 2 → Fin 3) :
    List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j),typ j)) =
      [(selectedPatchFourierCoord (z.2 0),typ 0),(selectedPatchFourierCoord (z.2 1),typ 1)] := by
  simp [List.ofFn_succ]

private theorem taggedInput_sector_two (U : SourceWord → Raw) (pin : Bool)
    (typ : Fin 2 → Fin 3) (κ ρ s : ℝ)
    (h0 : Summable (correctionSectorRow U (fun j : Fin 0 => j.elim0) κ ρ s))
    (h1 : Summable (correctionSectorRow U (fun _ : Fin 1 => typ 0) κ ρ s)) :
    Summable (correctionSectorRow (taggedInput U pin) typ κ ρ s) := by
  let I := Σ n, CorrectionPositiveWord n 2
  let Same (z : I) : Prop := z.2.2 0 = z.2.2 1 ∧ typ 0 = typ 1
  let weight (z : I) :=
    ρ ^ (z.1+2) * s ^ (((z.1+2 : ℕ) : ℝ)/2 - 2) * correctionRetainedWordWeight κ s z.2
  let coeff (z : I) :=
    taggedInput U pin [(selectedPatchFourierCoord (z.2.2 0),typ 0),
      (selectedPatchFourierCoord (z.2.2 1),typ 1)] (z.1+2)
      (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val)
  have hRow (z : I) :
      correctionSectorRow (taggedInput U pin) typ κ ρ s z = weight z * ‖coeff z‖ := by
    simp only [correctionSectorRow, correctionRelativeSourceMass, twoSlotWord, weight, coeff, mul_assoc]
  have hSame (z : I) :
      (selectedPatchFourierCoord (z.2.2 0),typ 0) =
        (selectedPatchFourierCoord (z.2.2 1),typ 1) ↔ Same z := by
    rw [Prod.mk.injEq, fourierCoord_injective.eq_iff]
  cases pin
  · let forget (z : {z : I // Same z}) : Σ n, CorrectionPositiveWord n 1 :=
      ⟨z.val.1, z.val.2.1, fun _ => z.val.2.2 0⟩
    refine summable_of_eq_zero_outside forget ?_ h1 ?_ ?_
    · rintro ⟨⟨n, x, e⟩, he⟩ ⟨⟨m, y, f⟩, hf⟩ h
      change (⟨n, x, fun _ : Fin 1 => e 0⟩ : Σ n, CorrectionPositiveWord n 1) =
        ⟨m, y, fun _ : Fin 1 => f 0⟩ at h
      obtain rfl : n = m := congrArg Sigma.fst h
      have h' := (Sigma.mk.inj_iff.mp h).2
      have hp := (heq_iff_eq.mp h')
      obtain rfl : x = y := congrArg Prod.fst hp
      have hpos : e 0 = f 0 := congrFun (congrArg Prod.snd hp) 0
      have hmarks : e = f := by
        funext i
        fin_cases i
        · exact hpos
        · exact he.1.symm.trans (hpos.trans hf.1)
      subst f
      rfl
    · intro z
      have hRange : Set.range (rgIntegerDisplacement ∘ z.val.2.2) =
          Set.range (rgIntegerDisplacement ∘ (forget z).2.2) := by
        ext a
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨0, ?_⟩
          fin_cases i
          · rfl
          · exact congrArg rgIntegerDisplacement z.property.1
        · rintro ⟨i, rfl⟩
          exact ⟨0,rfl⟩
      rw [hRow]
      simp only [coeff, taggedInput, (hSame z.val).mpr z.property, ite_true,
        Bool.false_eq_true, ite_false]
      unfold weight correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
      rw [hRange]
      simp [forget, List.ofFn_succ, mul_assoc, ← z.property.1, ← z.property.2]
    · intro z hz
      rw [hRow]
      dsimp only [coeff, taggedInput]
      rw [ite_eq_right ((hSame z).not.mpr hz), norm_zero, mul_zero]
  · let P (z : I) : Prop := Same z ∧ z.2.2 0 = 0
    let forget (z : {z : I // P z}) : Σ n, CorrectionPositiveWord n 0 :=
      ⟨z.val.1, z.val.2.1, Fin.elim0⟩
    refine summable_of_eq_zero_outside forget ?_ h0 ?_ ?_
    · rintro ⟨⟨n, x, e⟩, he⟩ ⟨⟨m, y, f⟩, hf⟩ h
      change (⟨n, x, Fin.elim0⟩ : Σ n, CorrectionPositiveWord n 0) = ⟨m, y, Fin.elim0⟩ at h
      obtain rfl : n = m := congrArg Sigma.fst h
      have hp := heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2
      obtain rfl : x = y := congrArg Prod.fst hp
      have hmarks : e = f := by
        funext i
        fin_cases i
        · exact he.2.trans hf.2.symm
        · exact he.1.1.symm.trans (he.2.trans (hf.2.symm.trans hf.1.1))
      subst f
      rfl
    · intro z
      have hRange : Set.range (rgIntegerDisplacement ∘ z.val.2.2) ⊆
          Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ z.val.2.1.val) := by
        rintro _ ⟨i, rfl⟩
        refine ⟨0, ?_⟩
        change rgIntegerDisplacement (z.val.2.1.val 0).2 =
          rgIntegerDisplacement (z.val.2.2 i)
        rw [z.val.2.1.property]
        fin_cases i
        · exact congrArg rgIntegerDisplacement z.property.2.symm
        · exact congrArg rgIntegerDisplacement (z.property.1.1.symm.trans z.property.2).symm
      have hPos : (Prod.snd ∘ z.val.2.1.val) ⟨0, by omega⟩ = 0 := z.val.2.1.property
      rw [hRow]
      dsimp only [coeff, taggedInput]
      rw [ite_eq_left ((hSame z.val).mpr z.property.1)]
      simp only [ite_true, dite_eq_left (by omega : 0 < z.val.1+2), hPos, z.property.2]
      unfold weight correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
      rw [Set.union_eq_left.mpr hRange]
      simp [forget, mul_assoc]
    · intro z hz
      rw [hRow]
      by_cases h : Same z
      · have h0 : z.2.2 0 ≠ 0 := fun hp => hz ⟨h,hp⟩
        have hPos : (Prod.snd ∘ z.2.1.val) ⟨0, by omega⟩ = 0 := z.2.1.property
        dsimp only [coeff, taggedInput]
        rw [ite_eq_left ((hSame z).mpr h)]
        simp only [ite_true, dite_eq_left (by omega : 0 < z.1+2), hPos,
          ite_eq_right (fourierCoord_injective.ne h0), norm_zero, mul_zero]
      · dsimp only [coeff, taggedInput]
        rw [ite_eq_right ((hSame z).not.mpr h), norm_zero, mul_zero]

private theorem taggedInput_sector (U : SourceWord → Raw) (pin : Bool)
    (κ ρ s : ℝ)
    (hSector : ∀ {m : ℕ}, m ≤ 1 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s)) :
    ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow (taggedInput U pin) typ κ ρ s) := by
  intro m hm typ
  interval_cases m
  · exact hSector (by decide) typ
  · convert (summable_zero : Summable fun _ : Σ n, CorrectionPositiveWord n 1 => (0 : ℝ)) using 1
    funext z
    simp [correctionSectorRow, correctionRelativeSourceMass, List.ofFn_succ, taggedInput]
  · exact taggedInput_sector_two U pin typ κ ρ s (hSector (by decide) _) (hSector (by decide) _)

private theorem taggedInput_repeated_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw) (pin : Bool)
    {κ ρ s Ci Cg Cp H lo x : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (G : JetKernelTreeShellControl g κ s Ci Cg)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
      Cp * s^(1+(a.1.2.order+b.1.2.order)))
    (hp : 0 ≤ Cp) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cg ≤ ρ)
    (hB : ∀ w t n a z, ‖B (w.map (fun u => (u.1+selectedPatchFourierCoord t,u.2))) n a
      (fun i => z i+t)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ}, m ≤ 1 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (hsmall : 2 * max (Cp/Cg) (Ci/Cg) * x < 1)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s) (e : CoefficientRgEdge) :
    Summable (fun j : BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g (taggedInput B pin) [e,e] j‖) := by
  let Γ := torusFirstStepModePeriodLattice T
  have h := vacuumPlanar_bulkVacuum_jointMass_of_rawSectors g (taggedInput B pin) hκ hH hlo G
    hpoint hp hρ hρg (taggedInput_translate B pin hB) (taggedInput_sector B pin κ ρ s
      (fun hm typ => hSector hm typ)) hOrd hsmall T hshape hsize e
  have hzero : (repeatedSourceImageEquiv Γ e 0).val = e := by
    rcases e with ⟨⟨x,y⟩,t⟩
    simp [repeatedSourceImageEquiv]
  have hj := h.comp_injective (i := fun j : BulkVacuumRowIndex 2 => ((0 : Γ), j))
    (fun _ _ he => congrArg Prod.snd he)
  change Summable (fun j : BulkVacuumRowIndex 2 =>
    ‖bulkVacuumBBFRow g (taggedInput B pin) [e,(repeatedSourceImageEquiv Γ e 0).val] j‖) at hj
  rwa [hzero] at hj

private theorem subword_const_pair {r : ℕ} (i j : Fin r) (e : CoefficientRgEdge) :
    subword [e,e] (fun _ => i) j = if i = j then [e,e] else [] := by
  by_cases h : i = j <;> simp [subword, List.ofFn_succ, h]

private theorem subword_const_single {r : ℕ} (i j : Fin r) (e : CoefficientRgEdge) :
    subword [e] (fun _ => i) j = if i = j then [e] else [] := by
  by_cases h : i = j <;> simp [subword, List.ofFn_succ, h]

private theorem pair_allocation {r : ℕ} (i : Fin r) (e : CoefficientRgEdge) :
    (([e,e] : SourceWord).length.factorial : ℂ)⁻¹ *
      (∏ j, (((subword [e,e] (fun _ => i) j).length.factorial : ℕ) : ℂ)) = 1 := by
  simp only [subword_const_pair]
  have h (j : Fin r) : (((if i = j then [e,e] else []).length.factorial : ℕ) : ℂ) =
      if j = i then 2 else 1 := by
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [h, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  norm_num

private theorem single_allocation {r : ℕ} (i : Fin r) (e : CoefficientRgEdge) :
    (([e] : SourceWord).length.factorial : ℂ)⁻¹ *
      (∏ j, (((subword [e] (fun _ => i) j).length.factorial : ℕ) : ℂ)) = 1 := by
  simp only [subword_const_single]
  have h (j : Fin r) : (((if i = j then [e] else []).length.factorial : ℕ) : ℂ) = 1 := by
    split <;> simp
  simp [h]

private theorem row_norm_le_of_child_norm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U B : SourceWord → Raw) (e f : SourceWord)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r+1))
    (owner : Fin e.length → Fin (r+1)) (tag : Fin f.length → Fin (r+1))
    (z : BulkVacuumOccurrences d) (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (he : (e.length.factorial : ℂ)⁻¹ *
      (∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) = 1)
    (hf : (f.length.factorial : ℂ)⁻¹ *
      (∏ i, (((subword f tag i).length.factorial : ℕ) : ℂ)) = 1) :
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    (∀ i : Fin (r+1),
      let a (j : Fin (d.family.words i).length) := (occ ((d.family.words i).get j)).1
      let x (j : Fin (d.family.words i).length) := (occ ((d.family.words i).get j)).2
      ‖U (subword e owner i) (d.family.words i).length a x‖ ≤
        ‖B (subword f tag i) (d.family.words i).length a x‖) →
    ‖bulkVacuumBBFRow g U e ⟨r,d,owner,z,h⟩‖ ≤ ‖bulkVacuumBBFRow g B f ⟨r,d,tag,z,h⟩‖ := by
  intro occ hChild
  simp only [bulkVacuumBBFRow, mul_assoc (((r+1).factorial : ℂ)⁻¹), he, hf, mul_one, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold jetKernelOneStepInputProduct sourceRGRawMaskedInput
  rw [norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · exact hChild i
  · rfl

private def tagSingle : BulkVacuumRowIndex 1 → BulkVacuumRowIndex 2
  | ⟨r,d,owner,z,h⟩ => ⟨r,d,fun _ => owner 0,z,h⟩

private theorem tagSingle_injective : Function.Injective tagSingle := by
  let erase : BulkVacuumRowIndex 2 → BulkVacuumRowIndex 1 :=
    fun ⟨r,d,owner,z,h⟩ => ⟨r,d,fun _ => owner 0,z,h⟩
  have hl : Function.LeftInverse erase tagSingle := by
    rintro ⟨r,d,owner,z,h⟩
    change (⟨r,d,fun _ => owner 0,z,h⟩ : BulkVacuumRowIndex 1) = ⟨r,d,owner,z,h⟩
    have he : (fun _ : Fin 1 => owner 0) = owner :=
      funext fun i => congrArg owner (Fin.eq_zero i).symm
    rw [he]
  exact hl.injective

private def tagOrdinary : BulkVacuumRowIndex 0 → BulkVacuumRowIndex 2
  | ⟨r,d,_,z,h⟩ => ⟨r,d,fun _ => 0,z,h⟩

private theorem tagOrdinary_injective : Function.Injective tagOrdinary := by
  let erase : BulkVacuumRowIndex 2 → BulkVacuumRowIndex 0 :=
    fun ⟨r,d,_,z,h⟩ => ⟨r,d,Fin.elim0,z,h⟩
  have hl : Function.LeftInverse erase tagOrdinary := by
    rintro ⟨r,d,owner,z,h⟩
    change (⟨r,d,Fin.elim0,z,h⟩ : BulkVacuumRowIndex 0) = ⟨r,d,owner,z,h⟩
    rw [show (Fin.elim0 : Fin 0 → Fin (r+1)) = owner from Subsingleton.elim _ _]
  exact hl.injective

private theorem spatialSingle_of_tagged
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (e : CoefficientRgEdge)
    (hU : ∀ w, w.length ≤ 1 → ∀ n, 2 ≤ n →
      ∀ (a : Fin n → JetLeg) (x : Fin n → Pt), ‖U w n a x‖ ≤ ‖B w n a x‖)
    (h : Summable (fun j : BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g (taggedInput B false) [e,e] j‖)) :
    Summable (fun j : BulkVacuumRowIndex 1 => ‖bulkVacuumBBFRow g U [e] j‖) := by
  apply (h.comp_injective tagSingle_injective).of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨r,d,owner,z,j⟩
  have he : owner = fun _ => owner 0 := funext fun i => congrArg owner (Fin.eq_zero i)
  rw [he]
  apply row_norm_le_of_child_norm_le g U (taggedInput B false) [e] [e,e] r d _ _ z j
    (single_allocation (owner 0) e) (pair_allocation (owner 0) e)
  intro i a x
  rw [subword_const_single, subword_const_pair]
  have hd : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  split
  · simpa [taggedInput] using hU [e] (by simp) _ hd a x
  · exact hU [] (by simp) _ hd a x

private theorem spatialOrdinary_of_tagged
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (V : Finset Pt)
    (hU : ∀ n, 2 ≤ n → ∀ (a : Fin n → JetLeg) (x : Fin n → Pt), ‖U [] n a x‖ ≤ ‖B [] n a x‖)
    (h : ∀ v : V, Summable (fun j : BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g (taggedInput B true) [(selectedPatchFourierCoord v.val,0),
        (selectedPatchFourierCoord v.val,0)] j‖)) :
    Summable (fun j : BulkVacuumRowIndex 0 => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) [] j‖) := by
  let M (v : V) (j : BulkVacuumRowIndex 0) :=
    ‖bulkVacuumBBFRow g (taggedInput B true) [(selectedPatchFourierCoord v.val,0),
      (selectedPatchFourierCoord v.val,0)] (tagOrdinary j)‖
  have hM (v : V) : Summable (M v) := (h v).comp_injective tagOrdinary_injective
  have hs : Summable (fun j => ∑ v : V, M v j) := by
    exact summable_sum (fun v _ => hM v)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨r,d,owner,z,j⟩
  rw [vacuumPlanarSpatial_bulkVacuumHistory_restrict]
  split
  next hz =>
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let k : Fin (d.family.words (0 : Fin (r+1))).length := ⟨0, by rw [d.length]; omega⟩
    let v : V := ⟨(occ ((d.family.words 0).get k)).2, hz _⟩
    let e : CoefficientRgEdge := (selectedPatchFourierCoord v.val, 0)
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => M v ⟨r,d,owner,z,j⟩)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v))
    apply row_norm_le_of_child_norm_le g U (taggedInput B true) [] [e,e] r d owner _ z j
      (by simp [subword]) (pair_allocation (0 : Fin (r+1)) e)
    intro i a x
    have hd : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
    have he : subword [] owner i = [] := rfl
    rw [he, subword_const_pair]
    by_cases hi : i = 0
    · subst i
      simp only [taggedInput, ite_true, dite_eq_left (by omega : 0 < (d.family.words (0 : Fin (r+1))).length)]
      have hv : e.1 = selectedPatchFourierCoord (x ⟨0, by omega⟩) := rfl
      rw [ite_eq_left hv]
      exact hU _ hd a x
    · rw [ite_eq_right (Ne.symm hi)]
      exact hU _ hd a x
  next => exact (norm_zero.trans_le (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- On a finite field section, the native vacuum rows at source degrees zero
and one have summable absolute mass under the same native reserve as the
two-source rows. Only the zero-source bound uses the cardinality of the
section, by summing over the position of the first field. -/
theorem vacuumPlanar_memberSpatialLower_summable_of_rawSectors
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (V : Finset Pt)
    {κ ρ s Ci Cg Cp H lo x : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (G : JetKernelTreeShellControl g κ s Ci Cg)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
      Cp * s^(1+(a.1.2.order+b.1.2.order)))
    (hp : 0 ≤ Cp) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cg ≤ ρ)
    (hB : ∀ w t n a z, ‖B (w.map (fun u => (u.1+selectedPatchFourierCoord t,u.2))) n a
      (fun i => z i+t)‖ = ‖B w n a z‖)
    (hSector : ∀ {m : ℕ}, m ≤ 1 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (hsmall : 2 * max (Cp/Cg) (Ci/Cg) * x < 1)
    (hU : ∀ w, w.length ≤ 1 → ∀ n, 2 ≤ n →
      ∀ (a : Fin n → JetLeg) (y : Fin n → Pt), ‖U w n a y‖ ≤ ‖B w n a y‖)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s) :
    let UV := vacuumPlanarSpatialRestrict V U
    Summable (fun j : BulkVacuumRowIndex 0 => ‖bulkVacuumBBFRow g UV [] j‖) ∧
      ∀ e : CoefficientRgEdge, Summable (fun j : BulkVacuumRowIndex 1 => ‖bulkVacuumBBFRow g UV [e] j‖) := by
  intro UV
  have hTagged (pin : Bool) (e : CoefficientRgEdge) :=
    taggedInput_repeated_summable g B pin hκ hH hlo G hpoint hp hρ hρg hB
      (fun hm typ => hSector hm typ) hOrd hsmall T hshape hsize e
  refine ⟨spatialOrdinary_of_tagged g U B V (hU [] (by simp))
    (fun v => hTagged true (selectedPatchFourierCoord v.val,0)), ?_⟩
  intro e
  apply spatialSingle_of_tagged g UV B e _ (hTagged false e)
  intro w hw n hn a y
  unfold UV vacuumPlanarSpatialRestrict
  split
  · exact hU w hw n hn a y
  · simp

/-- The expanded correction envelope controls both lower-source native
series on the finite section. The strict native reserve is paid by its
ordinary expanded roots. -/
theorem vacuumPlanar_memberSpatialLower_summable_of_expandedRoots
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (U E : SourceWord → Raw)
    (V : Finset Pt)
    {κ ρ s Ci Cg Cp H lo x : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (G : JetKernelTreeShellControl g κ s Ci Cg)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
      Cp * s^(1+(a.1.2.order+b.1.2.order)))
    (hp : 0 ≤ Cp) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cg ≤ ρ)
    (hE : ∀ t w n a z, ‖E (w.map (fun u => (u.1+selectedPatchFourierCoord t,u.2))) n a
      (fun i => z i+t)‖ = ‖E w n a z‖)
    (hSector : ∀ {m : ℕ}, m ≤ 1 → ∀ typ : Fin m → Fin 3,
      Summable (fun j : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s j.1 j.2))
    (hOrd : (∑' j : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot,
      vacuumPlanarCorrectionSectorRoot gc E (fun i => i.elim0) κ ρ s j.1 j.2) < x)
    (hsmall : 2 * max (Cp/Cg) (Ci/Cg) * x < 1)
    (hU : ∀ w n a y, ‖U w n a y‖ ≤ ‖E w n a y‖)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (hsize : lo ≤ (T.scale : ℝ) * s)
    (e : CoefficientRgEdge) (hA : VacuumPlanarExpandedActivityMass gc g E T e) :
    let UV := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    Summable (fun j : BulkVacuumRowIndex 0 => ‖bulkVacuumBBFRow g UV [] j‖) ∧
      ∀ f : CoefficientRgEdge, Summable (fun j : BulkVacuumRowIndex 1 => ‖bulkVacuumBBFRow g UV [f] j‖) := by
  intro UV
  obtain ⟨hHistory, hRoot, _⟩ := hA
  let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
  let K := vacuumPlanarSpatialRestrict V U
  have hK (w n a y) : ‖K w n a y‖ ≤ ‖E w n a y‖ := by
    unfold K vacuumPlanarSpatialRestrict
    split
    · exact hU w n a y
    · simp
  have hRows {m : ℕ} (hm : m ≤ 1) (typ : Fin m → Fin 3) :=
    vacuumPlanar_correctionSector_summable_of_expandedRoots gc E typ κ hρ.le G.scale_pos (hSector hm typ)
  apply vacuumPlanar_memberSpatialLower_summable_of_rawSectors g (orderedField gc K) B V
    hκ hH hlo G hpoint hp hρ hρg _ (fun hm typ => (hRows hm typ).1)
    ((hRows (by decide : 0 ≤ 1) (fun i => i.elim0)).2.trans_lt hOrd) hsmall _ T hshape hsize
  · intro w t n a y
    exact congrArg norm (vacuumPlanarCorrectedCoefficientEnvelope_translate_of_input gc E t
      (fun a => (a.1 + selectedPatchFourierCoord t,a.2)) (hE t) w n a y)
  · intro w hw n hn a y
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have h := (vacuumPlanar_orderedField_limit_of_expandedEnvelope
      (l := pure ()) gc (fun _ : Unit => K) K E w (k+2) a y
      (fun _ _ _ _ => tendsto_const_nhds) (fun _ => hK) hK (hHistory w)
      (hRoot w (hw.trans (by decide)) k a y)).1 ()
    exact h.trans (by simpa only [B, vacuumPlanarCorrectedCoefficientEnvelope, Complex.norm_real]
      using Real.le_norm_self (∑' i, vacuumPlanarCorrectionRootEnvelope gc E w (k+2) a y i))

end TiltedIsing.Impl.RG.Packet3

