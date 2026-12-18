-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeDatumAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootSeries
import Mathlib.Tactic

/-! # Transfer the complete native datum sum to the ordered field roots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem emittedNative_selfDatum_injective :
    Function.Injective JetKernelOneStepCanonicalSelfIndex.datum := by
  rintro ⟨f, c, S, b⟩ ⟨f', c', S', b'⟩ h
  have hf : f = f' := congrArg (fun d : JetKernelOneStepColorDatum 1 => d.degree 0) h
  subst f'
  have hc : c.val = c'.val := by
    have hR : f - c.val = f - c'.val := congrArg (fun d : JetKernelOneStepColorDatum 1 => d.retained 0) h
    have hc := Finset.mem_range.mp c.property
    have hc' := Finset.mem_range.mp c'.property
    omega
  have he : c = c' := Subtype.ext hc
  subst c'
  let E := jetKernelOneStepCanonicalEquiv (by norm_num : 0 < (1 : ℕ))
  have hc' := congrArg E h
  have hF : (⟨S,b⟩ : Σ T : JetKernelOneStepSelections (fun _ : Fin 1 => f+2) (fun _ => f-c.val),
      JetKernelOneStepColorFiber (fun _ => f) (fun _ => f-c.val) T) = ⟨S',b'⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hc').2)).2
  cases hF
  rfl

private theorem emittedNative_degreeDatum_external {r n : ℕ} {degree : Fin (r+1) → ℕ}
    (u : EmittedNativeDegreeProfile degree n) :
    (emittedNativeDegreeDatum u).external = n :=
  (emittedNativeDegreeDatum u).external_eq.trans (Finset.mem_filter.mp u.1.property).2

/-- Repackage the relative-word summation at the actual output degree
of a datum. Both carriers have the first emitted coordinate pinned. -/
private def emittedNative_wordCast {m n : ℕ} (h : m = n) (hm : 0 < m) (hn : 0 < n) :
    CorrectionRetainedWord (⟨0, hm⟩ : Fin m) 2 ≃ CorrectionRetainedWord (⟨0, hn⟩ : Fin n) 2 := by
  subst n
  exact Equiv.refl _

private theorem emittedNative_allocatedEnvelope_cast
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (typ : Fin 2 → Fin 3) {k n : ℕ} (d : JetKernelOneStepColorDatum (k+1))
    (h : d.external = n) (hn : 0 < n) (z : CorrectionRetainedWord (⟨0,hn⟩ : Fin n) 2) :
    let v := (emittedNative_wordCast h (lt_of_lt_of_le Nat.zero_lt_two d.nonconstant) hn).symm z
    correctionRetainedWordWeight κ s v * vacuumPlanarAllocatedCorrectionEnvelope g d U
      (List.ofFn fun j => (selectedPatchFourierCoord (v.2 j),typ j))
      d.external (Prod.fst ∘ v.1.val) (Prod.snd ∘ v.1.val) =
    correctionRetainedWordWeight κ s z * vacuumPlanarAllocatedCorrectionEnvelope g d U
      (List.ofFn fun j => (selectedPatchFourierCoord (z.2 j),typ j))
      n (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) := by
  subst n
  rfl

private abbrev ContractedFieldRoot :=
  JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k, JetKernelOneStepColorDatum (k+2))

private abbrev NativeFieldDatum := Σ r : ℕ, JetKernelOneStepColorDatum (r+1)

private noncomputable def nativeFieldDatum : ContractedFieldRoot → NativeFieldDatum
  | .inl k => ⟨0,k.datum⟩
  | .inr ⟨r,d⟩ => ⟨r+1,d⟩

private theorem nativeFieldDatum_injective : Function.Injective nativeFieldDatum := by
  intro i j hij
  rcases i with i | ⟨i,d⟩ <;> rcases j with j | ⟨j,d'⟩
  · exact congrArg Sum.inl
      (emittedNative_selfDatum_injective (eq_of_heq (Sigma.mk.inj_iff.mp hij).2))
  · have h := congrArg Sigma.fst hij
    change 0 = j+1 at h
    omega
  · have h := congrArg Sigma.fst hij
    change i+1 = 0 at h
    omega
  · have h : i+1 = j+1 := congrArg Sigma.fst hij
    have hR : i = j := Nat.add_right_cancel h
    subst j
    have hD := eq_of_heq (Sigma.mk.inj_iff.mp hij).2
    subst d'
    rfl

private abbrev NativeRelativeAddress (n : ℕ) :=
  Σ r : ℕ, Σ degree : Fin (r+1) → ℕ, Σ v : EmittedNativeDegreeProfile degree n,
    EmittedNativeDatumWord v

private abbrev NativeRootWord {n : ℕ} (hn : 0 < n) :=
  CorrectionRetainedWord (⟨0,hn⟩ : Fin n) 2 × ContractedFieldRoot

private abbrev NativeRootInDegree {n : ℕ} (hn : 0 < n) :=
  {u : NativeRootWord hn // (nativeFieldDatum u.2).2.external = n}

private noncomputable def nativeFieldProfile {r n : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (h : d.external = n) : EmittedNativeDegreeProfile d.degree n :=
  ⟨⟨d.retained, Finset.mem_filter.mpr ⟨d.retained_mem, d.external_eq.symm.trans h⟩⟩,
    d.selection, ⟨d.color,d.balanced,d.nonconstant,d.even⟩⟩

private theorem nativeFieldProfile_datum {r n : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (h : d.external = n) : emittedNativeDegreeDatum (nativeFieldProfile d h) = d := by
  cases d
  rfl

private noncomputable def nativeFieldWordCast {n : ℕ} (hn : 0 < n)
    (u : NativeRootInDegree hn) :=
  emittedNative_wordCast (emittedNative_degreeDatum_external
    (nativeFieldProfile (nativeFieldDatum u.val.2).2 u.property))
    (lt_of_lt_of_le Nat.zero_lt_two (nativeFieldDatum u.val.2).2.nonconstant) hn

private noncomputable def nativeFieldRootAddress {n : ℕ} (hn : 0 < n)
    (u : NativeRootInDegree hn) : NativeRelativeAddress n :=
  ⟨(nativeFieldDatum u.val.2).1, (nativeFieldDatum u.val.2).2.degree,
    nativeFieldProfile (nativeFieldDatum u.val.2).2 u.property,
    (nativeFieldWordCast hn u).symm u.val.1⟩

private theorem nativeFieldRootAddress_datum {n : ℕ} (hn : 0 < n) (u : NativeRootInDegree hn) :
    (⟨(nativeFieldRootAddress hn u).1, emittedNativeDegreeDatum
      (nativeFieldRootAddress hn u).2.2.1⟩ : NativeFieldDatum) = nativeFieldDatum u.val.2 := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (nativeFieldProfile_datum _ u.property)

private theorem nativeFieldRootAddress_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (nativeFieldRootAddress hn) := by
  intro u v h
  have hd := (nativeFieldRootAddress_datum hn u).symm.trans
    ((congrArg (fun x : NativeRelativeAddress n =>
      (⟨x.1, emittedNativeDegreeDatum x.2.2.1⟩ : NativeFieldDatum)) h).trans
        (nativeFieldRootAddress_datum hn v))
  have huv := nativeFieldDatum_injective hd
  obtain ⟨⟨w,i⟩,hi⟩ := u
  obtain ⟨⟨w',j⟩,hj⟩ := v
  change i = j at huv
  subst j
  have hw : (nativeFieldWordCast hn ⟨(w,i),hi⟩).symm w =
      (nativeFieldWordCast hn ⟨(w,i),hi⟩).symm w' :=
    eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2)).2
  exact Subtype.ext (Prod.ext ((nativeFieldWordCast hn ⟨(w,i),hi⟩).symm.injective hw) rfl)

private noncomputable def nativeGroupedAllocation
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (typ : Fin 2 → Fin 3) {n : ℕ} (x : NativeRelativeAddress n) :=
  ∑ a : Fin 2 → Fin (x.1+1), emittedNativeSeriesRow g U κ s typ n ⟨x.1,a,x.2⟩

private theorem nativeGroupedAllocation_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (hs : 0 ≤ s) (typ : Fin 2 → Fin 3) (n : ℕ)
    (h : Summable (emittedNativeSeriesRow g U κ s typ n)) :
    Summable (nativeGroupedAllocation g U κ s typ (n := n)) ∧
      (∑' x, nativeGroupedAllocation g U κ s typ (n := n) x) =
        ∑' x, emittedNativeSeriesRow g U κ s typ n x := by
  let X := NativeRelativeAddress n
  let o (x : X) (a : Fin 2 → Fin (x.1+1)) :=
    emittedNativeSeriesRow g U κ s typ n ⟨x.1,a,x.2⟩
  let F := Σ x : X, Fin 2 → Fin (x.1+1)
  let e : F ≃ (Σ r : ℕ, Σ owner : Fin 2 → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
      Σ v : EmittedNativeDegreeProfile degree n, EmittedNativeDatumWord v) :=
    { toFun := fun u => ⟨u.1.1,u.2,u.1.2⟩
      invFun := fun u => ⟨⟨u.1,u.2.2⟩,u.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₀ (u : F) : 0 ≤ o u.1 u.2 := by
    unfold o emittedNativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2).1 (by positivity)) (by positivity)
  have hE := e.summable_iff.mpr h
  have hA := ((summable_sigma_of_nonneg h₀).mp hE).2
  refine ⟨hA.congr (fun x => tsum_fintype _), ?_⟩
  calc
    _ = ∑' x : X, ∑' a : Fin 2 → Fin (x.1+1), o x a :=
      tsum_congr (fun x => (tsum_fintype _).symm)
    _ = ∑' u : F, emittedNativeSeriesRow g U κ s typ n (e u) := hE.tsum_sigma.symm
    _ = _ := e.tsum_eq _

private noncomputable def nativeContractedRootEnvelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (typ : Fin 2 → Fin 3) {n : ℕ} (hn : 0 < n) (u : NativeRootWord hn) :=
  correctionRetainedWordWeight κ s u.1 *
    vacuumPlanarCorrectionRootEnvelope g U
      (List.ofFn fun j => (selectedPatchFourierCoord (u.1.2 j), typ j)) n
      (Prod.fst ∘ u.1.1.val) (Prod.snd ∘ u.1.1.val) (.inr u.2)

private theorem nativeGroupedAllocation_eq_envelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (typ : Fin 2 → Fin 3) {n : ℕ} (hn : 0 < n) (u : NativeRootInDegree hn) :
    nativeGroupedAllocation g U κ s typ (nativeFieldRootAddress hn u) =
      nativeContractedRootEnvelope g U κ s typ hn u.val := by
  let d := emittedNativeDegreeDatum (nativeFieldProfile (nativeFieldDatum u.val.2).2 u.property)
  let v := (nativeFieldWordCast hn u).symm u.val.1
  have hEq : nativeGroupedAllocation g U κ s typ (nativeFieldRootAddress hn u) =
      correctionRetainedWordWeight κ s v * vacuumPlanarAllocatedCorrectionEnvelope g d U
        (List.ofFn fun j => (selectedPatchFourierCoord (v.2 j),typ j))
        d.external (Prod.fst ∘ v.1.val) (Prod.snd ∘ v.1.val) := by
    rw [emittedNative_allocatedEnvelope_eq_relativeRows g U d
      ⟨0,lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ typ κ s v, Finset.mul_sum]
    unfold nativeGroupedAllocation
    apply Finset.sum_congr rfl
    intro a _
    let M := emittedNativeAllocatedDatumRow g U d
      ⟨0,lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ typ a κ s v
    let F := (((nativeFieldDatum u.val.2).1+1).factorial : ℝ)
    change (sourceAllocationFactor a / F) * M = F⁻¹ * (sourceAllocationFactor a * M)
    rw [div_eq_mul_inv, mul_comm (sourceAllocationFactor a) F⁻¹, mul_assoc]
  rw [hEq]
  have h := emittedNative_allocatedEnvelope_cast g U κ s typ d
    (emittedNative_degreeDatum_external _) hn u.val.1
  dsimp only at h
  change correctionRetainedWordWeight κ s v * vacuumPlanarAllocatedCorrectionEnvelope g d U
    (List.ofFn fun j => (selectedPatchFourierCoord (v.2 j),typ j))
    d.external (Prod.fst ∘ v.1.val) (Prod.snd ∘ v.1.val) = _ at h
  rw [h, show d = (nativeFieldDatum u.val.2).2 from nativeFieldProfile_datum _ u.property]
  rcases u with ⟨⟨w, i | ⟨r,i⟩⟩,hi⟩ <;> rfl

private theorem nativeContractedRootEnvelope_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (typ : Fin 2 → Fin 3) {n : ℕ} (hn : 0 < n) (u : NativeRootWord hn)
    (hu : (nativeFieldDatum u.2).2.external ≠ n) :
    nativeContractedRootEnvelope g U κ s typ hn u = 0 := by
  have hzero {k : ℕ} (d : JetKernelOneStepColorDatum (k+1)) (hd : d.external ≠ n) (w : SourceWord)
      (a : Fin n → JetLeg) (z : Fin n → Pt) :
      vacuumPlanarAllocatedCorrectionEnvelope g d U w n a z = 0 := by
    have heq := vacuumPlanar_allocatedEnvelope_eq_sector g d U w n a z
    unfold sourceRGRawSector at heq
    rw [dite_eq_right (Ne.symm hd)] at heq
    exact Complex.ofReal_eq_zero.mp heq
  rcases u with ⟨w,i | ⟨r,i⟩⟩
  · simp only [nativeContractedRootEnvelope, vacuumPlanarCorrectionRootEnvelope, hzero i.datum hu, mul_zero]
  · simp only [nativeContractedRootEnvelope, vacuumPlanarCorrectionRootEnvelope, hzero i hu, mul_zero]

/-- The allocated native series controls the joint relative-word mass of
all noncarry ordered field roots. Contracted self indices inject into
the arity-one fibre. -/
theorem emittedNative_contractedRoots_mass_le_of_series
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (hs : 0 ≤ s) (typ : Fin 2 → Fin 3) {n : ℕ} (hn : 0 < n) :
    Summable (emittedNativeSeriesRow g U κ s typ n) →
    let Roots := JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k, JetKernelOneStepColorDatum (k+2))
    let pin : Fin n := ⟨0,hn⟩
    let mass (u : CorrectionRetainedWord pin 2 × Roots) :=
      correctionRetainedWordWeight κ s u.1 *
        vacuumPlanarCorrectionRootEnvelope g U
          (List.ofFn fun j => (selectedPatchFourierCoord (u.1.2 j), typ j)) n
          (Prod.fst ∘ u.1.1.val) (Prod.snd ∘ u.1.1.val) (.inr u.2)
    Summable mass ∧ (∑' u, mass u) ≤ ∑' u, emittedNativeSeriesRow g U κ s typ n u := by
  intro h Roots pin mass
  let row := nativeContractedRootEnvelope g U κ s typ hn
  let Y : Set (NativeRootWord hn) := {u | (nativeFieldDatum u.2).2.external = n}
  obtain ⟨hGrouped,hTotal⟩ := nativeGroupedAllocation_summable g U κ s hs typ n h
  have h' : Summable (fun u : Y => row u.val) :=
    (hGrouped.comp_injective (nativeFieldRootAddress_injective hn)).congr
      (nativeGroupedAllocation_eq_envelope g U κ s typ hn)
  have hEq (u : NativeRootWord hn) : Y.indicator row u = row u := by
    by_cases hu : u ∈ Y
    · exact Set.indicator_of_mem hu _
    · exact (Set.indicator_of_notMem hu _).trans
        (nativeContractedRootEnvelope_zero g U κ s typ hn u hu).symm
  have hPos (u : NativeRelativeAddress n) : 0 ≤ nativeGroupedAllocation g U κ s typ u := by
    unfold nativeGroupedAllocation
    apply Finset.sum_nonneg
    intro a _
    unfold emittedNativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one a).1 (by positivity)) (by positivity)
  refine ⟨((summable_subtype_iff_indicator (s := Y) (f := row)).mp h').congr hEq, ?_⟩
  calc
    ∑' u, row u = ∑' u, Y.indicator row u := tsum_congr (fun u => (hEq u).symm)
    _ = ∑' u : Y, row u.val := tsum_subtype Y row |>.symm
    _ = ∑' u : Y, nativeGroupedAllocation g U κ s typ (nativeFieldRootAddress hn u) :=
      tsum_congr (fun u => (nativeGroupedAllocation_eq_envelope g U κ s typ hn u).symm)
    _ ≤ _ := (tsum_comp_le_tsum_of_inj hGrouped hPos (nativeFieldRootAddress_injective hn)).trans_eq hTotal

end TiltedIsing.Impl.RG.Packet3

