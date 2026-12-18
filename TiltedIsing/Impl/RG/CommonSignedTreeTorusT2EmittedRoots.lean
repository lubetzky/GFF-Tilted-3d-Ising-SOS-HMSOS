-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeRootMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Native absolute root sums on arbitrary ordered sectors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Repackage the relative-word summation at the actual output degree
of a datum. Both carriers have the first emitted coordinate pinned. -/
private def physicalT2_wordCast {m n M : ℕ} (h : m = n) (hm : 0 < m) (hn : 0 < n) :
    CorrectionRetainedWord (⟨0, hm⟩ : Fin m) M ≃ CorrectionRetainedWord (⟨0, hn⟩ : Fin n) M := by
  subst n
  exact Equiv.refl _

private theorem physicalT2_allocatedEnvelope_cast
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) {M : ℕ} (typ : Fin M → Fin 3) {k n : ℕ} (d : JetKernelOneStepColorDatum (k+1))
    (h : d.external = n) (hn : 0 < n) (z : CorrectionRetainedWord (⟨0,hn⟩ : Fin n) M) :
    let v := (physicalT2_wordCast (M := M) h (lt_of_lt_of_le Nat.zero_lt_two d.nonconstant) hn).symm z
    correctionRetainedWordWeight κ s v * vacuumPlanarAllocatedCorrectionEnvelope g d U
      (List.ofFn fun j => (selectedPatchFourierCoord (v.2 j),typ j))
      d.external (Prod.fst ∘ v.1.val) (Prod.snd ∘ v.1.val) =
    correctionRetainedWordWeight κ s z * vacuumPlanarAllocatedCorrectionEnvelope g d U
      (List.ofFn fun j => (selectedPatchFourierCoord (z.2 j),typ j))
      n (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) := by
  subst n
  rfl

private abbrev PhysicalT2NativeRelativeAddress (M n : ℕ) :=
  Σ r : ℕ, Σ degree : Fin (r+1) → ℕ, Σ v : EmittedNativeDegreeProfile degree n,
    PhysicalT2NativeDatumWord M v

private abbrev PhysicalT2NativeRootWord {M n : ℕ} (hn : 0 < n) :=
  CorrectionRetainedWord (⟨0,hn⟩ : Fin n) M × ContractedFieldRoot

private abbrev PhysicalT2NativeRootInDegree {M n : ℕ} (hn : 0 < n) :=
  {u : PhysicalT2NativeRootWord (M := M) hn // (nativeFieldDatum u.2).2.external = n}

private noncomputable def physicalT2_nativeFieldWordCast {M n : ℕ} (hn : 0 < n)
    (u : PhysicalT2NativeRootInDegree (M := M) hn) :=
  physicalT2_wordCast (M := M) (emittedNative_degreeDatum_external
    (nativeFieldProfile (nativeFieldDatum u.val.2).2 u.property))
    (lt_of_lt_of_le Nat.zero_lt_two (nativeFieldDatum u.val.2).2.nonconstant) hn

private noncomputable def physicalT2_nativeFieldRootAddress {M n : ℕ} (hn : 0 < n)
    (u : PhysicalT2NativeRootInDegree (M := M) hn) : PhysicalT2NativeRelativeAddress M n :=
  ⟨(nativeFieldDatum u.val.2).1, (nativeFieldDatum u.val.2).2.degree,
    nativeFieldProfile (nativeFieldDatum u.val.2).2 u.property,
    (physicalT2_nativeFieldWordCast hn u).symm u.val.1⟩

private theorem physicalT2_nativeFieldRootAddress_datum {M n : ℕ} (hn : 0 < n) (u : PhysicalT2NativeRootInDegree (M := M) hn) :
    (⟨(physicalT2_nativeFieldRootAddress hn u).1, emittedNativeDegreeDatum
      (physicalT2_nativeFieldRootAddress hn u).2.2.1⟩ : NativeFieldDatum) = nativeFieldDatum u.val.2 := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (nativeFieldProfile_datum _ u.property)

private theorem physicalT2_nativeFieldRootAddress_injective {M n : ℕ} (hn : 0 < n) :
    Function.Injective (physicalT2_nativeFieldRootAddress (M := M) hn) := by
  intro u v h
  have hd := (physicalT2_nativeFieldRootAddress_datum hn u).symm.trans
    ((congrArg (fun x : PhysicalT2NativeRelativeAddress M n =>
      (⟨x.1, emittedNativeDegreeDatum x.2.2.1⟩ : NativeFieldDatum)) h).trans
        (physicalT2_nativeFieldRootAddress_datum hn v))
  have huv := nativeFieldDatum_injective hd
  obtain ⟨⟨w,i⟩,hi⟩ := u
  obtain ⟨⟨w',j⟩,hj⟩ := v
  change i = j at huv
  subst j
  have hw : (physicalT2_nativeFieldWordCast hn ⟨(w,i),hi⟩).symm w =
      (physicalT2_nativeFieldWordCast hn ⟨(w,i),hi⟩).symm w' :=
    eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2)).2
  exact Subtype.ext (Prod.ext ((physicalT2_nativeFieldWordCast hn ⟨(w,i),hi⟩).symm.injective hw) rfl)

private noncomputable def physicalT2_nativeGroupedAllocation
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) {M : ℕ} (typ : Fin M → Fin 3) {n : ℕ} (x : PhysicalT2NativeRelativeAddress M n) :=
  ∑ a : Fin M → Fin (x.1+1), physicalT2_nativeSeriesRow g U κ s typ n ⟨x.1,a,x.2⟩

private theorem physicalT2_nativeGroupedAllocation_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (hs : 0 ≤ s) {M : ℕ} (typ : Fin M → Fin 3) (n : ℕ)
    (h : Summable (physicalT2_nativeSeriesRow g U κ s typ n)) :
    Summable (physicalT2_nativeGroupedAllocation g U κ s typ (n := n)) ∧
      (∑' x, physicalT2_nativeGroupedAllocation g U κ s typ (n := n) x) =
        ∑' x, physicalT2_nativeSeriesRow g U κ s typ n x := by
  let X := PhysicalT2NativeRelativeAddress M n
  let o (x : X) (a : Fin M → Fin (x.1+1)) :=
    physicalT2_nativeSeriesRow g U κ s typ n ⟨x.1,a,x.2⟩
  let F := Σ x : X, Fin M → Fin (x.1+1)
  let e : F ≃ (Σ r : ℕ, Σ owner : Fin M → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
      Σ v : EmittedNativeDegreeProfile degree n, PhysicalT2NativeDatumWord M v) :=
    { toFun := fun u => ⟨u.1.1,u.2,u.1.2⟩
      invFun := fun u => ⟨⟨u.1,u.2.2⟩,u.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₀ (u : F) : 0 ≤ o u.1 u.2 := by
    unfold o physicalT2_nativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2).1 (by positivity)) (by positivity)
  have hE := e.summable_iff.mpr h
  have hA := ((summable_sigma_of_nonneg h₀).mp hE).2
  refine ⟨hA.congr (fun x => tsum_fintype _), ?_⟩
  calc
    _ = ∑' x : X, ∑' a : Fin M → Fin (x.1+1), o x a :=
      tsum_congr (fun x => (tsum_fintype _).symm)
    _ = ∑' u : F, physicalT2_nativeSeriesRow g U κ s typ n (e u) := hE.tsum_sigma.symm
    _ = _ := e.tsum_eq _

private noncomputable def physicalT2_nativeContractedRootEnvelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) {M : ℕ} (typ : Fin M → Fin 3) {n : ℕ} (hn : 0 < n) (u : PhysicalT2NativeRootWord (M := M) hn) :=
  correctionRetainedWordWeight κ s u.1 *
    vacuumPlanarCorrectionRootEnvelope g U
      (List.ofFn fun j => (selectedPatchFourierCoord (u.1.2 j), typ j)) n
      (Prod.fst ∘ u.1.1.val) (Prod.snd ∘ u.1.1.val) (.inr u.2)

private theorem physicalT2_nativeGroupedAllocation_eq_envelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) {M : ℕ} (typ : Fin M → Fin 3) {n : ℕ} (hn : 0 < n) (u : PhysicalT2NativeRootInDegree (M := M) hn) :
    physicalT2_nativeGroupedAllocation g U κ s typ (physicalT2_nativeFieldRootAddress hn u) =
      physicalT2_nativeContractedRootEnvelope g U κ s typ hn u.val := by
  let d := emittedNativeDegreeDatum (nativeFieldProfile (nativeFieldDatum u.val.2).2 u.property)
  let v := (physicalT2_nativeFieldWordCast hn u).symm u.val.1
  have hEq : physicalT2_nativeGroupedAllocation g U κ s typ (physicalT2_nativeFieldRootAddress hn u) =
      correctionRetainedWordWeight κ s v * vacuumPlanarAllocatedCorrectionEnvelope g d U
        (List.ofFn fun j => (selectedPatchFourierCoord (v.2 j),typ j))
        d.external (Prod.fst ∘ v.1.val) (Prod.snd ∘ v.1.val) := by
    rw [emittedNative_allocatedEnvelope_eq_relativeRows g U d
      ⟨0,lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ typ κ s v, Finset.mul_sum]
    unfold physicalT2_nativeGroupedAllocation
    apply Finset.sum_congr rfl
    intro a _
    let mass := emittedNativeAllocatedDatumRow g U d
      ⟨0,lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ typ a κ s v
    let F := (((nativeFieldDatum u.val.2).1+1).factorial : ℝ)
    change (sourceAllocationFactor a / F) * mass = F⁻¹ * (sourceAllocationFactor a * mass)
    rw [div_eq_mul_inv, mul_comm (sourceAllocationFactor a) F⁻¹, mul_assoc]
  rw [hEq]
  have h := physicalT2_allocatedEnvelope_cast g U κ s typ d
    (emittedNative_degreeDatum_external _) hn u.val.1
  dsimp only at h
  change correctionRetainedWordWeight κ s v * vacuumPlanarAllocatedCorrectionEnvelope g d U
    (List.ofFn fun j => (selectedPatchFourierCoord (v.2 j),typ j))
    d.external (Prod.fst ∘ v.1.val) (Prod.snd ∘ v.1.val) = _ at h
  rw [h, show d = (nativeFieldDatum u.val.2).2 from nativeFieldProfile_datum _ u.property]
  rcases u with ⟨⟨w, i | ⟨r,i⟩⟩,hi⟩ <;> rfl

private theorem physicalT2_nativeContractedRootEnvelope_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) {M : ℕ} (typ : Fin M → Fin 3) {n : ℕ} (hn : 0 < n) (u : PhysicalT2NativeRootWord (M := M) hn)
    (hu : (nativeFieldDatum u.2).2.external ≠ n) :
    physicalT2_nativeContractedRootEnvelope g U κ s typ hn u = 0 := by
  have hzero {k : ℕ} (d : JetKernelOneStepColorDatum (k+1)) (hd : d.external ≠ n) (w : SourceWord)
      (a : Fin n → JetLeg) (z : Fin n → Pt) :
      vacuumPlanarAllocatedCorrectionEnvelope g d U w n a z = 0 := by
    have heq := vacuumPlanar_allocatedEnvelope_eq_sector g d U w n a z
    unfold sourceRGRawSector at heq
    rw [dite_eq_right (Ne.symm hd)] at heq
    exact Complex.ofReal_eq_zero.mp heq
  rcases u with ⟨w,i | ⟨r,i⟩⟩
  · simp only [physicalT2_nativeContractedRootEnvelope, vacuumPlanarCorrectionRootEnvelope, hzero i.datum hu, mul_zero]
  · simp only [physicalT2_nativeContractedRootEnvelope, vacuumPlanarCorrectionRootEnvelope, hzero i hu, mul_zero]

/-- The allocated native series controls the joint relative-word mass of
all noncarry ordered field roots. Contracted self indices inject into
the arity-one fibre. -/
theorem physicalT2_contractedRoots_mass_le_of_series
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (hs : 0 ≤ s) {M : ℕ} (typ : Fin M → Fin 3) {n : ℕ} (hn : 0 < n) :
    Summable (physicalT2_nativeSeriesRow g U κ s typ n) →
    let Roots := JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k, JetKernelOneStepColorDatum (k+2))
    let pin : Fin n := ⟨0,hn⟩
    let mass (u : CorrectionRetainedWord pin M × Roots) :=
      correctionRetainedWordWeight κ s u.1 *
        vacuumPlanarCorrectionRootEnvelope g U
          (List.ofFn fun j => (selectedPatchFourierCoord (u.1.2 j), typ j)) n
          (Prod.fst ∘ u.1.1.val) (Prod.snd ∘ u.1.1.val) (.inr u.2)
    Summable mass ∧ (∑' u, mass u) ≤ ∑' u, physicalT2_nativeSeriesRow g U κ s typ n u := by
  intro h Roots pin mass
  let row := physicalT2_nativeContractedRootEnvelope g U κ s typ hn
  let Y : Set (PhysicalT2NativeRootWord (M := M) hn) := {u | (nativeFieldDatum u.2).2.external = n}
  obtain ⟨hGrouped,hTotal⟩ := physicalT2_nativeGroupedAllocation_summable g U κ s hs typ n h
  have h' : Summable (fun u : Y => row u.val) :=
    (hGrouped.comp_injective (physicalT2_nativeFieldRootAddress_injective hn)).congr
      (physicalT2_nativeGroupedAllocation_eq_envelope g U κ s typ hn)
  have hEq (u : PhysicalT2NativeRootWord (M := M) hn) : Y.indicator row u = row u := by
    by_cases hu : u ∈ Y
    · exact Set.indicator_of_mem hu _
    · exact (Set.indicator_of_notMem hu _).trans
        (physicalT2_nativeContractedRootEnvelope_zero g U κ s typ hn u hu).symm
  have hPos (u : PhysicalT2NativeRelativeAddress M n) : 0 ≤ physicalT2_nativeGroupedAllocation g U κ s typ u := by
    unfold physicalT2_nativeGroupedAllocation
    apply Finset.sum_nonneg
    intro a _
    unfold physicalT2_nativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one a).1 (by positivity)) (by positivity)
  refine ⟨((summable_subtype_iff_indicator (s := Y) (f := row)).mp h').congr hEq, ?_⟩
  calc
    ∑' u, row u = ∑' u, Y.indicator row u := tsum_congr (fun u => (hEq u).symm)
    _ = ∑' u : Y, row u.val := tsum_subtype Y row |>.symm
    _ = ∑' u : Y, physicalT2_nativeGroupedAllocation g U κ s typ (physicalT2_nativeFieldRootAddress hn u) :=
      tsum_congr (fun u => (physicalT2_nativeGroupedAllocation_eq_envelope g U κ s typ hn u).symm)
    _ ≤ _ := (tsum_comp_le_tsum_of_inj hGrouped hPos (physicalT2_nativeFieldRootAddress_injective hn)).trans_eq hTotal

theorem physicalT2_relativeRoots_mass_le_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ} {M : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {m : ℕ}, m ≤ M → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin M → Fin 3) (k : ℕ) :
    let pin : Fin (k+2) := 0
    let row (z : CorrectionRetainedWord pin M × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j),typ j)) (k+2)
        (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
    let J := Σ l : Fin (M+1), Fin l.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow B u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z
    let marked := ∑' z, correctionSectorRow B typ κ ρ s z
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t = min 1 ((x-ordinary)/(1+total)) ∧ Summable row ∧
      (∑' z, row z) ≤ (s^2 / (ρ*Real.sqrt s)^(k+2)) *
        (marked + (2 : ℝ)^M * (2 : ℝ)^(k+2) * t⁻¹^M * x / (1 - 2*(Ci/Cg)*x)) := by
  intro pin row J total ordinary marked
  obtain ⟨t,ht,ht₁,htEq,hSeries,hBound⟩ := physicalT2_nativeSeries_mass_le_of_relativeSectors G hCi hCg hρ hτ
    hsmall B hB hSector hOrd typ (k+2)
  have hC := (physicalT2_contractedRoots_mass_le_of_series g B κ s G.scale_pos.le typ
    (by omega : 0 < k+2) hSeries)
  have hs := G.scale_pos
  have hSector₀ (u : Σ j, CorrectionPositiveWord j M) :
      0 ≤ correctionSectorRow B typ κ ρ s u := by
    unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hF : 0 < ρ^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2) := by positivity
  have hCarry : Summable (correctionRelativeSourceMass B pin typ κ s) :=
    (summable_mul_left_iff hF.ne').mp (((summable_sigma_of_nonneg hSector₀).mp
      (hSector le_rfl typ)).1 k)
  let Z := CorrectionRetainedWord pin M
  let R := JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r, JetKernelOneStepColorDatum (r+2))
  let D (u : Z × R) := row (u.1,.inr u.2)
  obtain ⟨hRow,hSum⟩ := nativeSplitSum_mass (correctionRelativeSourceMass B pin typ κ s)
    D row hCarry hC.1 (by intro u; rcases u with ⟨z, a | a⟩ <;> rfl)
  refine ⟨t,ht,ht₁,htEq,hRow,?_⟩
  let A := (ρ * Real.sqrt s)^(k+2) / s^2
  have hA : 0 < A := by unfold A; positivity
  have hEq : A = ρ^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2) := by
    unfold A
    rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
    ring
  let emb (z : Z) : Σ j, CorrectionPositiveWord j M := ⟨k,z⟩
  have hEmb : Function.Injective emb := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hErow (z : Z) : correctionSectorRow B typ κ ρ s (emb z) =
      A * correctionRelativeSourceMass B pin typ κ s z := by
    rw [hEq]
    rfl
  have hCarryB : (∑' z : Z, correctionRelativeSourceMass B pin typ κ s z) ≤ marked / A := by
    apply (le_div_iff₀' hA).2
    rw [← tsum_mul_left]
    calc
      _ = ∑' z : Z, correctionSectorRow B typ κ ρ s (emb z) :=
        tsum_congr (fun z => (hErow z).symm)
      _ ≤ marked := tsum_comp_le_tsum_of_inj (hSector le_rfl typ) hSector₀ hEmb
  rw [hSum]
  refine (add_le_add hCarryB (hC.2.trans hBound)).trans_eq ?_
  unfold A
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end TiltedIsing.Impl.RG.Packet3
