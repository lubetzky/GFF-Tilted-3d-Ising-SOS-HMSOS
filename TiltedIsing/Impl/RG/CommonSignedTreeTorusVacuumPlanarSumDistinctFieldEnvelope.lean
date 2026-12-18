-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionTranslate
import Mathlib.Tactic

/-! # Emitted positions and affine source images for an ordered two-source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Weak51
open scoped ENNReal NNReal Topology

private theorem twoSourceReflect_add (u v : Pt) :
    selectedPatchFourierCoord (u + v) =
      selectedPatchFourierCoord u + selectedPatchFourierCoord v := by
  ext <;> simp [selectedPatchFourierCoord, add_comm]

private theorem twoSourceReflect_injective : Function.Injective selectedPatchFourierCoord := by
  intro u v h
  have inv (w : Pt) : selectedPatchFourierCoord (selectedPatchFourierCoord w) = w := by
    ext <;> simp [selectedPatchFourierCoord]
  simpa only [inv] using congrArg selectedPatchFourierCoord h

/-- Pin one outgoing field and keep both source offsets. The first source
was fixed in absolute coordinates, so its offset determines the pin's
translation. The second offset then determines the image. -/
@[expose] def twoSourceEmittedRelativeWord {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge)
    (u : {f : CoefficientRgEdge // f.2 = f₀.2 ∧ anchor f - anchor f₀ ∈ Γ} × (Fin n → Pt)) :
    CorrectionRetainedWord pin 2 :=
  (⟨fun j => (a j, u.2 j - u.2 pin), sub_self _⟩,
    fun j => selectedPatchFourierCoord (([e,u.1.val] : SourceWord).get j).1 - u.2 pin)

theorem twoSourceEmittedRelativeWord_injective {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge) :
    Function.Injective (twoSourceEmittedRelativeWord pin a Γ e f₀) := by
  intro u v he
  have hp := congrArg (fun z : CorrectionRetainedWord pin 2 => z.2 0) he
  change selectedPatchFourierCoord e.1 - u.2 pin =
    selectedPatchFourierCoord e.1 - v.2 pin at hp
  have hpin := sub_right_injective hp
  have hf := congrArg (fun z : CorrectionRetainedWord pin 2 => z.2 1) he
  change selectedPatchFourierCoord u.1.val.1 - u.2 pin =
    selectedPatchFourierCoord v.1.val.1 - v.2 pin at hf
  rw [hpin] at hf
  refine Prod.ext (Subtype.ext (Prod.ext
    (twoSourceReflect_injective (sub_left_injective hf))
    (u.1.property.1.trans v.1.property.1.symm))) (funext fun j => ?_)
  have hx := congrArg (fun z : CorrectionRetainedWord pin 2 => (z.1.val j).2) he
  change u.2 j - u.2 pin = v.2 j - v.2 pin at hx
  rw [hpin] at hx
  exact sub_left_injective hx

/-- The induced source word keeps both marks and their original order,
including when the marks coincide. -/
theorem twoSourceEmittedRelativeWord_sourceWord {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge)
    (u : {f : CoefficientRgEdge // f.2 = f₀.2 ∧ anchor f - anchor f₀ ∈ Γ} × (Fin n → Pt)) :
    List.ofFn (fun j : Fin 2 =>
      (selectedPatchFourierCoord ((twoSourceEmittedRelativeWord pin a Γ e f₀ u).2 j), ![e.2,f₀.2] j)) =
      ([e,u.1.val] : SourceWord).map (fun f =>
        (f.1 + selectedPatchFourierCoord (-u.2 pin), f.2)) := by
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext j
  have hr (w : Pt) : selectedPatchFourierCoord (selectedPatchFourierCoord w) = w := by
    ext <;> simp [selectedPatchFourierCoord]
  change (selectedPatchFourierCoord
      (selectedPatchFourierCoord (([e,u.1.val] : SourceWord).get j).1 - u.2 pin), ![e.2,f₀.2] j) = _
  rw [sub_eq_add_neg, twoSourceReflect_add, hr]
  refine Prod.ext rfl ?_
  fin_cases j
  · rfl
  · exact u.1.property.1.symm

/-- A fixed jet word can be extracted from a relative rooted sector
without summing over an extra translation. The retained jet power and
field factorial are explicit in the conversion to unweighted mass. -/
theorem twoSourceEmitted_relativeRoots_mass_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2)))
        n a (fun j => x j + t)‖ = ‖B w n a x‖)
    {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    let Y := {f : CoefficientRgEdge // f.2 = f₀.2 ∧ anchor f - anchor f₀ ∈ Γ}
    let rootMass (z : CorrectionRetainedWord pin 2 × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s z.1 *
        vacuumPlanarCorrectionRootEnvelope g B
          (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j), ![e.2,f₀.2] j)) n
          (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
    let major (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :=
      vacuumPlanarCorrectionRootEnvelope g B [e,u.1.2.val] n a u.2 u.1.1
    let weight (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :=
      Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (anchor u.1.2.val - anchor e)‖))
    Summable rootMass →
      (∀ u, 0 ≤ major u) ∧ Summable major ∧
      Summable (fun u => weight u * (s ^ jetWordOrder a / (n.factorial : ℝ)) * major u) ∧
      (∑' u, weight u * (s ^ jetWordOrder a / (n.factorial : ℝ)) * major u) ≤
        ∑' z, rootMass z := by
  intro Y rootMass major weight hRoots
  let R (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :=
    (twoSourceEmittedRelativeWord pin a Γ e f₀ (u.1.2,u.2),u.1.1)
  have hR : Function.Injective R := by
    intro u v h
    have hOut := twoSourceEmittedRelativeWord_injective pin a Γ e f₀ (congrArg Prod.fst h)
    exact Prod.ext (Prod.ext (congrArg Prod.snd h) (Prod.mk.inj hOut).1)
      (Prod.mk.inj hOut).2
  have hpos (w : CorrectionRetainedWord pin 2 × OrderedFieldRoot) : 0 ≤ rootMass w := by
    unfold rootMass correctionRetainedWordWeight
    apply mul_nonneg (by positivity)
    rcases w.2 with _ | (d | ⟨r,d⟩)
    · exact norm_nonneg _
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
  have hmajor (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) : 0 ≤ major u := by
    unfold major
    rcases u.1.1 with _ | (d | ⟨r,d⟩)
    · exact norm_nonneg _
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
  let c := s ^ jetWordOrder a / (n.factorial : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hw (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) : 1 ≤ weight u :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hle (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :
      weight u * c * major u ≤ rootMass (R u) := by
    let t := -u.2 pin
    let Z := twoSourceEmittedRelativeWord pin a Γ e f₀ (u.1.2,u.2)
    have hword := twoSourceEmittedRelativeWord_sourceWord pin a Γ e f₀ (u.1.2,u.2)
    have hx : (Prod.snd ∘ Z.1.val) = (fun j => u.2 j + t) := by
      funext j
      change u.2 j - u.2 pin = u.2 j + t
      exact sub_eq_add_neg _ _
    change weight u * c * major u ≤ correctionRetainedWordWeight κ s Z *
      vacuumPlanarCorrectionRootEnvelope g B _ n a (Prod.snd ∘ Z.1.val) u.1.1
    rw [show (List.ofFn fun j => (selectedPatchFourierCoord (Z.2 j), ![e.2,f₀.2] j)) = _ from hword, hx,
      vacuumPlanarCorrectionRootEnvelope_translate_of_input g B t
        (fun f => (f.1 + selectedPatchFourierCoord t,f.2)) (hB t)]
    refine mul_le_mul_of_nonneg_right ?_ (hmajor u)
    let X := Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ Z.1.val) ∪
      Set.range (rgIntegerDisplacement ∘ Z.2)
    have hX : Bornology.IsBounded X :=
      ((Set.finite_range _).union (Set.finite_range _)).isBounded
    have hdist : dist (rgIntegerDisplacement (Z.2 1)) (rgIntegerDisplacement (Z.2 0)) ≤
        Metric.diam X :=
      Metric.dist_le_diam_of_mem hX (Or.inr ⟨1,rfl⟩) (Or.inr ⟨0,rfl⟩)
    have ha (f : CoefficientRgEdge) : anchor f = selectedPatchFourierCoord f.1 := by
      simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
    have hsub (f f' : CoefficientRgEdge) (v : Pt) :
        rgIntegerDisplacement (selectedPatchFourierCoord f.1 - v) -
          rgIntegerDisplacement (selectedPatchFourierCoord f'.1 - v) =
        rgIntegerDisplacement (anchor f - anchor f') := by
      rw [ha, ha]
      ext <;> simp [rgIntegerDisplacement]
    have hdiff : rgIntegerDisplacement (Z.2 1) - rgIntegerDisplacement (Z.2 0) =
        rgIntegerDisplacement (anchor u.1.2.val - anchor e) :=
      hsub u.1.2.val e (u.2 pin)
    rw [dist_eq_norm, hdiff] at hdist
    unfold c correctionRetainedWordWeight
    rw [← mul_div_assoc, mul_comm (weight u)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist hs.le)) hκ)
  have hPull := hRoots.comp_injective hR
  have hC := hPull.of_nonneg_of_le
    (fun u => mul_nonneg (mul_nonneg (zero_le_one.trans (hw u)) hc.le) (hmajor u)) hle
  have hPlain : Summable (fun u => c * major u) :=
    hC.of_nonneg_of_le (fun u => mul_nonneg hc.le (hmajor u)) (fun u =>
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le (hw u)) (hmajor u))
  exact ⟨hmajor, (summable_mul_left_iff hc.ne').mp hPlain, hC,
    (hC.tsum_le_tsum hle hPull).trans (tsum_comp_le_tsum_of_inj hRoots hpos hR)⟩

/-- Take the absolute envelope before any native contraction is summed.
Once the relative native mass is available, this gives one majorant
for every section and pointwise convergence on the same root carrier.
The original allocated formula handles the self root as well. -/
theorem twoSourceEmitted_rootMajorant_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (UV : Finset Pt → SourceWord → Raw) (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hUV : ∀ V w n a x, ‖UV V w n a x‖ ≤ ‖B w n a x‖)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hlim : ∀ w n a x, Tendsto (fun V => UV V w n a x) atTop (𝓝 (U w n a x)))
    (hHistory : ∀ (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (π : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => B (subword w owner j))) (a ∘ π) (z ∘ π) i‖))
    {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    let Y := {f : CoefficientRgEdge // f.2 = f₀.2 ∧ anchor f - anchor f₀ ∈ Γ}
    Summable (fun z : CorrectionRetainedWord pin 2 × OrderedFieldRoot =>
      correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j), ![e.2,f₀.2] j)) n
        (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2) →
    let J := (OrderedFieldRoot × Y) × (Fin n → Pt)
    let row (K : SourceWord → Raw) (u : J) := orderedFieldRoot g K [e,u.1.2.val] u.1.1 n a u.2
    let M (u : J) := vacuumPlanarCorrectionRootEnvelope g B [e,u.1.2.val] n a u.2 u.1.1
    (∀ u, 0 ≤ M u) ∧ Summable M ∧
      (∀ V u, ‖row (UV V) u‖ ≤ M u) ∧
      ∀ u, Tendsto (fun V => row (UV V) u) atTop (𝓝 (row U u)) := by
  intro Y hRoots J row M
  obtain ⟨hNonneg, hSummable, _, _⟩ :=
    twoSourceEmitted_relativeRoots_mass_le g B hB pin a Γ e f₀ hκ hs hRoots
  refine ⟨hNonneg, hSummable, ?_⟩
  have hRow (u : J) : (∀ V, ‖row (UV V) u‖ ≤ M u) ∧
      Tendsto (fun V => row (UV V) u) atTop (𝓝 (row U u)) := by
    let word := [e,u.1.2.val]
    have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :=
      vacuumPlanarAllocatedCorrection_limit_of_histories g d UV U B word hlim hUV hU n a u.2
        (hHistory word r d)
    rcases u with ⟨⟨_ | (d | ⟨r,d⟩),f⟩,x⟩
    · exact ⟨fun V => hUV V _ _ _ _, hlim _ _ _ _⟩
    · simpa only [M, row, vacuumPlanarCorrectionRootEnvelope,
        vacuumPlanar_orderedFieldRoot_unary_eq_allocated] using hDatum d.datum
    · exact hDatum d
  exact ⟨fun V u => (hRow u).1 V, fun u => (hRow u).2⟩

/-- The complete native relative root budget supplies a nonnegative
summable majorant, uniform in the section, on the emitted positions,
relative images and ordered roots. Each row converges pointwise to the
corresponding native row. For convergence of the sum with a fixed bounded
multiplier, see `emittedSection_tsum_tendsto_of_rootMajorant` in
`CommonSignedTreeTorusFieldEmittedSectionLimit.lean`. -/
theorem twoSourceEmitted_sectionMajorant_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (UV : Finset Pt → SourceWord → Raw) (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {m : ℕ}, ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (hUV : ∀ V w n a x, ‖UV V w n a x‖ ≤ ‖B w n a x‖)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hlim : ∀ w n a x, Tendsto (fun V => UV V w n a x) atTop (𝓝 (U w n a x)))
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge) (k : ℕ) (a : Fin (k+2) → JetLeg) :
    let Y := {f : CoefficientRgEdge // f.2 = f₀.2 ∧ anchor f - anchor f₀ ∈ Γ}
    let J := (OrderedFieldRoot × Y) × (Fin (k+2) → Pt)
    let row (K : SourceWord → Raw) (u : J) := orderedFieldRoot g K [e,u.1.2.val] u.1.1 (k+2) a u.2
    let major (u : J) := vacuumPlanarCorrectionRootEnvelope g B [e,u.1.2.val] (k+2) a u.2 u.1.1
    (∀ u, 0 ≤ major u) ∧ Summable major ∧
      (∀ V u, ‖row (UV V) u‖ ≤ major u) ∧
      (∀ u, Tendsto (fun V => row (UV V) u) atTop (𝓝 (row U u))) := by
  intro Y J row major
  have hHist (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (π : Equiv.Perm (Fin d.external)) :=
    emittedNative_history_summable_of_relativeSectors G hρ B hB hSector w d owner (a ∘ π) (z ∘ π)
  apply twoSourceEmitted_rootMajorant_of_relativeMass g UV U B hB hUV hU hlim hHist
    (⟨0,by omega⟩ : Fin (k+2)) a Γ e f₀ hκ G.scale_pos
  obtain ⟨_,_,_,_,h,_⟩ := emittedNative_relativeRoots_mass_le_of_relativeSectors
    G hCi hCg hρ hτ hsmall B hB (fun _ => hSector) hOrd (![e.2,f₀.2]) k
  exact h

/-- The expanded outer correction pays the permitted native degree
budget uniformly over the spatial section. All intermediate absolute
sums use the same decay and field weights. -/
theorem twoSourceEmitted_sectionMajorant_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ Ci Cg Co Cn Gn Cp x : ℝ} (hρ : 0 < ρ) (hx : 0 < x)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) Ci Cg)
    (hpoint : ∀ u v : JetLeg × Pt, ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value u v‖ *
      jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (u.2 - v.2) ≤
      Co * (infraredScale O.shell 0) ^ (1 + (u.1.2.order + v.1.2.order)))
    (hSpatial : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hs : infraredScale O.shell 0 ≤ 1)
    (hV : V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
    (hUnary : 1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1)
    (hDegree : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    (g : JetKernelOneStepPairingData O.shell.p)
    (N : JetKernelTreeShellControl g κ (infraredScale O.shell 0 / 2) Cn Gn)
    (hpointn : ∀ u v : JetLeg × Pt, ‖g.value u v‖ *
      jetKernelOneStepLineWeight κ (infraredScale O.shell 0 / 2) (u.2 - v.2) ≤
      Cp * (infraredScale O.shell 0 / 2) ^ (1 + (u.1.2.order + v.1.2.order)))
    (hNative : 8 * Real.sqrt Gn ≤ ρ)
    (hSmall : 2 * max (Ci / Cg) (max (Cp / Gn) (Cn / Gn)) * (40 * x) ≤ 1 / 2)
    (U : SourceWord → Raw)
    (Γ : AddSubgroup Pt) (e f₀ : CoefficientRgEdge) (k : ℕ) (α : Fin (k+2) → JetLeg) :
    let E : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | f :: fs => firstStepOrderedSourceEndpoint w O.shell.p (f,fs)
    (∀ w n a z, ‖U w n a z‖ ≤ ‖E w n a z‖) →
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let UV (F : Finset Pt) :=
      vacuumPlanarSpatialRestrict F (orderedField gc (vacuumPlanarSpatialRestrict F U))
    let Y := {f : CoefficientRgEdge // f.2 = f₀.2 ∧ anchor f - anchor f₀ ∈ Γ}
    let J := (OrderedFieldRoot × Y) × (Fin (k+2) → Pt)
    let row (K : SourceWord → Raw) (u : J) := orderedFieldRoot g K [e,u.1.2.val] u.1.1 (k+2) α u.2
    let major (u : J) := vacuumPlanarCorrectionRootEnvelope g
      (vacuumPlanarCorrectedCoefficientEnvelope gc E) [e,u.1.2.val] (k+2) α u.2 u.1.1
    (∀ u, 0 ≤ major u) ∧ Summable major ∧
      (∀ F u, ‖row (UV F) u‖ ≤ major u) ∧
      (∀ u, Tendsto (fun F => row (UV F) u) atTop (𝓝 (row (orderedField gc U) u))) := by
  intro E hUE gc UV Y J row major
  let lam := max (Ci / Cg) (max (Cp / Gn) (Cn / Gn))
  have hlam : lam * x ≤ 1/4 := by change 2*lam*(40*x) ≤ 1/2 at hSmall; linarith
  have hSmallOuter : (Ci/Cg)*x ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le).trans hlam
  have hSmallNative : 2*(Cn/Gn)*(40*x) < 1 :=
    lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_max_right _ (Cn/Gn)).trans (le_max_right (Ci/Cg) _)) (by norm_num))
          (by positivity : 0 ≤ 40*x)).trans hSmall) (by norm_num)
  have hτ : Real.sqrt Gn / ρ ≤ 1/8 :=
    (div_le_iff₀ hρ).2 (by linarith)
  let A := vacuumPlanarCorrectedCoefficientEnvelope gc E
  obtain ⟨hSector,hOrd,hA⟩ := emittedNative_correctedSectorBudgets_of_outerCaps
    O V w hw a c σ hσ B hB hMarked hρ hx G hpoint hSpatial hs hV hUnary hBranch
    hDegree hSmallOuter
  have hV₀ : V.FiniteAt κ ρ (infraredScale O.shell 0) := hV.trans_lt ENNReal.ofReal_lt_top
  have hS : (V.normAt κ ρ (infraredScale O.shell 0)).toReal ≤ x :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq (ENNReal.toReal_ofReal hx.le)
  have hVO : (Ci/Cg) * (V.normAt κ ρ (infraredScale O.shell 0)).toReal ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left hS (div_nonneg G.line_pos.le G.gram_pos.le)).trans hSmallOuter
  have hPoint := emittedSection_correctedInput_limit_of_outerCaps
    O V w hw a c σ hσ B hB hMarked hρ G hpoint hSpatial hs hV₀ hUnary hBranch
    hDegree hVO U hUE
  have hDom w n a z : ‖orderedField gc U w n a z‖ ≤ ‖A w n a z‖ :=
    le_of_tendsto (hPoint w n a z).2.norm (Eventually.of_forall (hPoint w n a z).1)
  exact twoSourceEmitted_sectionMajorant_of_relativeSectors (SourceMergerRowBounds.ofRescaled N hpointn)
    N.kappa_nonneg N.line_pos.le N.gram_pos hρ hτ hSmallNative UV (orderedField gc U) A hA hSector (hOrd.trans_lt (by linarith))
    (fun F w n a z => (hPoint w n a z).1 F) hDom (fun w n a z => (hPoint w n a z).2)
    Γ e f₀ k α

end TiltedIsing.Impl.RG.Packet3
