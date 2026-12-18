-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import Mathlib.Tactic

/-! # Joint emitted planar mass at arbitrary positive source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- At any source length the same input reserve bounds the relative sum
over carry, unary and branching roots. The native series spends the
factorials of the actual ordered subwords at each allocation. -/
theorem allWord_relativeFieldRoots_mass_le_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ t x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (ht : 0 < t) (hsmall : 2*(Ci/Cg)*x < 1)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hAs : Summable A) (hAx : (∑' k, A k) ≤ x)
    (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hInput : ∀ {m : ℕ} (typ : Fin m → Fin 3) k,
      let child := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(k+2) / s^2) * (∑' z, child z) ≤ t⁻¹^m * A k)
    {m : ℕ} (typ : Fin m → Fin 3) (k : ℕ) :
    let pin : Fin (k+2) := 0
    let row (u : CorrectionRetainedWord pin m × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s u.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (u.1.2 j),typ j)) (k+2)
        (Prod.fst ∘ u.1.1.val) (Prod.snd ∘ u.1.1.val) u.2
    Summable row ∧ (∑' u, row u) ≤
      (s^2 / (ρ * Real.sqrt s)^(k+2)) *
        (x + (2 : ℝ)^(k+2) * x / (1-2*(Ci/Cg)*x)) * (2/t)^m := by
  intro pin row
  have hs := G.scale_pos
  have hx : 0 ≤ x := (tsum_nonneg hA).trans hAx
  let gain := s^2 / (ρ * Real.sqrt s)^(k+2)
  have hGain : 0 < gain := by unfold gain; positivity
  let C := gain * (2 : ℝ)^(k+2) * t⁻¹^m
  have hC : 0 ≤ C := by unfold C; positivity
  let X (r : ℕ) (_ : Fin m → Fin (r+1)) (degree : Fin (r+1) → ℕ) :=
    Σ v : EmittedNativeDegreeProfile degree (k+2), PhysicalT2NativeDatumWord m v
  let series := physicalT2_nativeSeriesRow g B κ s typ (k+2)
  have hSeries₀ (u : Σ r, Σ owner, Σ degree, X r owner degree) : 0 ≤ series u := by
    unfold series physicalT2_nativeSeriesRow emittedNativeAllocatedDatumRow
      correctionRetainedWordWeight vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2.1).1 (by positivity))
      (by positivity)
  have hSeries := physicalT2_jointMass_le_of_degreeMass X series hSeries₀ hC
    (div_nonneg hCi hCg.le) hx hsmall A hA hAs hAx (fun r owner degree =>
      physicalT2_degreeProfile_mass_le_of_inputReserve G hCi hCg hρ hτ ht A hA B hB
        (fun _ typ k => hInput typ k) degree typ owner)
  have hContracted := physicalT2_contractedRoots_mass_le_of_series g B κ s hs.le typ
    (by omega : 0 < k+2) hSeries.1
  let child := correctionRelativeSourceMass B pin typ κ s
  have hChild : Summable child ∧ gain⁻¹ * (∑' z, child z) ≤ t⁻¹^m * A k := by
    simpa only [gain, inv_div] using hInput typ k
  have hCarry : (∑' z, child z) ≤ gain * (t⁻¹^m * x) := by
    have h := mul_le_mul_of_nonneg_left (hChild.2.trans (mul_le_mul_of_nonneg_left
      ((hAs.le_tsum k (fun j _ => hA j)).trans hAx) (by positivity))) hGain.le
    rwa [← mul_assoc, mul_inv_cancel₀ hGain.ne', one_mul] at h
  let Z := CorrectionRetainedWord pin m
  let R := JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r, JetKernelOneStepColorDatum (r+2))
  let D (u : Z × R) := row (u.1,.inr u.2)
  obtain ⟨hRow,hSum⟩ := nativeSplitSum_mass child D row hChild.1 hContracted.1
    (by intro u; rcases u with ⟨z, a | a⟩ <;> rfl)
  refine ⟨hRow,?_⟩
  rw [hSum]
  have hPow : t⁻¹^m ≤ (2/t)^m := by
    rw [div_eq_mul_inv]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num)) _
  calc
    _ ≤ gain * (t⁻¹^m * x) + (2 : ℝ)^m*C*x / (1-2*(Ci/Cg)*x) :=
      add_le_add hCarry (hContracted.2.trans hSeries.2)
    _ ≤ gain * ((2/t)^m * x) + (2 : ℝ)^m*C*x / (1-2*(Ci/Cg)*x) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hx) hGain.le) le_rfl
    _ = _ := by dsimp only [C]; rw [div_eq_mul_inv 2, mul_pow]; ring

/-- Pinning one emitted field transports all lifted source slots and
emitted jet labels into a single relative word. The first source fixes
the common translation, and each subsequent slot recovers its own image. -/
theorem allWord_emittedFieldMass_le_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) (k : ℕ) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let I := (Γ × OrderedFieldRoot) × (Fin (k+2) → JetLeg × Pt)
    let M (u : I) := (s ^ jetWordOrder (Prod.fst ∘ u.2) / ((k+2).factorial : ℝ)) *
      vacuumPlanarCorrectionRootEnvelope g B (List.ofFn (vacuumLiftedSourceEdge T w u.1.1))
        (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2) u.1.2
    let Z := CorrectionRetainedWord (0 : Fin (k+2)) (m+1) × OrderedFieldRoot
    let row (z : Z) :=
      correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j),(w j).2)) (k+2)
        (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
    Summable row → Summable M ∧ (∑' u, M u) ≤ ∑' z, row z := by
  intro Γ I M Z row hMass
  let v := vacuumLiftedSourceEdge T w
  let pin (u : I) := (u.2 0).2
  let R (u : I) : Z :=
    ((⟨fun j => ((u.2 j).1,(u.2 j).2-pin u),sub_self _⟩,
      fun j => selectedPatchFourierCoord (v u.1.1 j).1 - pin u),u.1.2)
  have hreflect (x : Pt) : selectedPatchFourierCoord (selectedPatchFourierCoord x) = x := by
    ext <;> simp [selectedPatchFourierCoord]
  have hReflect : Function.Injective selectedPatchFourierCoord :=
    fun x y h => by simpa only [hreflect] using congrArg selectedPatchFourierCoord h
  have hR : Function.Injective R := by
    intro u u' he
    have h0 := congrArg (fun z : Z => z.1.2 0) he
    change selectedPatchFourierCoord (v u.1.1 0).1 - pin u =
      selectedPatchFourierCoord (v u'.1.1 0).1 - pin u' at h0
    simp only [v,vacuumLiftedSourceEdge,Fin.cons_zero,ZeroMemClass.coe_zero,add_zero] at h0
    have hp : pin u = pin u' := sub_right_injective h0
    have hRoot : u.1.2 = u'.1.2 := congrArg (fun z : Z => z.2) he
    refine Prod.ext (Prod.ext (funext fun j => Subtype.ext ?_) hRoot) (funext fun j => ?_)
    · have hj := congrArg (fun z : Z => z.1.2 j.succ) he
      change selectedPatchFourierCoord (v u.1.1 j.succ).1 - pin u =
        selectedPatchFourierCoord (v u'.1.1 j.succ).1 - pin u' at hj
      rw [hp] at hj
      have h := hReflect (sub_left_injective hj)
      simpa only [v,vacuumLiftedSourceEdge,Fin.cons_succ,add_right_inj] using h
    · have hj := congrArg (fun z : Z => z.1.1.val j) he
      change ((u.2 j).1,(u.2 j).2 - pin u) = ((u'.2 j).1,(u'.2 j).2 - pin u') at hj
      rw [hp] at hj
      have hjet : (u.2 j).1 = (u'.2 j).1 := (Prod.mk.inj hj).1
      have hx : (u.2 j).2 - pin u' = (u'.2 j).2 - pin u' := (Prod.mk.inj hj).2
      exact Prod.ext hjet (sub_left_injective hx)
  have hM (u : I) : 0 ≤ M u :=
    mul_nonneg (by positivity) (vacuumPlanar_rootEnvelope_nonneg ..)
  have hrow (z : Z) : 0 ≤ row z :=
    mul_nonneg (by unfold correctionRetainedWordWeight; positivity) (vacuumPlanar_rootEnvelope_nonneg ..)
  have hle (u : I) : M u ≤ row (R u) := by
    let t := -pin u
    let f (e : CoefficientRgEdge) : CoefficientRgEdge :=
      (e.1 + selectedPatchFourierCoord t,e.2)
    have hw : List.ofFn (fun j => (selectedPatchFourierCoord ((R u).1.2 j),(w j).2)) =
        (List.ofFn (v u.1.1)).map f := by
      rw [List.map_ofFn]
      congr 1
      funext j
      apply Prod.ext
      · change selectedPatchFourierCoord (selectedPatchFourierCoord (v u.1.1 j).1 - pin u) =
          (v u.1.1 j).1 + selectedPatchFourierCoord (-pin u)
        ext <;> simp [selectedPatchFourierCoord, sub_eq_add_neg, add_comm]
      · rfl
    have hx : Prod.snd ∘ (R u).1.1.val = fun j => (u.2 j).2+t :=
      funext fun j => sub_eq_add_neg _ _
    unfold row M
    rw [hw,hx,vacuumPlanarCorrectionRootEnvelope_translate_of_input g B t f (hB t)]
    apply mul_le_mul_of_nonneg_right _ (vacuumPlanar_rootEnvelope_nonneg ..)
    unfold correctionRetainedWordWeight
    dsimp only [R]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hPull := hMass.comp_injective hR
  have hS := hPull.of_nonneg_of_le hM hle
  exact ⟨hS,(hS.tsum_le_tsum hle hPull).trans (tsum_comp_le_tsum_of_inj hMass hrow hR)⟩

end TiltedIsing.Impl.RG.Packet3

