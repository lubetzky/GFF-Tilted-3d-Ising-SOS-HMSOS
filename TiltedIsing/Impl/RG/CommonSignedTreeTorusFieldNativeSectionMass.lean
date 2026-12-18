-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeRootMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedSectionDominated
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeHistoryBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Common absolute native field envelope and its finite-section limit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge
open scoped Topology

private theorem nativeSplitSum_mass {Z R : Type*} (C : Z → ℝ) (D : Z × R → ℝ)
    (B : Z × (Unit ⊕ R) → ℝ)
    (hC : Summable C) (hD : Summable D)
    (hB : ∀ u, Sum.elim (C ∘ Prod.fst) D (Equiv.prodSumDistrib Z Unit R u) = B u) :
    Summable B ∧ (∑' u, B u) = (∑' z, C z) + ∑' u, D u := by
  let E := Equiv.prodSumDistrib Z Unit R
  let A := Sum.elim (C ∘ Prod.fst : Z × Unit → ℝ) D
  have hC' : Summable (C ∘ (Prod.fst : Z × Unit → Z)) :=
    (Equiv.prodUnique Z Unit).summable_iff.mpr hC
  have hA : Summable A := Summable.sum A hC' hD
  have hE : Summable (A ∘ E) := E.summable_iff.mpr hA
  have hB' : ∀ u, A (E u) = B u := hB
  refine ⟨hE.congr hB', ?_⟩
  have hCeq : (∑' u : Z × Unit, C u.1) = ∑' z, C z :=
    (Equiv.prodUnique Z Unit).tsum_eq C
  calc
    _ = ∑' u, A (E u) := tsum_congr (fun u => (hB' u).symm)
    _ = ∑' u, A u := E.tsum_eq A
    _ = (∑' u : Z × Unit, C u.1) + ∑' u, D u := Summable.tsum_sum (f := A) hC' hD
    _ = _ := congrArg (· + ∑' u, D u) hCeq

/-- The carry of the native action uses the fixed-degree fibre of the
corrected coefficient's relative norm. The native contracted roots use
the complete connected degree and allocation series. -/
theorem emittedNative_relativeRoots_mass_le_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin 2 → Fin 3) (k : ℕ) :
    let pin : Fin (k+2) := 0
    let row (z : CorrectionRetainedWord pin 2 × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j),typ j)) (k+2)
        (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
    let J := Σ m : Fin 3, Fin m.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow B u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z
    let marked := ∑' z, correctionSectorRow B typ κ ρ s z
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t = min 1 ((x-ordinary)/(1+total)) ∧ Summable row ∧
      (∑' z, row z) ≤ (s^2 / (ρ*Real.sqrt s)^(k+2)) *
        (marked + 4 * (2 : ℝ)^(k+2) * t⁻¹^2 * x / (1 - 2*(Ci/Cg)*x)) := by
  intro pin row J total ordinary marked
  obtain ⟨t,ht,ht₁,htEq,hSeries,hBound⟩ := emittedNativeSeries_mass_le_of_relativeSectors G hCi hCg hρ hτ
    hsmall B hB hSector hOrd typ (k+2)
  have hC := (emittedNative_contractedRoots_mass_le_of_series g B κ s G.scale_pos.le typ
    (by omega : 0 < k+2) hSeries)
  have hs := G.scale_pos
  have hSector₀ (u : Σ j, CorrectionPositiveWord j 2) :
      0 ≤ correctionSectorRow B typ κ ρ s u := by
    unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hF : 0 < ρ^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2) := by positivity
  have hCarry : Summable (correctionRelativeSourceMass B pin typ κ s) :=
    (summable_mul_left_iff hF.ne').mp (((summable_sigma_of_nonneg hSector₀).mp
      (hSector le_rfl typ)).1 k)
  let Z := CorrectionRetainedWord pin 2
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
  let emb (z : Z) : Σ j, CorrectionPositiveWord j 2 := ⟨k,z⟩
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

/-- The complete native relative root budget supplies a nonnegative
summable majorant, uniform in the section, on the emitted positions,
relative images and ordered roots. Each row converges pointwise to the
corresponding native row. For convergence of the sum with a fixed bounded
multiplier, see `emittedSection_tsum_tendsto_of_rootMajorant` in
`CommonSignedTreeTorusFieldEmittedSectionLimit.lean`. -/
theorem emittedNative_sectionMajorant_of_relativeSectors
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
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) (k : ℕ) (a : Fin (k+2) → JetLeg) :
    let Y := {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ}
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
  apply emittedSection_rootMajorant_of_relativeMass g UV U B hB hUV hU hlim hHist
    (⟨0,by omega⟩ : Fin (k+2)) a Γ e hκ G.scale_pos
  obtain ⟨_,_,_,_,h,_⟩ := emittedNative_relativeRoots_mass_le_of_relativeSectors
    G hCi hCg hρ hτ hsmall B hB (fun _ => hSector) hOrd (fun _ => e.2) k
  exact h

end TiltedIsing.Impl.RG.Packet3

