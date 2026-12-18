-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedDomination
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusSourceRootReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import Mathlib.Tactic

/-! # Absolute rooted sums on the physical source-image carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- A fixed first source recovers the discarded common translation.
The other source slots may run jointly over their separate period
images, including coincident source slots. -/
theorem physicalT2_sourceImages_summable_of_envelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (hU : ∀ w n a x i, ‖orderedFieldRoot g U w i n a x‖ ≤
      vacuumPlanarCorrectionRootEnvelope g B w n a x i)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (Γ : AddSubgroup Pt) {k : ℕ} (e : Fin (k+1) → CoefficientRgEdge)
    (hMass : Summable (fun z : (Σ n, CorrectionPositiveWord n (k+1)) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g B (Prod.snd ∘ e) κ ρ s z.1 z.2))
    (n : ℕ) (a : Fin (n+2) → JetLeg) :
    let Y := (i : Fin k) → {f : CoefficientRgEdge //
      f.2 = (e i.succ).2 ∧ anchor f - anchor (e i.succ) ∈ Γ}
    let word (v : Y) := e 0 :: List.ofFn (fun i => (v i).val)
    Summable (fun u : (OrderedFieldRoot × Y) × (Fin (n+2) → Pt) =>
      ‖orderedFieldRoot g U (word u.1.2) u.1.1 (n+2) a u.2‖) := by
  intro Y word
  let I := (OrderedFieldRoot × Y) × (Fin (n+2) → Pt)
  let v (y : Y) : Fin (k+1) → CoefficientRgEdge := Fin.cons (e 0) (fun i => (y i).val)
  let z (u : I) : CorrectionPositiveWord n (k+1) :=
    (⟨fun i => (a i,u.2 i-u.2 0),by simp⟩,
      fun j => selectedPatchFourierCoord (v u.1.2 j).1-u.2 0)
  let R (u : I) : (Σ n, CorrectionPositiveWord n (k+1)) × OrderedFieldRoot :=
    (⟨n,z u⟩,u.1.1)
  have hR : Function.Injective R := by
    intro u u' he
    have hz : z u = z u' := eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Prod.fst he)).2)
    have h0 : u.2 0 = u'.2 0 := sub_right_injective (b := selectedPatchFourierCoord (e 0).1) (by
      simpa [z,v] using congrArg (fun w : CorrectionPositiveWord n (k+1) => w.2 0) hz)
    apply Prod.ext
    · refine Prod.ext (congrArg Prod.snd he) ?_
      funext i
      apply Subtype.ext
      apply Prod.ext
      · have h := congrArg (fun w : CorrectionPositiveWord n (k+1) => w.2 i.succ) hz
        change selectedPatchFourierCoord (u.1.2 i).val.1 - u.2 0 =
          selectedPatchFourierCoord (u'.1.2 i).val.1 - u'.2 0 at h
        rw [h0] at h
        have h' := sub_left_injective h
        ext
        · simpa [selectedPatchFourierCoord] using congrArg (fun t : Pt => t.1) h'
        · simpa [selectedPatchFourierCoord] using congrArg (fun t : Pt => t.2) h'
      · exact (u.1.2 i).property.1.trans (u'.1.2 i).property.1.symm
    · funext i
      have hx := congrArg (fun w : CorrectionPositiveWord n (k+1) => (w.1.val i).2) hz
      change u.2 i-u.2 0 = u'.2 i-u'.2 0 at hx
      rw [h0] at hx
      exact sub_left_injective hx
  have htyp (y : Y) (j : Fin (k+1)) : (v y j).2 = (e j).2 := by
    refine Fin.cases rfl (fun i => (y i).property.1) j
  have hword (y : Y) : List.ofFn (v y) = word y := by
    rw [List.ofFn_succ]
    rfl
  let w := ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)
  let c := s^jetWordOrder a / ((n+2).factorial : ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hc : 0 < c := by unfold c; positivity
  apply (summable_mul_left_iff (mul_pos hw hc).ne').mp
  refine (hMass.comp_injective hR).of_nonneg_of_le (fun _ => by positivity) ?_
  intro u
  let t := -u.2 0
  let f (b : CoefficientRgEdge) : CoefficientRgEdge :=
    (b.1 + selectedPatchFourierCoord t,b.2)
  have he : List.ofFn (fun j => (selectedPatchFourierCoord ((z u).2 j),(e j).2)) =
      (word u.1.2).map f := by
    rw [← hword, List.map_ofFn]
    congr 1
    funext j
    apply Prod.ext
    · change selectedPatchFourierCoord (selectedPatchFourierCoord (v u.1.2 j).1-u.2 0) = _
      ext <;> simp [f,t,selectedPatchFourierCoord,sub_eq_add_neg,add_comm]
    · exact (htyp u.1.2 j).symm
  have hx : (Prod.snd ∘ (z u).1.val) = fun j => u.2 j+t := by
    funext j
    exact sub_eq_add_neg _ _
  change w*c*‖orderedFieldRoot g U (word u.1.2) u.1.1 (n+2) a u.2‖ ≤
    w * correctionRetainedWordWeight κ s (z u) *
      vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord ((z u).2 j),(e j).2))
        (n+2) a (Prod.snd ∘ (z u).1.val) u.1.1
  rw [he,hx,vacuumPlanarCorrectionRootEnvelope_translate_of_input g B t f (hB t)]
  apply (mul_le_mul_of_nonneg_left (hU _ _ _ _ _) (mul_nonneg hw.le hc.le)).trans
  apply mul_le_mul_of_nonneg_right _ (vacuumPlanar_rootEnvelope_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ hw.le
  unfold correctionRetainedWordWeight c
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

end TiltedIsing.Impl.RG.Packet3
