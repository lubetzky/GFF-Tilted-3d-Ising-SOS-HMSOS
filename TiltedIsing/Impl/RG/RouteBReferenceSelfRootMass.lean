-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootMass
import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfRemainderPairing
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation

/-! # Translated carry and unary root summability -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The marked disc mass gives absolute summability of the translated
carry at every positive even retained degree. -/
theorem routeB_translatedCarry_summable_of_discMass {p : Fin 2 → ℝ × ℝ} {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (n : ℕ) (α : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt) :
    Summable fun t : Pt => ‖U [(selectedPatchFourierCoord t,e)] (2*n+2) α x‖ := by
  let S (t : Pt) (l : Fin (2*n+2)) := x l - t
  have hS : Function.Injective S := by
    intro t u h
    exact neg_inj.mp (add_left_cancel (by simpa only [S, sub_eq_add_neg] using congrFun h 0))
  have h := (sourceRGRawRows_summable_of_discMass hκ hρ hs (U [(0,e)]) hDisc n α).norm
  refine (h.comp_injective hS).congr fun t => ?_
  have hEq := hCov.norm_translate t [(0,e)] (2*n+2) α (S t)
  change ‖U [(0,e)] (2*n+2) α (S t)‖ =
    ‖U [(selectedPatchFourierCoord t,e)] (2*n+2) α x‖
  have hx : (fun l => S t l + t) = x := funext (fun l => sub_add_cancel (x l) t)
  simpa only [List.map_cons, List.map_nil, physicalT2ShiftEdge, zero_add, hx] using hEq.symm

/-- The unary root mass transports the centered outgoing bound to
the source positions at a fixed nonconstant-jet retained coefficient. -/
theorem routeB_translatedSelfRoots_summable_of_discMass_of_order
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1/2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4/5)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (n : ℕ) (α : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt)
    (ha : n + jetWordOrder α ≠ 0) :
    Summable fun z : Pt × JetKernelOneStepCanonicalSelfIndex =>
      ‖sourceRGRawColorContraction g 1 z.2.datum
        (fun _ => U [(selectedPatchFourierCoord z.1,e)]) (2*n+2) α x‖ := by
  let T (i : SourceRGRawSourceIndex) (d : JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawColorContraction g 1 d.datum (fun _ => U [(0,e)]) (2*i.1+2) i.2.1 i.2.2
  have h := sourceRGRawNormalizedSelf_datumMass G hκ hρ 1
    (by simpa only [inv_one, norm_one] using hReserve) (U [(0,e)]) hDisc
  have hT : Summable fun v : SourceRGRawSourceIndex × JetKernelOneStepCanonicalSelfIndex =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) v.1 * ‖T v.1 v.2‖ := by
    simpa only [T, sourceRGRawNormalize, inv_one, one_pow, one_mul] using h
  refine (routeB_translatedRoots_summable_of_centeredMass_of_order
    hκ.le hρ G.scale_pos T hT n α x ha).congr ?_
  rintro ⟨t,d⟩
  have hc := sourceRGRawColorContraction_translate g t d.datum (fun _ => hCov t [(0,e)])
    (2*n+2) α (fun l => x l-t)
  simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, zero_add, sub_add_cancel] at hc
  dsimp only [T]
  rw [hc, norm_mul, renormalizedLatticeCharacter_norm, mul_one]

end TiltedIsing.Impl.RG.Packet3
