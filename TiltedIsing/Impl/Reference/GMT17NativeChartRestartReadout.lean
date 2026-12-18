-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.Reference.GMT17NativeChartOutgoingDivisor
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondPreparation
import TiltedIsing.Impl.RG.JetKernelSelfLocalCongruence
import TiltedIsing.Impl.RG.JetKernelPretrimNorm
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelQuadraticReadoutAssembly
import Mathlib.Tactic

/-! # Readouts of the restarted cell recursion

At the second shell of a massless, zero residual-slope prescribed
history, the centered kinetic leaf cancels in preparation. The
normalized trimmed top output still enters every signed contraction.
The local quartic contributes to the uncontracted carry and to
branching. Its self contraction yields only a zero-jet mass and so
does not enter either of the two scalar readouts tested here.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The exact signed second preparation, using the actual predecessor
returned by the chart. The last history coordinate prescribes the
normalized quartic in cell units. -/
theorem chartRestart_input_eq_of_zero_mass_slope (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi)
    (hν : (h (Fin.last 1)).1.1 = 0) (hv : (h (Fin.last 1)).1.2.1 = 0) :
    let C := chartCellCandidate D
    C.input h (C.next (j := 0) h B) =
      (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2).add
        ((C.rem 1 B).normalize (1 + KernelChart.z h)) := by
  intro C
  have hzero : C.embed 1 ⟨(h (Fin.last 1)).1.1, (h (Fin.last 1)).1.2.1, 0⟩ =
      JetKernel.zero C.p := by
    rw [hν, hv]
    apply JetKernel.ext_value
    funext n l x
    simp [C, KernelChart.embed, chartCellCandidate, JetKernel.add, JetKernel.localize,
      JetKernel.finSum, JetKernel.smul, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
      JetKernel.zero]
  have hold : C.oldLocal h = (JetKernel.zero C.p).add (C.kin 1 (KernelChart.z h)) := by
    change (C.embed 1 ⟨(h (Fin.last 1)).1.1, (h (Fin.last 1)).1.2.1, 0⟩).add
      (C.kin 1 (KernelChart.z h)) = _
    rw [hzero]
  have hnext : C.next (j := 0) h B = (C.oldLocal h).add (C.rem 1 B) := rfl
  rw [hnext, hold]
  apply JetKernel.ext_value
  funext n l x
  change (1 + KernelChart.z h)⁻¹ ^ (n / 2) *
      (((0 + (C.kin 1 (KernelChart.z h)).value n l x) + (C.rem 1 B).value n l x) +
        (-1) * (C.kin 1 (KernelChart.z h)).value n l x) +
      (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2).value n l x = _
  change _ = (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2).value n l x +
    (1 + KernelChart.z h)⁻¹ ^ (n / 2) * (C.rem 1 B).value n l x
  ring

private theorem chartQuarticReadout_eq_of_value
    (A B : JetKernel chartCellFermi) (t : ℝ)
    (he : A.value 4 = B.value 4) :
    (A.localReadout t).quartic = (B.localReadout t).quartic := by
  change A.symbol 3 id 0 = B.symbol 3 id 0
  unfold JetKernel.symbol
  simp only [he]

/-- Local quartic reinsertion leaves the full unary slope and quartic
readouts unaltered. The possible change in the onsite mass carries
neither a derivative label nor a displacement. -/
theorem chartSelfReadouts_add_local_of_finiteAt
    (g : ℕ → JetKernelOneStepPairingData chartCellFermi)
    (j : ℕ) (s : ℝ) (l : JetLocalCoefficients) (K : JetKernel chartCellFermi)
    {κ b t : ℝ} (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) :
    let G := jetKernelCanonicalIntegration g
    let A := G.selfPart j ((JetKernel.localize chartCellFermi s l).add K)
    let B := G.selfPart j K
    A.FiniteAt κ b t → B.FiniteAt κ b t →
    (A.localReadout t).slope 0 0 = (B.localReadout t).slope 0 0 ∧
      (A.localReadout t).quartic = (B.localReadout t).quartic := by
  classical
  intro G A B hA hB
  have he {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Position)
      (hx : ¬ jetSelfLocalWord a x) : A.value n a x = B.value n a x :=
    jetCanonicalSelfPart_add_local_value g j s l K n a x hx
  constructor
  · rw [hA.localReadout_slope_eq_three_terms hκ hb ht,
      hB.localReadout_slope_eq_three_terms hκ hb ht]
    have hm : (∑' x : RGAnchoredPositionTuple 1,
        A.value 2 (jetQuadraticWord 0 JetMultiIndex.zero) x.val *
          (jetMomentumCoordinate (rgIntegerDisplacement (x.val 1)) 0 : ℂ)) =
        ∑' x : RGAnchoredPositionTuple 1,
        B.value 2 (jetQuadraticWord 0 JetMultiIndex.zero) x.val *
          (jetMomentumCoordinate (rgIntegerDisplacement (x.val 1)) 0 : ℂ) := by
      apply tsum_congr
      intro x
      by_cases hx : x.val 1 = 0
      · simp [hx, jetMomentumCoordinate, rgIntegerDisplacement]
      · rw [he _ _ (fun hw => hx ((hw.2.2 1 0).trans x.property))]
    have hl (x : RGAnchoredPositionTuple 1) :
        A.value 2 ![(jetBlackLabel 0, JetMultiIndex.unit 0),
          (jetWhiteLabel 0, JetMultiIndex.zero)] x.val =
        B.value 2 ![(jetBlackLabel 0, JetMultiIndex.unit 0),
          (jetWhiteLabel 0, JetMultiIndex.zero)] x.val :=
      he _ _ (fun h => (by decide : (1 : ℕ) ≠ 0) h.2.1)
    have hr (x : RGAnchoredPositionTuple 1) :
        A.value 2 (jetQuadraticWord 0 (JetMultiIndex.unit 0)) x.val =
        B.value 2 (jetQuadraticWord 0 (JetMultiIndex.unit 0)) x.val :=
      he _ _ (fun h => (by decide : (1 : ℕ) ≠ 0) h.2.1)
    simp_rw [hm, hl, hr]
  · apply chartQuarticReadout_eq_of_value
    funext m x
    exact he m x (fun hx => (by decide : (4 : ℕ) ≠ 2) hx.1)

/-- Both measured scalar outputs of the actual second chart step.
The ratio reads the signed unary contraction of the normalized
remainder and the full branching sum. The raw quartic reads those
same sums and the prescribed carry. The beta uses its own outgoing
ratio and converts the result to a physical-site density. -/
theorem chartRestart_readouts_of_zero_mass_slope_of_finiteAt (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi)
    (hν : (h (Fin.last 1)).1.1 = 0) (hv : (h (Fin.last 1)).1.2.1 = 0)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    let C := chartCellCandidate D
    let G := jetKernelCanonicalIntegration (fun _ => C.pair h)
    let t := infraredScale D 2
    let I := (C.rem 1 B).normalize (1 + KernelChart.z h)
    let P := C.input h (C.next (j := 0) h B)
    let S := G.selfPart 1 I
    let N := G.branchingPart 1 P
    let u := (h (Fin.last 1)).1.2.2
    let r := C.read h (C.step h (C.next (j := 0) h B))
    I.FiniteAt κ b t → (G.selfPart 1 P).FiniteAt κ b t →
      S.FiniteAt κ b t → N.FiniteAt κ b t →
      let z := ((S.localReadout t).slope 0 0 + (N.localReadout t).slope 0 0) /
        chartCellUnit 0 0
      let l := (S.localReadout t).quartic + (N.localReadout t).quartic
      r.2.1 = z ∧ r.1.quartic = u + l ∧
        r.2.2 / 2 = quarticIncrement (u + l) z u / 2 := by
  intro C G t I P S N u r hI hSP hS hN z l
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let c : JetLocalCoefficients := ⟨0, 0, u⟩
  let L := JetKernel.localize chartCellFermi t c
  have hL : L = jetLocalQuartic chartCellFermi u := by
    apply JetKernel.ext_value
    funext n a x
    simp [L, c, JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      JetKernel.onsite]
  have hP : P = L.add I :=
    (chartRestart_input_eq_of_zero_mass_slope D h B hν hv).trans
      (congrArg (fun K => K.add I) hL.symm)
  have hLf := JetKernel.localize_finiteAt chartCellFermi κ b t c
  have hPf : P.FiniteAt κ b t := hP.symm ▸ hLf.add hI ht.le
  have hs : (G.selfPart 1 (L.add I)).FiniteAt κ b t := hP ▸ hSP
  obtain ⟨hSs, hSq⟩ := chartSelfReadouts_add_local_of_finiteAt
    (fun _ => C.pair h) 1 t c I hκ hb ht hs hS
  rw [← hP] at hSs hSq
  change ((G.selfPart 1 P).localReadout t).slope 0 0 = (S.localReadout t).slope 0 0 at hSs
  change ((G.selfPart 1 P).localReadout t).quartic = (S.localReadout t).quartic at hSq
  have hIr : I.IsIrrelevant := by
    have hi : (C.rem 1 B).IsIrrelevant :=
      @JetKernel.trim_isIrrelevant chartCellSampler chartCellFermi _ D 1
    exact hi.normalize _
  have hPr : P.localReadout t = c := by
    rw [hP]
    exact JetKernel.localReadout_localize_add_irrelevant hIr hI hκ hb ht c
  have hR : r.1 = ((P.add (G.selfPart 1 P)).add N).localReadout t := rfl
  rw [(hPf.add hSP ht.le).localReadout_add hN hκ hb ht,
    hPf.localReadout_add hSP hκ hb ht, hPr] at hR
  have hSlope : r.1.slope 0 0 =
      (S.localReadout t).slope 0 0 + (N.localReadout t).slope 0 0 := by
    rw [hR]
    simp only [JetLocalCoefficients.add, c, Pi.zero_apply, zero_add, hSs]
  have hq : r.1.quartic = u + l := by
    rw [hR]
    simp only [JetLocalCoefficients.add, c, l, hSq, add_assoc]
  have hz : r.2.1 = z := congrArg (· / chartCellUnit 0 0) hSlope
  refine ⟨hz, hq, ?_⟩
  change quarticIncrement r.1.quartic r.2.1 u / 2 = _
  rw [hq, hz]

end TiltedIsing.Impl.Reference.GMT17Native
