-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSymbol
public import TiltedIsing.Impl.Reference.NativeInsertion
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Tactic

/-! # The native local source read in the prescribed restart -/

public section

open Filter
open scoped Topology BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem rawColorContraction_flavorVanishing
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (hg : ∀ l m, g.value l m ≠ 0 → referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → Raw)
    (hK : ∀ v n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → K v n a x = 0)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    sourceRGRawColorContraction g r d K n a x = 0 := by
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  unfold sourceRGRawColorContraction sourceRGRawSector
  by_cases hn : n = firstTreeRoleCount
    (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external
  · subst n
    rw [dite_eq_left rfl]
    unfold jetKernelOneStepAlternatingContraction
    apply jetKernelOneStepAlternating_charge_support _
      (fun l : JetLeg => referenceFlavorCharge l.1) _ _ _ ha
    intro b y hb
    unfold jetKernelOneStepNormalizedContraction
    rw [jetKernelOneStepContraction_charge_support d.family
      (fun i => (d.length i).symm ▸ d.even i) _ (fun l : JetLeg => referenceFlavorCharge l.1)
      hg _ (fun v α z hc => by
        by_contra hα
        exact hc (by simp [sourceRGRawMaskedInput, hK v _ α z hα])) b y hb, mul_zero]
  · exact dite_eq_right hn

/-- The off-diagonal zero-transfer probe vanishes on the actual
prescribed reference shell when the prepared words conserve each
flavor. The carry and every labelled allocation respect this rule. -/
theorem packet8RouteBReferenceMixedRun_bilinearRead_offDiagonal_of_neutral
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
    let X := packet8RouteBReferenceMixedRun A b g c V hfin
    let D := physicalNativeShellChart A
    1 + routeBReferenceIncoming D g k ≠ 0 →
    (∀ (w : SourceWord) n (α : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (α l).1) ≠ 0 →
      X.toPrimitive.sourcePrepared k w n α x = 0) →
    i ≠ j → X.toPrimitive.bilinearRead k e i j = 0 := by
  intro X D hz hU hij
  let G := X.toPrimitive.paired k
  let U := X.toPrimitive.sourcePrepared k
  change ∀ (w : SourceWord) n (α : Fin n → JetLeg) x,
    (∑ l, referenceFlavorCharge (α l).1) ≠ 0 → U w n α x = 0 at hU
  have hG : G = (physicalKernelChart A true).pair (routeBReferenceCovarianceHistory D g k) :=
    packet8RouteBReferenceRun_paired A g c V hfin k hz
  have hg (l m) (h : G.value l m ≠ 0) : referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    rw [hG] at h
    exact sourceRGShellPairing_referenceFlavorCharge D _ l m h
  have ha : (∑ l, referenceFlavorCharge (![jetBlackLabel i, jetWhiteLabel j] l)) ≠ 0 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hW (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) :
      bilinear e (orderedField G U [e]) ![jetBlackLabel i, jetWhiteLabel j] m x = 0 := by
    unfold bilinear orderedField
    rw [hU _ _ _ _ ha]
    have hs (d : JetKernelOneStepCanonicalSelfIndex) : sourceRGRawColorContraction G 1
        d.datum (fun _ => U [e]) 2 (fun l => (![jetBlackLabel i, jetWhiteLabel j] l, m l))
        (fun l => x l + anchor e) = 0 :=
      rawColorContraction_flavorVanishing G hg d.datum _ (fun _ => hU [e]) _ _ _ ha
    have hb (r : ℕ) (d : JetKernelOneStepColorDatum (r+2)) :
        allocate [e] U (fun K => sourceRGRawColorContraction G (r+2) d K 2
          (fun l => (![jetBlackLabel i, jetWhiteLabel j] l, m l)) (fun l => x l + anchor e)) = 0 := by
      have hz (w : Fin (([e] : SourceWord).length) → Fin (r+2)) :
          sourceRGRawColorContraction G (r+2) d (fun l => U (subword [e] w l)) 2
            (fun l => (![jetBlackLabel i, jetWhiteLabel j] l, m l)) (fun l => x l + anchor e) = 0 :=
        rawColorContraction_flavorVanishing G hg d _ (fun l => hU (subword [e] w l)) _ _ _ ha
      simp only [allocate, hz, mul_zero, Finset.sum_const_zero]
    simp only [hs, hb, mul_zero, tsum_zero, add_zero]
  exact show sourceBilinearSymbol ![jetBlackLabel i, jetWhiteLabel j]
    (bilinear e (orderedField G U [e]) ![jetBlackLabel i, jetWhiteLabel j]) 0 = 0 by
    simp only [sourceBilinearSymbol, hW, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- The finite-volume zero-transfer probe is in the pre-absorption
field units. Its calibrated limit acquires exactly one outgoing
divisor when it is used as a prescribed diagonal local seed. -/
theorem packet8RouteBReferenceMixedRun_singleton_local_of_probe
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
    let D := physicalNativeShellChart A
    let X := packet8RouteBReferenceMixedRun A b g c V hfin
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let P := packet7C3Parameters D
    let R := packet7InitialRadius D
    packet7C3Field D g (k+1) ≠ 0 →
    (i = j → ∃ p : ℂ,
      Tendsto (fun L : ℝ => nativeSourceProbe R L (0, 0) w w
        (gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w (k+1) L))
        atTop (𝓝 p) ∧
      X.toPrimitive.bilinearRead k e i j = c e.2 i * p / packet7C3OutgoingDensity D g 0 w) →
    (i ≠ j → X.toPrimitive.bilinearRead k e i j = 0) →
    X.source (k+1) e i j = (1 + (X.history (k+1)).2)⁻¹ *
      X.toPrimitive.bilinearRead k e i j := by
  intro D X w P R hfield hdiag hoff
  change (if i = j then c e.2 i * packet7C3Density D g (k+1) w else 0) =
    (1 + nativeStepRatio D g (k+1))⁻¹ * X.toPrimitive.bilinearRead k e i j
  by_cases hij : i = j
  · obtain ⟨p, hp, hread⟩ := hdiag hij
    have hlim := hp.limUnder_eq
    change (limUnder atTop (fun L : ℝ => nativeSourceProbe R L (0, 0) w w
        (gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w (k+1) L))) = p at hlim
    rw [ite_eq_left hij, hread, packet7C3Density, nativeOutgoingDensity_eq_probe_divisor D g (k+1) w hfield,
      hlim]
    simp only [nativeDivisor, nativeStepRatio, div_eq_mul_inv]
    ring
  · rw [ite_eq_right hij, hoff hij, mul_zero]

end TiltedIsing.Impl.RG.Packet3
