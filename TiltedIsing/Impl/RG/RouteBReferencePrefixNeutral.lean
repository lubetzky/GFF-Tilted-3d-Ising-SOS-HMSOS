-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedNeutral

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.RouteBReferenceSingletonRestore
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem orderedField_flavorVanishing
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (hg : ∀ l m, g.value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (U : SourceWord → Raw)
    (hU : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → U w n a x = 0)
    (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    orderedField g U e n a x = 0 := by
  have hs (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 d.datum (fun _ => U e) n a x = 0 :=
    rawColorContraction_flavorVanishing g hg d.datum _ (fun _ => hU e) n a x ha
  have hb (r : ℕ) (d : JetKernelOneStepColorDatum (r+2)) :
      allocate e U (fun K => sourceRGRawColorContraction g (r+2) d K n a x) = 0 := by
    unfold allocate
    have hz (w : Fin e.length → Fin (r+2)) :
        sourceRGRawColorContraction g (r+2) d (fun l => U (subword e w l)) n a x = 0 :=
      rawColorContraction_flavorVanishing g hg d _ (fun l => hU (subword e w l)) n a x ha
    simp only [hz, mul_zero, Finset.sum_const_zero]
  simp only [orderedField, hU e n a x ha, hs, hb, mul_zero, tsum_zero, add_zero]

private theorem sourceR_flavorVanishing
    (D : KernelChart) (k : ℕ) (e : CoefficientRgEdge) (U : Raw)
    (hU : ∀ n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → U n a x = 0)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    D.sourceR k e U n a x = 0 := by
  let R := fun b => @sourceBilinearSpatialRemainder D.sampler D.shell k (bilinear e U b)
  have hR (b : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (y : Fin 2 → Pt)
      (hb : (∑ i, referenceFlavorCharge (b i)) ≠ 0) : R b m y = 0 := by
    have hB : bilinear e U b = 0 := by
      funext m y
      exact hU 2 (fun i => (b i, m i)) _ hb
    unfold R sourceBilinearSpatialRemainder
    rw [hB]
    have hRow (o : remainderOutput ⁻¹' {(m, y)}) :
        @remainderCoefficient D.sampler D.shell k 0 o.val = 0 := by
      rcases o with ⟨o, _⟩
      cases o <;> simp [remainderCoefficient, carried, taylorCoefficient]
    simp only [hRow, tsum_zero]
  unfold KernelChart.sourceR sourceRGRawAdd sourceRGRawSub liftBilinear sourceRGRawSector
  rw [hU n a x ha]
  by_cases hn : n = 2
  · subst n
    simp only [dite_true, bilinear, Prod.eta, hU 2 a _ ha, sub_zero, zero_add]
    exact jetKernelOneStepAlternating_charge_support
      (fun (b : Fin 2 → JetLeg) y => R (fun i => (b i).1) (fun i => (b i).2) y)
      (fun l : JetLeg => referenceFlavorCharge l.1)
      (fun b y hb => hR (fun i => (b i).1) _ y hb) a _ ha
  · simp only [dite_eq_right hn, sub_self, add_zero]

private theorem sourceLocal_diagonal_flavorVanishing
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 2 → ℂ)
    (hl : ∀ i j, i ≠ j → l i j = 0)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    sourceLocal e l n a x = 0 := by
  unfold sourceLocal liftBilinear sourceRGRawSector
  by_cases hn : n = 2
  · subst n
    simp only [dite_true, sourceBilinearAlternating]
    apply jetKernelOneStepAlternating_charge_support _
      (fun j : JetLeg => referenceFlavorCharge j.1) _ _ _ ha
    intro b y hb
    split_ifs with h
    · have hv : infraredLabelFlavor (b 0).1 ≠ infraredLabelFlavor (b 1).1 := by
        intro hv
        apply hb
        ext w
        by_cases hw : infraredLabelFlavor (b 1).1 = w <;>
          simp [Fin.sum_univ_two, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
            h.1, h.2.1, hv, hw]
      rw [hl _ _ hv, mul_zero]
    · rfl
  · simp only [dite_eq_right hn]

/-- Previous-shell contractions, singleton Taylor subtraction and the
diagonal local restore preserve the separate flavor support on the
actual marked prefix. The empty prepared word supplies the ordinary input. -/
theorem packet8RouteBReferenceMixedRun_prepared_neutral_of_orderSupport_and_ordinary
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (hOrd : let X := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
      ∀ k, ((physicalKernelChart A false).input (X.state k).1 (X.state k).2).ReferenceFlavorNeutral)
    (k : ℕ) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive.sourcePrepared k w n a x = 0 := by
  let B := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
  let D := physicalKernelChart A false
  induction k generalizing w n with
  | zero =>
    exact packet8RouteBReferenceMixedRun_prepared_zero_neutral_of_orderSupport A b g c V hfin hV
      w n a x ha
  | succ k ih =>
    change B.sourcePrepared (k+1) w n a x = 0
    cases w with
    | nil => exact hOrd (k+1) n a x ha
    | cons e es =>
      have hG (l m) (h : (B.paired k).value l m ≠ 0) :
          referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
        rw [packet8RouteBReferenceMixedRun_paired A b g c V hfin k,
          packet8RouteBReferenceRun_paired A g c V hfin k (hratio k)] at h
        exact sourceRGShellPairing_referenceFlavorCharge (physicalNativeShellChart A) _ l m h
      have hU : ∀ w n (a : Fin n → JetLeg) x,
          (∑ i, referenceFlavorCharge (a i).1) ≠ 0 →
          orderedField (B.paired k) (B.sourcePrepared k) w n a x = 0 :=
        orderedField_flavorVanishing _ hG _ (fun w n a x h => ih w n a x h)
      have hp : B.sourcePrefix (k+1) (e,es) n a x = 0 := by
        change (if es = [] then D.sourceR (k+1) e
          (orderedField (B.paired k) (B.sourcePrepared k) (e :: es))
          else orderedField (B.paired k) (B.sourcePrepared k) (e :: es)) n a x = 0
        split_ifs
        · exact sourceR_flavorVanishing _ _ _ _ (hU (e :: es)) n a x ha
        · exact hU (e :: es) n a x ha
      have hl : sourceLocal e (B.source (k+1) e) n a x = 0 := by
        refine sourceLocal_diagonal_flavorVanishing e _ ?_ n a x ha
        intro u v huv
        change (if u = v then _ else (0 : ℂ)) = 0
        rw [ite_eq_right huv]
      simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        sourceRGRawAdd, sourceRGRawNormalize, hp, mul_zero, zero_add]
      split_ifs
      · exact hl
      · rfl

/-- The ordinary input of the mixed reference run keeps separate flavor
support under prescribed Taylor localization and the dressed pairing. -/
theorem packet8RouteBReferenceMixedRun_ordinary_neutral_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) :
    let X := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
    ((physicalKernelChart A false).input (X.state k).1 (X.state k).2).ReferenceFlavorNeutral := by
  let G := physicalNativeShellChart A
  let D := physicalKernelChart A false
  let B := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
  have hEmbed (j : ℕ) (l : JetLocalCoefficients) : (D.embed j l).ReferenceFlavorNeutral :=
    JetKernel.localize_referenceFlavorNeutral _ _ _
  have hKin (j : ℕ) (z : ℂ) : (D.kin j z).ReferenceFlavorNeutral :=
    hEmbed j _
  induction k with
  | zero =>
    exact packet8RouteBReferenceMixedRun_prepared_zero_neutral_of_orderSupport A b g c V hfin
      hV []
  | succ k ih =>
    let J := D.input (B.state k).1 (B.state k).2
    let K := (jetKernelCanonicalIntegration (fun _ => B.paired k)).integration k J
    have hPair : B.paired k =
        (physicalKernelChart A true).pair (routeBReferenceCovarianceHistory G g k) :=
      (packet8RouteBReferenceMixedRun_paired A b g c V hfin k).trans
        (packet8RouteBReferenceRun_paired A g c V hfin k (hratio k))
    have hK : K.ReferenceFlavorNeutral := by
      unfold K
      rw [hPair]
      exact sourceRGGaussianStep_referenceFlavorNeutral G
        (fun _ => (physicalKernelChart A true).mult k (routeBReferenceCovarianceHistory G g k))
        k ih
    let H : Hist (k+1) := (B.state (k+1)).1
    let ζ := KernelChart.z H
    have hNext : (B.state (k+1)).2.ReferenceFlavorNeutral :=
      referenceFlavorNeutral_add (referenceFlavorNeutral_add (hEmbed (k+1) _) (hKin (k+1) ζ))
        (@JetKernel.ReferenceFlavorNeutral.trim D.sampler _ K hK D.shell (k+1))
    have hKin' : ((D.kin (k+1) ζ).smul (-1)).ReferenceFlavorNeutral := by
      intro n a x ha
      simp only [JetKernel.smul, hKin _ _ n a x ha, mul_zero]
    have hPre : ((((B.state (k+1)).2.add ((D.kin (k+1) ζ).smul (-1)))).normalize
        (1+ζ)).ReferenceFlavorNeutral := by
      intro n a x ha
      simp only [JetKernel.normalize, JetKernel.add, hNext n a x ha, hKin' n a x ha,
        add_zero, mul_zero]
    have hLocal : (jetLocalQuartic D.p (H (Fin.last (k+1))).1.2.2).ReferenceFlavorNeutral := by
      unfold jetLocalQuartic
      apply referenceFlavorNeutral_onsite
      ext f
      fin_cases f <;> decide
    change (D.input H (B.state (k+1)).2).ReferenceFlavorNeutral
    simpa only [KernelChart.input, Nat.succ_ne_zero, ite_false, ζ] using
      referenceFlavorNeutral_add hPre hLocal

/-- Separate chirality support of the same UV coefficient family gives
separate flavor support for every prepared word of the reference run. -/
theorem packet8RouteBReferenceMixedRun_prepared_neutral_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive.sourcePrepared k w n a x = 0 :=
  packet8RouteBReferenceMixedRun_prepared_neutral_of_orderSupport_and_ordinary A b g c V hfin hV
    hratio (packet8RouteBReferenceMixedRun_ordinary_neutral_of_orderSupport A b g c V hfin hV hratio)
    k w n a x ha

/-- On the neutral reference prefix, only the diagonal zero-transfer
probe remains to identify the prescribed singleton restore. -/
theorem packet8RouteBReferenceMixedRun_singleton_local_of_orderSupport_and_diagonal_probe
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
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
    X.source (k+1) e i j = (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e i j := by
  intro D X w P R hfield hdiag
  refine packet8RouteBReferenceMixedRun_singleton_local_of_probe A b g c V hfin k e i j
    hfield hdiag ?_
  exact packet8RouteBReferenceMixedRun_bilinearRead_offDiagonal_of_neutral A b g c V hfin k e i j
    (hratio k) (packet8RouteBReferenceMixedRun_prepared_neutral_of_orderSupport A b g c V hfin hV hratio k)

end TiltedIsing.Impl.RG.Packet3
