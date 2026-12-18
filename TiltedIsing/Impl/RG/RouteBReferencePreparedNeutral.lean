-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedRun
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.RouteBReferenceSingletonRestore
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import TiltedIsing.Impl.Reference.C3QuarticSampledSeedSymbol
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem orientedSeedCharge (G : AdaptedInfraredCutoffData) {f : ℕ}
    (a : Fin f → JetLeg) (w : Fin 2) :
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (w = 0)
      else !decide (w = 0)
    (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) =
      -(∑ i, referenceFlavorCharge (a i).1 w) := by
  intro α ω
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h (v : Fin 4) (u : Fin 2) :
      let l := (packet7C3SeedLabelEquiv G f (fun _ => referenceTorus_jetToLabel v)) i
      let t := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (u = 0)
        else !decide (u = 0)
      (if l.1 = t then (if l.2 then (1 : ℤ) else -1) else 0) =
        -referenceFlavorCharge v u := by
    by_cases hD : 0 < (referenceLatticeAdaptedMatrix G).det <;>
      fin_cases v <;> fin_cases u <;> simp [packet7C3SeedLabelEquiv, hD,
        referenceTorus_jetToLabel, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor]
  by_cases hD : 0 < (referenceLatticeAdaptedMatrix G).det <;>
    simpa [α, ω, packet7C3SeedLabelEquiv, hD] using h (a i).1 w

/-- Separate chirality support of the labelled UV coefficients survives
sampling, exterior projection and the field-unit conversion at shell zero.
The empty word uses the ordinary Taylor-trimmed seed of the same run. -/
theorem packet8RouteBReferenceMixedRun_prepared_zero_neutral_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive.sourcePrepared 0 w n a x = 0 := by
  classical
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  have hW (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
      (ω : Bool) (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
      W f m hf χ α = 0 := by
    unfold W routeBReferenceUVMeasure
    exact referenceUV_sumCoefficients_eq_zero _ _
      (fun r => by rw [hV f m hf χ α ω hα r, smul_zero])
  let X := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
  change X.sourcePrepared 0 w n a x = 0
  rw [X.sourcePrepared_zero_eq_endpoint (by rfl)]
  cases w with
  | nil =>
    let ν (f : ℕ) (α : Fin f → Bool × Bool) := if hf : 2 ≤ f then
      (packet7C3SeedPhysicalFactor G f : ℂ) • W f 0 hf Fin.elim0 α else 0
    have hν : (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).ReferenceFlavorNeutral :=
      packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport G ν (by
        intro f α ω hα
        unfold ν
        split_ifs with hf
        · rw [hW f 0 hf Fin.elim0 α ω hα, smul_zero]
        · rfl)
    letI : JetSamplingKernel := jetF54SamplingKernel G
    have hn : ((o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).normalize
        (1 + nativeStepRatio G g 0)).ReferenceFlavorNeutral := by
      intro f α y hα
      simp only [JetKernel.normalize, hν f α y hα, mul_zero]
    change (packet7C3SampledOrdinarySeed G ν (1 + nativeStepRatio G g 0)).value n a x = 0
    rw [packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint]
    exact (hn.trim G.shell 0) n a x ha
  | cons e es =>
    have hz (π : Equiv.Perm (Fin n)) :
        routeBReferenceMixedOrderedSource G b g c W (e, es) n (a ∘ π) (x ∘ π) = 0 := by
      have hπ : (∑ i, referenceFlavorCharge ((a ∘ π) i).1) ≠ 0 := by
        rw [show (∑ i, referenceFlavorCharge ((a ∘ π) i).1) =
          ∑ i, referenceFlavorCharge (a i).1 from Equiv.sum_comp π
            (fun i => referenceFlavorCharge (a i).1)]
        exact ha
      obtain ⟨v, hv⟩ : ∃ v : Fin 2, (∑ i, referenceFlavorCharge ((a ∘ π) i).1 v) ≠ 0 := by
        contrapose! hπ
        funext v
        simpa only [Finset.sum_apply, Pi.zero_apply] using hπ v
      unfold routeBReferenceMixedOrderedSource
      split_ifs with hf hm
      · have hcharge := orientedSeedCharge G (a ∘ π) v
        let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (v = 0)
          else !decide (v = 0)
        have hzero (χ : Fin (e :: es).length → Bool) :
            W n (e :: es).length hf.1 χ
              (packet7C3SeedLabelEquiv G n (fun i => referenceTorus_jetToLabel ((a ∘ π) i).1)) = 0 :=
          hW _ _ _ _ _ ω (hcharge.trans_ne (neg_ne_zero.mpr hv))
        simp only [hzero, routeBReferenceMixedSample, routeB_slotSample, VectorMeasure.map_zero,
          VectorMeasure.integral_zero_vectorMeasure, integral_zero, mul_zero, zero_mul,
          Finset.sum_const_zero]
      · rfl
      · rfl
    change sourceRGRawNormalize (1 + nativeStepRatio G g 0)
      (routeBReferenceMixedSource G b g c W (e, es)) n a x = 0
    simp only [sourceRGRawNormalize, routeBReferenceMixedSource, routeBSourceEndpoint]
    split_ifs <;> simp [jetAntisymmetrize, hz]

/-- At the first shell, separate chirality support of the UV orders
eliminates the off-diagonal local restore for the sampled run. -/
theorem packet8RouteBReferenceMixedRun_bilinearRead_zero_offDiagonal_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (e : CoefficientRgEdge) (i j : Fin 2) (hij : i ≠ j) :
    (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive.bilinearRead 0 e i j = 0 :=
  packet8RouteBReferenceMixedRun_bilinearRead_offDiagonal_of_neutral A b g c V hfin 0 e i j
    (by simp [routeBReferenceIncoming])
    (packet8RouteBReferenceMixedRun_prepared_zero_neutral_of_orderSupport A b g c V hfin hV) hij

end TiltedIsing.Impl.RG.Packet3
