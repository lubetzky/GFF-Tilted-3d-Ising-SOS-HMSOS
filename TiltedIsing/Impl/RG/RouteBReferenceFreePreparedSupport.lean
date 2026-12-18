-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBareDiagonal
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance
import TiltedIsing.Impl.Reference.C3QuarticSampledSeedSymbol

/-! # Prepared support at zero coupling in the sampled Route B run -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem routeBReferenceUVMeasure_zero_of_bare_zero
    (G : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders)
    (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (hfin)
    (hV : V f m hf χ α 0 = 0) :
    routeBReferenceUVMeasure G 0 V f m hf χ α hfin = 0 := by
  unfold routeBReferenceUVMeasure
  apply referenceUV_sumCoefficients_eq_zero
  intro r
  cases r <;> simp [hV, zero_pow]

private theorem routeB_ordinarySeed_zero_of_zero_input
    (G : AdaptedInfraredCutoffData)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hν : ∀ f α, ν f α = 0) (ζ : ℂ) :
    packet7C3SampledOrdinarySeed G ν ζ = JetKernel.zero G.shell.p := by
  letI : JetSamplingKernel := jetF54SamplingKernel G
  have hν' (f α) : packet7C3OrdinaryPhysicalCoefficients G ν f α = 0 := by
    simp [packet7C3OrdinaryPhysicalCoefficients, hν]
  have hmarks (n α) : referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
      n α = 0 := by
    cases n <;> simp [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure, hν']
  have hK : o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν) =
      JetKernel.zero G.shell.p := by
    unfold o4PretrimEndpoint
    apply JetKernel.ofRelative_eq_zero
    intro n α x
    simp [referencePlanar_markRelative, hmarks, referencePlanar_sampledValue]
  have hN : (JetKernel.zero G.shell.p).normalize ζ = JetKernel.zero G.shell.p := by
    apply JetKernel.ext_value
    funext n α x
    simp [JetKernel.normalize, JetKernel.zero]
  rw [packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint, hK, hN]
  apply JetKernel.trim_eq_zero_of_onsite_quadratic_zeroJets
  · intro n a x _
    rfl
  · intro n a x h
    exact (h rfl).elim

/-- At zero coupling, the bare degree bound gives an empty prepared
ordinary endpoint and a purely quadratic prepared singleton. -/
theorem routeBTaylorSeed_free_prepared_support_of_zeroOrder
    (A : AdaptedInfraredCutoffData) (b : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m (hf : 2 ≤ f) χ α, 2*m < f → V f m hf χ α 0 = 0)
    (e : CoefficientRgEdge) :
    let B := (routeBTaylorSeed (packet8RouteBReferenceMixedRun A b 0 c V hfin)).toPrimitive
    B.sourcePrepared 0 [] = 0 ∧
      ∀ n, n ≠ 2 → ∀ a x, B.sourcePrepared 0 [e] n a x = 0 := by
  classical
  intro B
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G 0 V f m hf χ α (hfin f m hf χ α)
  have hW f m hf χ α (h : 2*m < f) : W f m hf χ α = 0 :=
    routeBReferenceUVMeasure_zero_of_bare_zero G V f m hf χ α _ (hV f m hf χ α h)
  constructor
  · rw [B.sourcePrepared_zero_eq_endpoint (by rfl)]
    let ν (f : ℕ) (α : Fin f → Bool × Bool) := if hf : 2 ≤ f then
      (packet7C3SeedPhysicalFactor G f : ℂ) • W f 0 hf Fin.elim0 α else 0
    change (packet7C3SampledOrdinarySeed G ν (1 + nativeStepRatio G 0 0)).value = 0
    have hν f α : ν f α = 0 := by
      unfold ν
      split_ifs with hf
      · rw [hW _ _ _ _ _ (by omega), smul_zero]
      · rfl
    rw [routeB_ordinarySeed_zero_of_zero_input G ν hν]
    rfl
  · intro n hn a x
    rw [B.sourcePrepared_zero_eq_endpoint (by rfl)]
    have hrow (π : Equiv.Perm (Fin n)) :
        routeBReferenceMixedOrderedSource G b 0 c W (e, []) n (a ∘ π) (x ∘ π) = 0 := by
      unfold routeBReferenceMixedOrderedSource
      split_ifs with hf hjet
      · have hz (χ : Fin 1 → Bool) :
            W n 1 hf.1 χ (packet7C3SeedLabelEquiv G n
              (fun l => referenceTorus_jetToLabel ((a ∘ π) l).1)) = 0 := hW _ _ _ _ _ (by omega)
        simp only [List.length_cons, List.length_nil, Nat.zero_add, hz, routeBReferenceMixedSample,
          routeB_slotSample, VectorMeasure.map_zero, VectorMeasure.integral_zero_vectorMeasure,
          integral_zero, mul_zero, zero_mul, Finset.sum_const_zero]
      · rfl
      · rfl
    change ((Nat.factorial 1 : ℂ)⁻¹ * ((1 + nativeStepRatio G 0 0)⁻¹ ^ (n / 2) *
      routeBReferenceMixedSource G b 0 c W (e, []) n a x)) = 0
    simp [routeBReferenceMixedSource, routeBSourceEndpoint, jetAntisymmetrize, hrow]

end TiltedIsing.Impl.RG.Packet3
