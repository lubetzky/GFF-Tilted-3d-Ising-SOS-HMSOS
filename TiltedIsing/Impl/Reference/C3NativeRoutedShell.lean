-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledShell
public import TiltedIsing.Impl.Reference.C3SeedRoutedInput
public import TiltedIsing.Impl.Reference.C3QuarticLimit
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedIntegral
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # The signed shell comparison on exactly conserved routed words -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- A signed connected matching integrated with the native C.3 shell
multiplier. Its incoming symbols use physical momentum coordinates.
The original Wick sign and normalization are retained. -/
@[expose] noncomputable def packet7C3NativeWickRoutedIntegral
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n+1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin (n+1) → Fin 4) (u : Fin (n+1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) : ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    let root := A.owner (Fin.natAdd (q+q) (0 : Fin (n+1)))
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ D.shell.p w α u
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let slot (v : Fin r) (i : Fin (d v+2)) := A.routedSlotsEquiv d hd ⟨v,i⟩
    jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then
          let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
          let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
          (∏ e, P.shellMultiplier c j (z j)
            (packet7C3Chirality (referenceLatticeOrientedFlavor D (w e))) (P.chartInv (t e))) *
          ∏ v, if mask v (b ∘ slot v) then F v (b ∘ slot v) (ℓ ∘ slot v) else 0
        else 0)
  else 0

/-- A connected signed matching on the selected C.3 chart can use the
native incoming covariance and any identified native leaf symbol.
Leaf identification is required only for exactly conserving words
strictly inside the adapted cutoff. The signed normalization, original
mask, and the choice of rooted loop variables are identical on both sides
(§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3SelectedWickRoutedIntegral_eq_native_of_leafSymbols
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
    (i : W.weights × DressedSourceParameter s.val b₀)
    (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n+1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin (n+1) → Fin 4) (u : Fin (n+1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2) :
    let D := packet7C3SelectedChart B i
    ∀ (K : Fin r → JetKernel D.shell.p)
      (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
      (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ),
      (∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j) →
      (∀ v β p, mask v β →
        (∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) →
        (∑ i, infraredPhysicalMomenta D.shell.p β p i) = 0 →
        (K v).symbol (d v + 1) β p = F v β p) →
      coefficientRgReferenceWickRoutedIntegral D z j A σ w α u d hd K mask =
        packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F mask := by
  intro D K mask F hu hLeaf
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  rw [coefficientRgReferenceWickRoutedIntegral, packet7C3NativeWickRoutedIntegral]
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · simp only [dite_eq_left hc]
    let root := A.owner (Fin.natAdd (q+q) (0 : Fin (n+1)))
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ D.shell.p w α u
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let slot (v : Fin r) (i : Fin (d v+2)) := A.routedSlotsEquiv d hd ⟨v,i⟩
    congr 1
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    by_cases hzero : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0
    · simp only [ite_eq_left hzero]
      let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      let C e := criticalComplexShells D z true j (w e) (t e)
      change (∏ e, C e) * (∏ v, if mask v (b ∘ slot v) then
        (K v).symbol (d v+1) (b ∘ slot v) (ℓ ∘ slot v) else 0) =
        (∏ e, P.shellMultiplier c j (z j)
          (packet7C3Chirality (referenceLatticeOrientedFlavor D (w e))) (P.chartInv (t e))) *
          (∏ v, if mask v (b ∘ slot v) then F v (b ∘ slot v) (ℓ ∘ slot v) else 0)
      simp_rw [show ∀ e, P.shellMultiplier c j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D (w e))) (P.chartInv (t e)) =
          C e from fun e => packet7C3Selected_shellMultiplier_eq_sampled B i j z (w e) (t e)]
      by_cases hC : ∀ e, C e ≠ 0
      · have hnorm (e : Fin q) : momentumNorm (D.A (t e)) < 2 * infraredScale D.shell j :=
          criticalComplexReferenceShell_adaptedNorm_lt D z j (w e) (t e) (hC e)
        have hword := referenceWickWord_adaptedNorm_lt D z j A σ w u t d hd hu hC
        have hcarrier := A.wickWord_carrier_of_routeMomenta root σ hc D.shell.p w α u d hd hzero
          (fun l => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hu l)).le)
          k (fun e => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hnorm e)).le)
        apply congrArg ((∏ e, C e) * ·)
        apply Finset.prod_congr rfl
        intro v _
        by_cases hm : mask v (b ∘ slot v)
        · rw [ite_eq_left hm, ite_eq_left hm]
          exact hLeaf v _ _ hm (hword v) (hcarrier v).2
        · rw [ite_eq_right hm, ite_eq_right hm]
      · push Not at hC
        obtain ⟨e,he⟩ := hC
        rw [Finset.prod_eq_zero (Finset.mem_univ e) he, zero_mul, zero_mul]
    · simp only [ite_eq_right hzero]
  · simp only [dite_eq_right hc]

/-- At depth zero the supplied physical Fourier leaf is the actual
normalized seed with the native initial local quartic reinserted.
This instantiates the signed routed matching using the initial ratio
of the same native history (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3SelectedFirstWickRoutedIntegral_eq_native_of_seed
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
    (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n+1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin (n+1) → Fin 4) (u : Fin (n+1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let D := packet7C3SelectedChart B i
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s₀ := infraredScale D.shell 0
    let z k := P.scalarRatio (limitLocalValues c
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g k))
    let l k := packet7C3ComplexQuartic D k g
    let N := packet7C3OrdinaryPhysicalCoefficients D ν
    let J := o4PretrimEndpoint D N
    let ζ := 1+z 0
    let K := J.normalize ζ
    let I := packet7C3SampledOrdinarySeed D ν ζ
    let H : JetKernelPrescribedHistory := ⟨fun j => ⟨0,0,l j⟩, fun j => 1+z (j+1)⟩
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let Q := JetKernel.localize D.shell.p s₀ (H.localCoefficients 0)
    let V := Q.add (jetFlowFromWithSampling G D.shell H I 0)
    J.ReferenceFlavorNeutral →
    (∀ n b, IsFiniteMeasure (referencePlanar_endpointMarks N (n+1) b).variation) →
    (∀ n b, ∀ᵐ x ∂(referencePlanar_endpointMarks N (n+1) b).variation, x 0 = 0) →
    K.FiniteAt κ ρ s₀ → I.FiniteAt κ ρ s₀ →
    (∀ i, momentumNorm (D.A (u i)) < 2 * s₀) →
    let F (v : Fin r) (β : Fin (d v+2) → Fin 4) (p : Fin (d v+2) → ℝ × ℝ) :=
      if Even (d v+2) ∧ InfraredBalancedLabels β ∧ (∑ i, referenceFlavorCharge (β i)) = 0 then
        Q.symbol (d v+1) β p + ζ⁻¹ ^ ((d v+2)/2) * o4ContinuumEndpointSymbol N (d v+1) β p -
          (JetKernel.localize D.shell.p s₀ (K.localReadout s₀)).symbol (d v+1) β p
      else 0
    coefficientRgReferenceWickRoutedIntegral D z 0 A σ w α u d hd (fun _ => V) mask =
      packet7C3NativeWickRoutedIntegral D z 0 A σ w α u d hd F mask := by
  intro _ D P c s₀ z l N J ζ K I H G Q V hJ hfin hpin hK hI hu F
  refine packet7C3SelectedWickRoutedIntegral_eq_native_of_leafSymbols B i z 0 A σ w α u
    d hd (fun _ => V) mask F hu ?_
  intro v β p _ hp hzero
  exact packet7C3FirstSampledInput_symbol_eq_of_physicalFourier D l z ν hκ hρ (d v) β p
    hp hzero hJ (hfin _) (hpin _) hK hI

end TiltedIsing.Impl.Reference
