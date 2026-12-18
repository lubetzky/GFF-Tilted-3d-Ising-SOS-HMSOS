-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedLoop
public import TiltedIsing.Impl.RG.RouteBReferencePlaneFieldJetSum
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumLine
import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import Mathlib.Tactic

/-! # Summed plane jets in the reversed sampled loop coordinates -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem sampledLine_reverse (A : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (j : ℕ) (ω : Fin 2) (p : ReferenceSamplingPlane) :
    criticalComplexShells (physicalNativeShellChart A) z true j ω (referenceWickAngularMomentum (-p)) =
      -criticalComplexShells (physicalNativeShellChart A) z true j ω (referenceWickAngularMomentum p) := by
  rw [← vacuumPlaneLine_eq_sampled, ← vacuumPlaneLine_eq_sampled]
  have hp : referenceWickAngularMomentum (-p) = -referenceWickAngularMomentum p := by
    simp [referenceWickAngularMomentum]
  let P := packet7C3Parameters (physicalNativeShellChart A)
  have hinv (q : ℝ × ℝ) : P.chartInv (-q) = -P.chartInv q := by
    ext <;> simp [GMT20Parameters.chartInv] <;> ring
  rw [hp, hinv, GMT20Parameters.shellMultiplier_neg]

/-- On a fixed connected retained matching of conserved transfer, the summed plane jet readout
equals the sampled loop in the exchanged and relabelled incidence coordinates. The tests of the
incoming words are the same signed slot momenta, and reversing the covariance contributes one
minus sign per fast line. -/
theorem retainedMatching_planeJetSum_eq_sampledLoop
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (root root' : Fin (r+1)) (slot : Fin m → Σ i, Fin (src i))
    (b w σ : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin t)) (ω : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0)
    (U : ∀ v, (Fin (f v) → JetMultiIndex) →
      VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v δ, IsFiniteMeasure (U v δ).variation]
    (dirs : ∀ v, (Fin (f v) → JetMultiIndex) → Fin (f v) → List (Fin 2)) :
    let D := physicalNativeShellChart D₀
    let P := packet7C3Parameters D
    let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
    let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
    let a := retainedCharge (retainedVertex pick slot) κ
    let A' := exchangedFamily (relabelledFamily A b w p)
    let pick' := exchangedPick (relabelPick pick b w p)
    let κ' := κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))
    let σ' := ((wickRelabel b w).symm σ)⁻¹
    let e := σ.trans b.symm
    ∃ hc' : (diracWickContractionGraph A'.blackVertex A'.whiteVertex σ').reachableSetoid = ⊤,
      let H := diracWickConnectedIncidence root' A'.blackVertex A'.whiteVertex σ' hc'
      let retained (δ : (v : Fin (r+1)) → Fin (f v) → JetMultiIndex) :=
        ∏ l : Fin t, planeDerivFactor P (planeHalf_pos D) (κ (.inl l))
          (dirs (pick (.inr (.inr l))).1 (δ (pick (.inr (.inr l))).1) (pick (.inr (.inr l))).2)
      (∑ δ, retained δ * planeRoutedReadoutTerm D g j A pick root χ ψ
        (fun v => dirs v (δ v)) slot (fun v => U v (δ v)) κ σ) =
        ((σ.sign : ℂ) *
          ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r+1) // v ≠ root} *
            ((((P.sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) * (-1) ^ q))) *
          ∫ k : {i : Fin q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
            let mm := H.routeMomenta a k
            (∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω (e.symm i))
              (referenceWickAngularMomentum (mm i))) *
              ∏ v, ∑ δ : Fin (f v) → JetMultiIndex,
                planeLeafSymbolTerm P (planeHalf_pos D) (U v δ) (dirs v δ)
                  (planeLegMomentum pick' slot σ' mm κ' v) := by
  intro D P χ ψ a A' pick' κ' σ' e
  let F (mm : Fin q → ReferenceSamplingPlane) :=
    (∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω (e.symm i))
      (referenceWickAngularMomentum (mm i))) *
      ∏ v, ∑ δ : Fin (f v) → JetMultiIndex,
        planeLeafSymbolTerm P (planeHalf_pos D) (U v δ) (dirs v δ)
          (planeLegMomentum pick' slot σ' mm κ' v)
  have ha : ∑ v, a v = 0 := (retainedCharge_sum _ _).trans hκ
  obtain ⟨hc', hLoop⟩ := retainedMatching_integral_reverse A b w p σ root root' hc a ha F
  refine ⟨hc', ?_⟩
  intro H retained
  have hm (i) : χ (σ i) = ψ i := by simp [χ, ψ]
  rw [packet9RouteB_planeFieldMatching_sumJets D g j hz A pick root χ ψ slot κ σ hc hm U dirs]
  change _ = _ * ∫ k, F (H.routeMomenta a k)
  rw [hLoop]
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
  let J (k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :=
    let mm := G.routeMomenta a k
    (∏ i, P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ i) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (mm i)))) *
      ∏ v, ∑ δ : Fin (f v) → JetMultiIndex, planeLeafSymbolTerm P (planeHalf_pos D)
        (U v δ) (dirs v δ) (planeLegMomentum pick slot σ mm κ v)
  have hJ (k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
      F (fun i => -G.routeMomenta a k (e.symm i)) = (-1 : ℂ) ^ q * J k := by
    let mm := G.routeMomenta a k
    have hM (v : Fin (r+1)) :
        planeLegMomentum pick' slot σ' (fun i => -mm (e.symm i)) κ' v =
          planeLegMomentum pick slot σ mm κ v :=
      retainedMatching_planeLegMomentum_reverse pick slot b w p σ mm κ v
    have hL (i : Fin q) :
        criticalComplexShells D (nativeStepRatio D g) true j (ω (e.symm i))
          (referenceWickAngularMomentum (-mm (e.symm i))) =
          -P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
            (if χ (σ (e.symm i)) then 1 else -1)
            (P.chartInv (referenceWickAngularMomentum (mm (e.symm i)))) := by
      rw [sampledLine_reverse D₀, hm]
      exact congrArg Neg.neg (vacuumPlaneLine_eq_sampled D₀ (nativeStepRatio D g) j
        (ω (e.symm i)) (referenceWickAngularMomentum (mm (e.symm i)))).symm
    let L (i : Fin q) := P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ i) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (mm i)))
    let V (v : Fin (r+1)) := ∑ δ : Fin (f v) → JetMultiIndex, planeLeafSymbolTerm P (planeHalf_pos D)
      (U v δ) (dirs v δ) (planeLegMomentum pick slot σ mm κ v)
    change (∏ i, criticalComplexShells D _ true j _ (referenceWickAngularMomentum (-mm (e.symm i)))) *
      (∏ v, ∑ δ, planeLeafSymbolTerm P _ (U v δ) (dirs v δ)
        (planeLegMomentum pick' slot σ' (fun i => -mm (e.symm i)) κ' v)) =
      (-1 : ℂ) ^ q * ((∏ i, L i) * ∏ v, V v)
    simp only [hM, hL]
    change (∏ i, -L (e.symm i)) * (∏ v, V v) = _
    rw [e.symm.prod_comp (fun i => -L i)]
    rw [show (fun i => -L i) = (fun i => (-1 : ℂ) * L i) from
        funext fun i => (neg_one_mul (L i)).symm,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hI : (∫ k, F (fun i => -G.routeMomenta a k (e.symm i))) =
      (-1 : ℂ) ^ q * ∫ k, J k := by
    rw [integral_congr_ae (ae_of_all _ hJ), integral_const_mul]
  rw [hI]
  let I := ∫ k, J k
  change (σ.sign : ℂ) * (_ * (_ * I)) = _
  have hsign : (-1 : ℂ) ^ q * (-1) ^ q = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℂ) ^ q * (-1) ^ q) * ((σ.sign : ℂ) * (_ * (_ * I))) := by rw [hsign, one_mul]
    _ = _ := by ring

/-- After an incoming Fourier sum has been expanded into plane receiver leaves, one
choice of those leaves is read by the same reversed sampled loop. This identity
compares plane leaves in two loop coordinate systems. -/
theorem retainedMatching_planeLeaves_eq_sampledLoop
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (root root' : Fin (r+1)) (slot : Fin m → Σ i, Fin (src i))
    (b w σ : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin t)) (ω : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation] (dirs : ∀ v, Fin (f v) → List (Fin 2)) :
    let D := physicalNativeShellChart D₀
    let P := packet7C3Parameters D
    let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
    let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
    let a := retainedCharge (retainedVertex pick slot) κ
    let A' := exchangedFamily (relabelledFamily A b w p)
    let pick' := exchangedPick (relabelPick pick b w p)
    let κ' := κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))
    let σ' := ((wickRelabel b w).symm σ)⁻¹
    let e := σ.trans b.symm
    ∃ hc' : (diracWickContractionGraph A'.blackVertex A'.whiteVertex σ').reachableSetoid = ⊤,
      let H := diracWickConnectedIncidence root' A'.blackVertex A'.whiteVertex σ' hc'
      let retained := ∏ l : Fin t, let k := pick (.inr (.inr l))
        planeDerivFactor P (planeHalf_pos D) (κ (.inl l)) (dirs k.1 k.2)
      retained * planeRoutedReadoutTerm D g j A pick root χ ψ dirs slot U κ σ =
        ((σ.sign : ℂ) *
          ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r+1) // v ≠ root} *
            ((((P.sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) * (-1) ^ q))) *
          ∫ k : {i : Fin q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
            let mm := H.routeMomenta a k
            (∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω (e.symm i))
              (referenceWickAngularMomentum (mm i))) *
              ∏ v, planeLeafSymbolTerm P (planeHalf_pos D) (U v) (dirs v)
                (planeLegMomentum pick' slot σ' mm κ' v) := by
  intro D P χ ψ a A' pick' κ' σ' e
  obtain ⟨hc',h⟩ := retainedMatching_planeJetSum_eq_sampledLoop D₀ g j hz A pick root root' slot
    b w σ p ω hc κ hκ (fun v _ => U v) (fun v _ => dirs v)
  refine ⟨hc',?_⟩
  intro H retained
  let J := (v : Fin (r+1)) → Fin (f v) → JetMultiIndex
  let c : ℂ := Fintype.card J
  have : Nonempty J := ⟨fun _ _ => JetMultiIndex.zero⟩
  have hc₀ : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hCard : (∏ v, (Fintype.card (Fin (f v) → JetMultiIndex) : ℂ)) = c := by
    rw [show c = ((Fintype.card J : ℕ) : ℂ) from rfl, show Fintype.card J =
      ∏ v, Fintype.card (Fin (f v) → JetMultiIndex) from Fintype.card_pi, Nat.cast_prod]
  let X := {i : Fin q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane
  let W (k : X) := ∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω (e.symm i))
    (referenceWickAngularMomentum (H.routeMomenta a k i))
  let R (k : X) := ∏ v, planeLeafSymbolTerm P (planeHalf_pos D) (U v) (dirs v)
    (planeLegMomentum pick' slot σ' (H.routeMomenta a k) κ' v)
  let C : ℂ := (σ.sign : ℂ) *
    ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r+1) // v ≠ root} *
      ((((P.sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) * (-1) ^ q))
  let L : ℂ := retained * planeRoutedReadoutTerm D g j A pick root χ ψ dirs slot U κ σ
  dsimp only at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib, hCard] at h
  change c * L = C * ∫ k : X, W k * (c * R k) at h
  have hInt : (∫ k : X, W k * (c * R k)) = c * ∫ k : X, W k * R k := by
    simp only [mul_left_comm (W _) c, integral_const_mul]
  rw [hInt, mul_left_comm C c] at h
  change L = C * ∫ k : X, W k * R k
  apply mul_left_cancel₀ hc₀
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
