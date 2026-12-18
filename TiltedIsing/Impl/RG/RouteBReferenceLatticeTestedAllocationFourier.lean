-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumCutTestedMatching
public import TiltedIsing.Impl.RG.RouteBReferenceRootedMatchingFourier
import TiltedIsing.Impl.RG.RouteBReferenceRelativeFourierIntegrable

/-! # Rooted Fourier regrouping of the tested lattice allocation -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3

variable (D₀ : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
  (V : RouteBReferenceOrders)
  (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
    (packet7C3Parameters (physicalNativeShellChart D₀)).discriminant)^r •
    V f n hf χ α r).variation Set.univ) ≠ ⊤)
  (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
    (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
    ∀ n, V f m hf χ α n = 0)
  (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g j ≠ 0)
  (j : ℕ) {n : ℕ} (s : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
  {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
  (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
  (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)

local notation "D" => physicalNativeShellChart D₀
local notation "Σshell" => criticalComplexShells D (nativeStepRatio D g) true j
local notation "G" => sourceRGShellPairing D Σshell
local notation "allocate" => (fun l : Fin (n+1) => Sigma.fst (s.sourceSlots l))
local notation "run" => packet9RouteBReferenceAllOrderTaylorRun D₀ b g c V hfin

variable (hLine : ∀ x y : JetLeg, Summable (fun t : Pt =>
  ‖(sourceRGShellPairing (physicalNativeShellChart D₀)
    (criticalComplexShells (physicalNativeShellChart D₀)
      (nativeStepRatio (physicalNativeShellChart D₀) g) true j)).value (x,t) (y,0)‖))

include hV hRatio ha hSmall hLine

/-- The tested lattice allocation has a finite connected-matching
readout. Within each matching, grouping the placements by their
ordered source colours gives the neutral profile integrals. -/
theorem vacuumTestedAllocation_eq_rootedColourIntegrals_of_childMass :
    let U := (routeBRestoreInitialOrdinaryQuartic D₀ g { run with source := - (run).source }).toPrimitive.sourcePrepared j
    let d := packet9RouteBVacuumDatum s
    let test (e : Fin (n+1) → CoefficientRgEdge) := ∏ l, packet9LatticeProfiles a k l (e l)
    ∃ b₀ w₀ : Equiv.Perm (Fin s.q),
      let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b₀ w₀ (Equiv.refl _)
      ∀ (pivot : (v : Fin (s.r+1)) → Fin (A.words v).length),
      let Child v := Item5ChildAllocation (L := JetLeg) A pivot allocate v
      let child (v : Fin (s.r+1)) (y : Child v) :=
        U ((item5AllocationSlots allocate v).map y.2) (A.words v).length
          (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
      (∀ v, Summable (fun y => ‖child v y‖)) →
      let I := ((v : Fin (s.r+1)) → Child v) × {x : Fin (s.r+1) → Pt // x (allocate 0) = 0}
      let rel (σ : Equiv.Perm (Fin s.q)) (y : I) :=
        let z (l : Fin (s.q+s.q)) :=
          let t := (y.1 (A.owner l)).1.val (A.wordSlot l)
          (t.1,t.2 + y.2.val (A.owner l))
        (∏ v, child v (y.1 v)) * gaussianMomentCoefficient (jetKernelOneStepCovariance (G).value z) σ
      let e (y : I) := ((item5PinnedBranchEquiv A pivot allocate 0).symm y).2.val
      let colour (y : I) := fun l => (item5BranchSourceOffsets y.1 l).2
      let J (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) :=
        packet9TransportedSourceR (fun r _ => if r = col l then 1 else 0) (a l) k true
      let F (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) := (𝓕⁻ (J col l) : 𝓢(ReferenceSamplingPlane, ℂ))
      let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ l, p l) p
      (∑' e : Fin (n+1) → CoefficientRgEdge, test e * sourceRGVacuumContraction G (s.r+1) d
        (fun v => U (subword (List.ofFn e) (allocate ∘ Fin.cast List.length_ofFn) v))) =
        (jetKernelOneStepDatumNormalization d.family * A.wickSign) *
          ∑ col : Fin (n+1) → Fin 3, ∫ p : Fin n → ReferenceSamplingPlane,
            (∏ l, F col l (η p l)) * ∑ σ : Equiv.Perm (Fin s.q),
              if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
              then ∑' y : {y : I // colour y = col}, rel σ y.val *
                ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l)
                  ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y.val l).1)))
              else 0 := by
  classical
  intro U d test
  obtain ⟨b₀,w₀,hCut⟩ := vacuumContraction_tested_eq_connectedMatchings_of_summable D Σshell s
  refine ⟨b₀,w₀,?_⟩
  intro A pivot Child child hChild I rel e colour J F η
  let K (e : Fin (n+1) → CoefficientRgEdge) (v : Fin (s.r+1)) :=
    U (subword (List.ofFn e) (allocate ∘ Fin.cast List.length_ofFn) v)
  have hMatching (σ : Equiv.Perm (Fin s.q))
      (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤) :=
    packet9RouteB_absoluteMatching_eq_colourIntegrals D₀ b g c V hfin hV hRatio j G A
      pivot allocate σ hc hLine ha k hSmall hChild
  rw [hCut test K (fun σ hc => (hMatching σ hc).1)]
  congr 1
  let connected (σ : Equiv.Perm (Fin s.q)) :=
    (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  let read (σ : Equiv.Perm (Fin s.q)) (col : Fin (n+1) → Fin 3) (p : Fin n → ReferenceSamplingPlane) :=
    ∑' y : {y : I // colour y = col}, rel σ y.val *
      ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l)
        ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y.val l).1)))
  let W (col : Fin (n+1) → Fin 3) (p : Fin n → ReferenceSamplingPlane) :=
    ∏ l, F col l (η p l)
  let integrand (σ : Equiv.Perm (Fin s.q)) (col : Fin (n+1) → Fin 3) (p : Fin n → ReferenceSamplingPlane) :=
    W col p * (if connected σ then read σ col p else 0)
  have hInt (σ : Equiv.Perm (Fin s.q)) (col : Fin (n+1) → Fin 3) : Integrable (integrand σ col) := by
    by_cases hc : connected σ
    · have hConn : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := hc
      have hRel : Summable (fun y : I => ‖rel σ y‖) := (hMatching σ hConn).2.1
      have hs : Summable (fun y : {y : I // colour y = col} => ‖rel σ y.val‖) :=
        hRel.comp_injective Subtype.val_injective
      simpa only [integrand, ite_eq_left hc] using
        packet9RouteB_relativeFourier_integrable (F col)
          (fun (y : {y : I // colour y = col}) l =>
            (finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y.val l).1))
          (fun y => rel σ y.val) hs
    · simpa only [integrand, ite_eq_right hc, mul_zero, Pi.zero_def] using
        (integrable_zero (Fin n → ReferenceSamplingPlane) ℂ volume)
  calc
    _ = ∑ σ, ∑ col, ∫ p, integrand σ col p := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hc : connected σ
      · have hc' : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := hc
        have h := (hMatching σ hc').2.2
        dsimp only [A] at hc'
        simpa only [integrand, ite_eq_left hc, ite_eq_left hc'] using h
      · have hc' : ¬ (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := hc
        dsimp only [A] at hc'
        simp only [integrand, ite_eq_right hc, ite_eq_right hc', mul_zero, integral_zero, Finset.sum_const_zero]
    _ = ∑ col, ∑ σ, ∫ p, integrand σ col p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro col _
      rw [← integral_finsetSum _ (fun σ _ => hInt σ col)]
      apply integral_congr_ae
      filter_upwards with p
      exact (Finset.mul_sum ..).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
