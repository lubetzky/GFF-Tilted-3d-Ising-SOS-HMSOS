-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLatticeTestedAllocationFourier
public import TiltedIsing.Impl.RG.RouteBReferenceTestedAllocationNormalization
public import TiltedIsing.Impl.RG.RouteBReferenceFixedVacuumCut
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import all TiltedIsing.Impl.RG.RouteBReferenceShapeFibre

/-! # Neutral Fourier regrouping of the original tested BBF fibre -/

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
  (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g k ≠ 0)
  (j : ℕ) {r n : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin (n+1) → Fin (r+1))
  {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
  (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
  (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)

local notation "D" => physicalNativeShellChart D₀
local notation "G" => sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
local notation "baseLegs" => (fun i (l : Fin (d.degree i + 2)) => ((false, d.color i l), JetMultiIndex.zero))

variable (hLine : ∀ x y : JetLeg, Summable (fun t : Pt =>
  ‖(sourceRGShellPairing (physicalNativeShellChart D₀)
    (criticalComplexShells (physicalNativeShellChart D₀)
      (nativeStepRatio (physicalNativeShellChart D₀) g) true j)).value (x,t) (y,0)‖))

include hV hRatio ha hSmall hLine

/-- The signed lattice BBF fibre, at fixed arity and complete
source allocation, is the neutral Fourier integral on the relabelled
cut. Both the original source-colour order and the local source
factorials are retained. -/
theorem packet9RouteB_testedBBFFibre_eq_rootedFourier_of_childMass :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D₀ g { Z with source := -Z.source }).toPrimitive
    let I := Σ e : Fin (n+1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let root (u : I) : Σ t : ℕ, SourceRGVacuumColorDatum (t+1) × (Fin (n+1) → Fin (t+1)) :=
      ⟨u.2.1,u.2.2.1,u.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
    let test (e : Fin (n+1) → CoefficientRgEdge) := ∏ l, packet9LatticeProfiles a k l (e l)
    let row (u : I) := ((n+1).factorial : ℂ) * 1 * (-1 : ℂ)^(n+1) * test u.1 *
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn u.1) u.2
    let s := packet9RouteBScalarShapeOfWords d.even (fun i => by omega) baseLegs owner
      (by exact packet9RouteBVacuumLegs_balanced d baseLegs (fun _ _ => rfl))
    (∀ e : Fin (n+1) → CoefficientRgEdge, Summable (fun u => ‖bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e) u‖)) →
    Summable (fun u => ‖row u‖) →
    ∃ b₀ w₀ : Equiv.Perm (Fin s.q),
      let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b₀ w₀ (Equiv.refl _)
      ∀ (pivot : (v : Fin (r+1)) → Fin (A.words v).length),
      let Child v := Item5ChildAllocation (L := JetLeg) A pivot owner v
      let child (v : Fin (r+1)) (y : Child v) :=
        Q.sourcePrepared j ((item5AllocationSlots owner v).map y.2) (A.words v).length
          (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
      (∀ v, Summable (fun y => ‖child v y‖)) →
      let X := ((v : Fin (r+1)) → Child v) × {x : Fin (r+1) → Pt // x (owner 0) = 0}
      let rel (σ : Equiv.Perm (Fin s.q)) (x : X) :=
        let z (l : Fin (s.q+s.q)) :=
          let t := (x.1 (A.owner l)).1.val (A.wordSlot l)
          (t.1,t.2 + x.2.val (A.owner l))
        (∏ v, child v (x.1 v)) * gaussianMomentCoefficient (jetKernelOneStepCovariance (G).value z) σ
      let e (x : X) := ((item5PinnedBranchEquiv A pivot owner 0).symm x).2.val
      let geom (x : X) := fun l => (item5BranchSourceOffsets x.1 l).2
      let J (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) :=
        packet9TransportedSourceR (fun r _ => if r = col l then 1 else 0) (a l) k true
      let F (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) := (𝓕⁻ (J col l) : 𝓢(ReferenceSamplingPlane, ℂ))
      let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ l, p l) p
      (∑' u : {u // root u = ⟨r,d,owner⟩}, row u.val) =
        (((-1 : ℂ)^(n+1) * (((r+1).factorial : ℂ)⁻¹ * ∏ v, ((s.sources v).factorial : ℂ))) *
          (jetKernelOneStepDatumNormalization d.family * A.wickSign)) *
          ∑ col : Fin (n+1) → Fin 3, ∫ p : Fin n → ReferenceSamplingPlane,
            (∏ l, F col l (η p l)) * ∑ σ : Equiv.Perm (Fin s.q),
              if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
              then ∑' x : {x : X // geom x = col}, rel σ x.val *
                ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l)
                  ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e x.val l).1)))
              else 0 := by
  classical
  intro Z Q I root test row s hWord hRow
  have hd : packet9RouteBVacuumDatum s = d :=
    packet9RouteBVacuumDatum_of_words d owner baseLegs (fun _ _ => rfl)
  have hOwn : (fun l => (s.sourceSlots l).1) = owner :=
    funext fun l => Fin.ext (packet9RouteBScalarShapeOfWords_sourceVertex _ _ _ _ _ l)
  have hPair : Q.paired j = G := by
    dsimp only [Q]
    rw [packet9RouteBReferenceAllOrderRun_negatedContacts D₀ b g c V hfin]
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell D₀ b g (-c) V hfin j (hRatio j)).1
  have hNorm := packet9RouteB_testedAllocation_fibre_normalized (Q.paired j) (Q.sourcePrepared j)
    d owner (fun e => (-1 : ℂ)^(n+1) * test e) hWord
    (by simpa only [row, mul_one, mul_assoc] using hRow)
  obtain ⟨b₀,w₀,hFourier⟩ := vacuumTestedAllocation_eq_rootedColourIntegrals_of_childMass
    D₀ b g c V hfin hV hRatio j s ha k hSmall hLine
  simp only [hd, hOwn] at hFourier
  refine ⟨b₀,w₀,?_⟩
  intro A pivot Child child hChild X rel e geom J F η
  have hRead := hFourier pivot hChild
  rw [show (∑' u : {u // root u = ⟨r,d,owner⟩}, row u.val) = _ from
    by simpa only [row, mul_one, mul_assoc] using hNorm]
  let K (e : Fin (n+1) → CoefficientRgEdge) (v : Fin (r+1)) :=
    Q.sourcePrepared j (subword (List.ofFn e) (owner ∘ Fin.cast List.length_ofFn) v)
  have hSign :
      (∑' e, (-1 : ℂ)^(n+1) * (test e * sourceRGVacuumContraction (Q.paired j) (r+1) d (K e))) =
        (-1 : ℂ)^(n+1) * (∑' e, test e * sourceRGVacuumContraction G (r+1) d (K e)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro e
    change (-1 : ℂ)^(n+1) *
      (test e * sourceRGVacuumContraction (p := (D).shell.p) (Q.paired j) (r+1) d (K e)) = _
    rw [hPair]
  let Fourier : ℂ :=
          ∑ col : Fin (n+1) → Fin 3, ∫ p : Fin n → ReferenceSamplingPlane,
            (∏ l, F col l (η p l)) * ∑ σ : Equiv.Perm (Fin s.q),
              if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
              then ∑' x : {x : X // geom x = col}, rel σ x.val *
                ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l)
                  ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e x.val l).1)))
              else 0
  have hRead' : (∑' u : Fin (n+1) → CoefficientRgEdge,
      test u * sourceRGVacuumContraction G (r+1) d (K u)) =
        (jetKernelOneStepDatumNormalization (packet9RouteBVacuumDatum s).family * A.wickSign) * Fourier := hRead
  rw [hd] at hRead'
  rw [hSign, hRead']
  let C := ∏ v : Fin (r+1), ((s.sources v).factorial : ℂ)
  let N := jetKernelOneStepDatumNormalization d.family * A.wickSign
  change (((r+1).factorial : ℂ)⁻¹ * (C * ((-1 : ℂ)^(n+1) * (N * Fourier)))) =
    (((-1 : ℂ)^(n+1) * (((r+1).factorial : ℂ)⁻¹ * C)) * N) * Fourier
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
