-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedVacuumMatching
public import TiltedIsing.Impl.RG.RouteBReferencePinnedColourFourier
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeMatchingMass

/-! # Tested Fourier regrouping on an actual lattice vacuum cut -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- A connected lattice matching at a vacuum cut has an absolute tested
sum and a neutral Fourier readout by ordered source colours. The input
mass is taken at each child's own field pivot. -/
theorem packet9RouteB_absoluteMatching_eq_colourIntegrals
    (D₀ : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g j ≠ 0)
    (j : ℕ) {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (n+1) → Fin r)
    (σ : Equiv.Perm (Fin q)) (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖))
    {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ b g c V hfin
    let U := (routeBRestoreInitialOrdinaryQuartic D₀ g { Z with source := -Z.source }).toPrimitive.sourcePrepared j
    let Child (i : Fin r) := Item5ChildAllocation (L := JetLeg) A pivot owner i
    let child (i : Fin r) (z : Child i) :=
      U ((item5AllocationSlots owner i).map z.2) (A.words i).length
        (fun l => (z.1.val l).1) (fun l => (z.1.val l).2)
    (∀ i, Summable (fun z => ‖child i z‖)) →
    let X := (Fin (n+1) → CoefficientRgEdge) × (Fin (q+q) → JetLeg × Pt)
    let row (y : X) :=
      let e := List.ofFn y.1
      (∏ l, packet9LatticeProfiles a k l (y.1 l)) *
        (jetKernelOneStepInputProduct A (fun i => U (subword e (owner ∘ Fin.cast List.length_ofFn) i)
          (A.words i).length) y.2 * gaussianMomentCoefficient (jetKernelOneStepCovariance G.value y.2) σ)
    let I := ((i : Fin r) → Child i) × {x : Fin r → Pt // x (owner 0) = 0}
    let e (y : I) := ((item5PinnedBranchEquiv A pivot owner 0).symm y).2.val
    let col (y : I) (l : Fin (n+1)) := (item5BranchSourceOffsets y.1 l).2
    let place (y : I) (l : Fin (q+q)) :=
      let z := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (z.1,z.2 + y.2.val (A.owner l))
    let rel (y : I) := (∏ i, child i (y.1 i)) *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (place y)) σ
    let J (col : Fin (n+1) → Fin 3) (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = col i then 1 else 0) (a i) k true
    let F (col : Fin (n+1) → Fin 3) (i : Fin (n+1)) := (𝓕⁻ (J col i) : 𝓢(ReferenceSamplingPlane, ℂ))
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    Summable (fun y => ‖row y‖) ∧ Summable (fun y => ‖rel y‖) ∧
      (∑' y, row y) = ∑ c : Fin (n+1) → Fin 3, ∫ p : Fin n → ReferenceSamplingPlane,
        (∏ l, F c l (η p l)) * ∑' y : {y // col y = c}, rel y.val *
          ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l)
            ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y.val l).1))) := by
  intro Z U Child child hChild X row I e col place rel J F η
  let profile (w : Fin (n+1) → CoefficientRgEdge) := ∏ l, packet9LatticeProfiles a k l (w l)
  let pin (y : I) (u : Pt) := ((item5PinnedBranchEquiv A pivot owner u).symm y).2.val
  have hRel : Summable (fun y : I => ‖rel y‖) :=
    packet9RouteB_relativeMatching_summable_of_childMass G U A pivot owner σ hc hLine hChild
  have hPin := packet9RouteB_pinnedProfile_summable_norm a k pin
    (fun y u => ((item5PinnedBranchEquiv A pivot owner u).symm y).2.property) rel hRel
  have hRoot := packet9RouteB_rootedVacuumMatching_of_summable D₀ b g c V hfin hV hRatio
    j G A pivot owner σ profile
  have hMass : Summable (fun y => ‖row y‖) := hRoot.1.mpr hPin
  refine ⟨hMass, hRel, (hRoot.2 hMass).trans ?_⟩
  exact packet9RouteB_pinnedMatching_tsum_eq_colourIntegrals A pivot owner Prod.fst Prod.snd
    ha k hSmall rel hRel

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
