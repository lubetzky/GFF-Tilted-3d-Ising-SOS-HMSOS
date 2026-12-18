-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTestedMatchingFixedLabels
public import TiltedIsing.Impl.RG.RouteBReferencePinnedProfileMass

/-! # Source colour decomposition of a rooted tested matching -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Group the tested placements of a rooted matching by the entire
ordered source-colour word and take the neutral profile integral in
each colour fibre. -/
theorem packet9RouteB_pinnedMatching_tsum_eq_colourIntegrals
    {I : Type*} [Countable I] {r N n : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (n+1) → Fin r)
    (children : I → (i : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner i)
    (positions : I → {x : Fin r → Pt // x (owner 0) = 0})
    {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (row : I → ℂ) (hRow : Summable (fun y => ‖row y‖)) :
    let e (y : I) (u : Pt) :=
      ((item5PinnedBranchEquiv A pivot owner u).symm (children y, positions y)).2.val
    let col (y : I) (l : Fin (n+1)) := (item5BranchSourceOffsets (children y) l).2
    let place (x : ℤ × ℤ) := (finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x)
    let J (c : Fin (n+1) → Fin 3) (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    let F (c : Fin (n+1) → Fin 3) (i : Fin (n+1)) := (𝓕⁻ (J c i) : 𝓢(ReferenceSamplingPlane, ℂ))
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    (∑' y : I, row y * (∑' u : Pt, ∏ l, packet9LatticeProfiles a k l (e y u l))) =
      ∑ c : Fin (n+1) → Fin 3, ∫ p : Fin n → ReferenceSamplingPlane, (∏ l, F c l (η p l)) *
        ∑' y : {y // col y = c}, row y.val *
          ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l) (place (e y.val 0 l).1)) := by
  classical
  intro e col place J F η
  let test (y : I) (u : Pt) := ∏ l, packet9LatticeProfiles a k l (e y u l)
  let term (y : I) := row y * ∑' u, test y u
  have hMass := packet9RouteB_pinnedProfile_summable_norm a k e
    (fun y u => ((item5PinnedBranchEquiv A pivot owner u).symm (children y, positions y)).2.property)
    row hRow
  have hTerm : Summable term := by
    have hInner (y : I) :
        HasSum (fun u : Pt => row y * test y u) (∑' u, row y * test y u) := by
      let embed (u : Pt) : I × Pt := (y,u)
      have hEmbed : Function.Injective embed := fun _ _ h => congrArg Prod.snd h
      exact (hMass.of_norm.comp_injective hEmbed).hasSum
    have h := hMass.of_norm.hasSum.prod_fiberwise hInner
    simpa only [term, test, tsum_mul_left] using h.summable
  let E := Equiv.sigmaFiberEquiv col
  change (∑' y, term y) = _
  rw [← E.tsum_eq term]
  have hSigma : Summable (fun x : Σ c, {y // col y = c} => term x.2.val) :=
    hTerm.comp_injective E.injective
  change (∑' x : Σ c, {y // col y = c}, term x.2.val) = _
  rw [hSigma.tsum_sigma, tsum_fintype]
  apply Finset.sum_congr rfl
  intro c _
  exact (packet9RouteB_pinnedRestriction_hasSum_neutralFourier A pivot owner
    (fun y : {y // col y = c} => children y.val) (fun y => positions y.val)
    ha k hSmall c (fun y l => congrFun y.property l)
    (fun y => row y.val) (hRow.comp_injective Subtype.val_injective)).tsum_eq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
