-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeFourier

/-! # Neutral profile integration on the matched child-label fibre -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- A restricted rooted placement can be tested with the neutral
profile integral. In particular, this permits the local label
restrictions of a single connected Wick matching. -/
theorem packet9RouteB_pinnedRestriction_hasSum_neutralFourier
    {I : Type*} [Countable I] {r N n : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (n+1) → Fin r)
    (children : I → (i : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner i)
    (positions : I → {x : Fin r → Pt // x (owner 0) = 0})
    {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (c : Fin (n+1) → Fin 3)
    (hCol : ∀ y l, (item5BranchSourceOffsets (children y) l).2 = c l)
    (row : I → ℂ) (hRow : Summable (fun y => ‖row y‖)) :
    let e (y : I) (u : Pt) :=
      ((item5PinnedBranchEquiv A pivot owner u).symm (children y, positions y)).2.val
    let place (x : ℤ × ℤ) := (finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord x)
    let J (i : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    let F (i : Fin (n+1)) := (𝓕⁻ (J i) : 𝓢(ReferenceSamplingPlane, ℂ))
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    HasSum (fun y : I => row y * (∑' u : Pt, ∏ l, packet9LatticeProfiles a k l (e y u l)))
      (∫ p : Fin n → ReferenceSamplingPlane, (∏ l, F l (η p l)) *
        ∑' y, row y * ∏ l, Complex.exp (referenceLatticeFourierPairing (η p l) (place (e y 0 l).1))) := by
  intro e place J F η
  let d (y : I) (l : Fin (n+1)) := (e y 0 l).1
  let E : Pt ≃ ℤ × ℤ :=
    ⟨selectedPatchFourierCoord, selectedPatchFourierCoord,
      fun x => by cases x; simp [selectedPatchFourierCoord],
      fun x => by cases x; simp [selectedPatchFourierCoord]⟩
  have hPlace (y : I) (u : Pt) (l : Fin (n+1)) : e y u l = (E u + d y l, c l) := by
    unfold d e
    rw [item5PinnedBranchEquiv_symm_source, item5PinnedBranchEquiv_symm_source]
    have hE : E u = selectedPatchFourierCoord u := rfl
    simp only [item5BranchAbsolutePivot, item5TranslateSource, item5SourceAt, hE,
      selectedPatchFourierCoord, hCol y l, zero_sub]
    congr 1
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg] <;> abel
  have hAnchor (y : I) : (∑' u : Pt, ∏ l, packet9LatticeProfiles a k l (e y u l)) =
      ∑' z : ℤ × ℤ, ∏ l, packet9LatticeProfiles a k l (z + d y l, c l) := by
    rw [← E.tsum_eq (fun z : ℤ × ℤ => ∏ l, packet9LatticeProfiles a k l (z + d y l, c l))]
    exact tsum_congr fun u => Finset.prod_congr rfl fun l _ => by rw [hPlace]
  exact (packet9RouteB_latticeProfile_relative_hasSum_neutralFourier ha k hSmall c d row hRow).congr_fun
    (fun y => by rw [hAnchor])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
