-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartWeightedCopy
public import TiltedIsing.Impl.Interface.InterfacePlanarWindowContactBallPatch

/-! # Physical ball weights on the common planar history carrier -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

/-- The ball window's physical weight is the planar weight with the
intrinsic label cutoff. The equivalence retains the copy identity used
to identify its canonical geometric groups. -/
theorem interfaceWindowWeightedPatternCopyEquiv_of_ball
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β)
    {n a b : ℕ+} (hn₃ : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n a b)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (o : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (L B : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω) (hω : ∀ j, B j - L j ≤ ω)
    (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (D : ℤ) (hsmall : 2 * (D + (⌈3 * r⌉ + 4) + 3) < ((n : ℕ) : ℤ))
    (hs : 6 * (r + 4) < (n : ℝ))
    (hN : 2 * (⌈3 * r⌉ + 4) + 4 ≤ ((n : ℕ) : ℤ)) :
    let φ := interfaceReferenceSurface M
    let hφ := sosPhysicalImageReference_monotone M
    let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω hn
    let Z := {v | ∀ t ∈ triangleRegion v, periodDistance true t o < r}
    let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let W := interfacePerturbedWindowFaces φ T
    let enlarge := interfaceWitnessEnlargement U β M
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    ∀ (hD : ∀ x ∈ ch.W, hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) ≤ D)
      (hbox : ∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L B)
      (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1) (hFA : F ⊆ A)
      (hAi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A)
      (hcoverA : ∀ q ∈ orientedReferenceFaces φ.1,
        (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty → q ∈ A),
    let keepPlane := fun y => U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A F y
    ∃ e : InterfacePerturbedWindowHistories enlarge W ≃
      {H : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) F //
        H.1 ∈ InterfacePlanarWindowClass ch enlarge W},
      (∀ X, ∃ hH : (e X).1.1.ConfinedTo ch.W,
        (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
          interfaceCopyHistory ch (e X).1.1 hH.1 hH.2) ∧
      ∀ X, interfacePerturbedPlanarHistoryWeight U β keepPlane (e X).1.1 =
        interfacePerturbedWindowWeight U β hn₃ M.1 M.2 keep enlarge W X := by
  intro φ hφ ch Z F T W enlarge keep hD hbox A hA hFA hAi hcoverA keepPlane
  let p : HexCoord := (⌊o.1⌋, ⌊o.2⌋)
  let R : ℤ := ⌈3 * r⌉ + 4
  let Mp := honeycombTorusMatchingEquiv n a b hn₃ M.1
  let P := ballPattern Mp p R
  have hR : 0 ≤ R := by
    dsimp [R]
    have := Int.ceil_nonneg (show (0 : ℝ) ≤ 3 * r by positivity)
    omega
  let root := ballRoot Mp p R hR
  have hL := diagonalLattice_hexL1_shortest n a b
  have ht := ballPattern_componentStabilizer_eq_bot Mp p R _ hR hN hL
  have hkeep : ∀ x, keep x → interfaceKeepOver U hn₃ M.1 P root x :=
    fun x hx => interfaceKeepOver_of_ballPattern U hn₃ M.1 M.2 φ hφ T p R hR hN
      (fun y hy => interfaceBallTriangle_lift n a b o r y hy) x hx
  have hkeepEq := interfaceRetainedPlanarLabels_eq_of_ball U hn₃ M.1 M.2 φ hφ o r hs
    hR hN 0 A hA hFA hAi hcoverA hkeep
  have hW : (W : Set (InterfaceFaceOf n a b)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F :=
    interfaceWindowFaces_eq_planar_image φ hφ o r hs
  have hWbox (q : InterfaceFaceOf n a b) (hq : q ∈ W) :
      ∃ f ∈ orientedReferenceFaces φ.1, f.1.1 ∈ planarHistory_cubeBox L B ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) f = q := by
    obtain ⟨f, hf, he⟩ := hW ▸ (show q ∈ (W : Set _) from hq)
    exact ⟨f, hf.1, hbox f hf, he⟩
  let Kb := D + R + 1
  have hKb : 2 * (Kb + 2) < ((n : ℕ) : ℤ) := by
    dsimp [Kb, R]
    omega
  have hdiam (v : HexVertex) (hv : v ∈ P.liftComponent root) (x : Cube) (hx : x ∈ ch.W) :
      |v.1.1 - (diagProj x).1| ≤ Kb ∧ |v.1.2 - (diagProj x).2| ≤ Kb := by
    have hvc := ballPattern_liftComponent_eq Mp p R _ hR hN hL ▸ hv
    have h := hexL1_triangle v.1 p (diagProj x)
    rw [hexL1_comm p (diagProj x)] at h
    have hbound := ballSigma_hexL1_le Mp p R hvc
    have hbx := hD x hx
    unfold hexL1 at h hbound hbx
    dsimp only [Kb, p] at *
    have h1 := abs_nonneg (v.1.1 - (diagProj x).1)
    have h2 := abs_nonneg (v.1.2 - (diagProj x).2)
    constructor <;> omega
  obtain ⟨e, hcopy, hweight⟩ := interfaceWindowWeightedCopyEquiv_of_box U β hβ hn₃ M.1 M.2
    P (ballPattern_support_connected Mp p R hR) (ballPattern_containedIn Mp p R) root 0 ht
    keep hkeep (fun _ => True) c hc hc1 ha hb L B ω hω0 hω hn enlarge
    (interfaceWitnessEnlargement_cover U β M) W hWbox Kb hKb hdiam
  have hbox' (q : OrientedReferenceFace) (hq : q ∈ F) :
      q.1.1 ∈ planarHistory_cubeBox (interfaceBoxLower L ω) (interfaceBoxUpper B ω) := by
    have hp := (planarHistory_mem_cubeBox L B q.1.1).mp (hbox q hq)
    apply (planarHistory_mem_cubeBox _ _ q.1.1).mpr
    intro j
    fin_cases j
    · change interfaceBoxLower L ω 0 ≤ cubeCoord q.1.1 0 ∧ cubeCoord q.1.1 0 ≤ interfaceBoxUpper B ω 0
      simpa only [interfaceBoxLower_zero, interfaceBoxUpper_zero] using hp 0
    · change interfaceBoxLower L ω 1 ≤ cubeCoord q.1.1 1 ∧ cubeCoord q.1.1 1 ≤ interfaceBoxUpper B ω 1
      simpa only [interfaceBoxLower_one, interfaceBoxUpper_one] using hp 1
    · change interfaceBoxLower L ω 2 ≤ cubeCoord q.1.1 2 ∧ cubeCoord q.1.1 2 ≤ interfaceBoxUpper B ω 2
      rw [interfaceBoxLower_two, interfaceBoxUpper_two]
      obtain ⟨hl, hu⟩ := hp 2
      omega
  obtain ⟨E, hE⟩ := interfaceWindowPatternEquiv_of_box c hc hc1 ha hb
    (interfaceBoxLower L ω) (interfaceBoxUpper B ω) (((3 * ω + 2 : ℤ)) : ℝ)
    (interfaceEnlargedBox_width L B ω hω0 hω) (interfaceEnlargedBox_small c n ω hω0 hn)
    enlarge W F hbox' hW.subset e
  refine ⟨E, ?_, ?_⟩
  · intro X
    let copy (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) :=
      ∃ hH : H.ConfinedTo ch.W, (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
        interfaceCopyHistory ch H hH.1 hH.2
    exact (congrArg copy (hE X)).mpr (hcopy X)
  · intro X
    have hlabels : (fun y => y ∈ Set.range (fun x : {x // keep x} =>
        (U.planarLabelLift n a b hn₃ M.1 P (ballPattern_support_connected Mp p R hR)
          (ballPattern_containedIn Mp p R) root 0 ht ⟨x.1, hkeep x.1 x.2⟩).1)) = keepPlane :=
      hkeepEq
    exact (congrArg (interfacePerturbedPlanarHistoryWeight U β keepPlane) (hE X)).trans
      (hlabels ▸ hweight X)

end
end TiltedIsing.Impl.Interface
