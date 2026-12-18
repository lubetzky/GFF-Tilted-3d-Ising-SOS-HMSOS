-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarWindowContactPatch
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart

/-! # The same retained planar labels for both copies of a ball

The physical label images use the connected ball pattern of the anchored
lift. Their description uses the planar triangle ball, the window faces,
and the common reference faces through the triangles of the ball.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem chartBallSigma_quotient_injective
    {n a b : ℕ+} (Mp : PeriodicHoneycombMatching (diagonalLattice n a b)) (p : HexCoord)
    (R : ℤ) (hN : 2 * R + 4 ≤ ((n : ℕ) : ℤ)) :
    Set.InjOn (quotientHex (diagonalLattice n a b)) (ballSigma Mp p R) := by
  intro v hv w hw he
  obtain ⟨hd, hc⟩ := (quotientHex_eq_iff _ _ _).mp he
  apply Prod.ext _ hc
  by_contra hne
  have ht := diagonalLattice_hexL1_shortest n a b _ hd (sub_ne_zero.mpr hne)
  have hh := hexL1_triangle v.1 p w.1
  rw [hexL1_comm p w.1] at hh
  have hdist : hexL1 (v.1 - w.1) 0 = hexL1 v.1 w.1 := by
    simp [hexL1]
  rw [hdist] at ht
  linarith [ballSigma_hexL1_le Mp p R hv, ballSigma_hexL1_le Mp p R hw]

/-- The actual ball labels transport to the cutoff on the covering-plane
triangles and their reference faces. The ball pattern embeds under the
same smallness used for the anchored label lift. -/
theorem interfaceRetainedPlanarLabels_eq_of_ball
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n a b) (hM : M ∈ gammaCompatible n a b)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (o : DiagonalPoint) (r : ℝ) (hs : 6 * (r + 4) < (n : ℝ)) :
    let p := (⌊o.1⌋, ⌊o.2⌋)
    let R : ℤ := ⌈3 * r⌉ + 4
    let Mp := honeycombTorusMatchingEquiv n a b hn M
    let P := ballPattern Mp p R
    let Z := {v | ∀ t ∈ triangleRegion v, periodDistance true t o < r}
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
      ∀ t ∈ triangleRegion v, periodDistance true t o < r}
    ∀ (hR : 0 ≤ R) (hN : 2 * R + 4 ≤ ((n : ℕ) : ℤ))
      (height : ℤ) (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
      (hFA : F ⊆ A)
      (hAi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A)
      (hcover : ∀ q ∈ orientedReferenceFaces φ.1,
        (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty → q ∈ A),
    let root := ballRoot Mp p R hR
    let ht := ballPattern_componentStabilizer_eq_bot Mp p R _ hR hN (diagonalLattice_hexL1_shortest n a b)
    let keep := interfacePerturbedRetainClosedContactInWindow U hn M hM φ T
    ∀ hkeep : ∀ x, keep x → interfaceKeepOver U hn M P root x,
    Set.range (fun x : {x // keep x} =>
        (U.planarLabelLift n a b hn M P (ballPattern_support_connected Mp p R hR)
          (ballPattern_containedIn Mp p R) root height ht ⟨x.1, hkeep x.1 x.2⟩).1) =
      {y | U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A F y} := by
  intro p R Mp P Z T F hR hN height A hA hFA hAi hcover root ht keep hkeep
  have hc : P.liftComponent root = ballSigma Mp p R :=
    ballPattern_liftComponent_eq Mp p R _ hR hN (diagonalLattice_hexL1_shortest n a b)
  have hZ : Z ⊆ P.liftComponent root := by
    rw [hc]
    intro v hv
    apply ballCore_subset_sigma Mp p R
    have h := interfaceBallTriangle_hexL1_lt o r v _ (triangleCenter_mem_region v)
      (hv _ (triangleCenter_mem_region v))
    have hl : (hexL1 v.1 p : ℝ) ≤ ((R : ℤ) : ℝ) := by
      change _ ≤ ((⌈3 * r⌉ + 4 : ℤ) : ℝ)
      push_cast
      linarith [Int.le_ceil (3 * r)]
    exact_mod_cast hl
  have hinj : Set.InjOn (quotientHex (diagonalLattice n a b)) (P.liftComponent root) :=
    hc.symm ▸ chartBallSigma_quotient_injective Mp p R hN
  exact interfaceRetainedPlanarLabels_eq_of_patch U hn M hM P (ballPattern_support_connected Mp p R hR)
    (ballPattern_containedIn Mp p R) root height ht φ hφ T Z
    (interfaceTriangleBall_eq_planar_image n a b o r hs) hZ hinj A F hA hFA hAi
    (interfaceWindowFaces_eq_planar_image φ hφ o r hs) hcover hkeep

end
end TiltedIsing.Impl.Interface
