-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarWindowContactClosure
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBallWindow
import TiltedIsing.Impl.Interface.ReferenceOrbitIncidence

/-! # Contact-label retention on the literal lifted window

Recover the unique physical reference face through each projected carrier
triangle, then use the embedded window to test its planar representative.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The label test on a common chart checks the planar reference faces
that meet the projection of the carrier. -/
def InterfacePlanarContactRetained {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (A F : Set OrientedReferenceFace) (y : U.family.Label none) : Prop :=
  ∀ q ∈ A, (↑(projectedPlaquetteTriangles q.1) ∩ U.projectedCarrier none y).Nonempty → q ∈ F

/-- Pull the actual closed-contact cutoff back to a literal planar
reference patch. The patch contains the window and each lozenge meeting
the projected planar carrier. -/
theorem interfaceRetainClosedContact_iff_of_planar_patch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n a b) (hM : M ∈ gammaCompatible n a b)
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (height : ℤ) (ht : P.componentStabilizer root = ⊥)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (T : Finset (QuotientHexVertex (diagonalLattice n a b)))
    (A F : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1) (hF : F ⊆ A)
    (hAi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A)
    (hW : (interfacePerturbedWindowFaces φ T : Set (InterfaceFaceOf n a b)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (x : {x // interfaceKeepOver U hn M P root x}) :
    let y := (U.planarLabelLift n a b hn M P hconn hMP root height ht x).1
    (∀ q ∈ orientedReferenceFaces φ.1,
      (↑(projectedPlaquetteTriangles q.1) ∩ U.projectedCarrier none y).Nonempty → q ∈ A) →
    (interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x.1 ↔
      InterfacePlanarContactRetained U A F y) := by
  intro y hcover
  have hc := interfaceRetainClosedContact_iff_of_planar_label U hn M hM P hconn hMP root height ht φ T x
  dsimp only at hc
  rw [hc]
  let qface := quotientOrientedFace (tiltedTorusQuotientCarrier n a b)
  let π := quotientHex (diagonalLattice n a b)
  have memWindow (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1) :
      qface q ∈ interfacePerturbedWindowFaces φ T ↔
        interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) (qface q).1 ⊆ T := by
    have hq' : qface q ∈ interfacePositiveBudgetReferencePatch n a b φ := by
      rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe]
      exact ⟨q, hq, rfl⟩
    simp only [interfacePerturbedWindowFaces, Finset.mem_filter, hq', true_and]
  constructor
  · intro h q hq hmeet
    obtain ⟨v, hvq, hvy⟩ := hmeet
    have htri := quotientHex_mem_interfaceQuotientPlaquetteTriangles
      (n := n) (Θ₁ := a) (Θ₂ := b) q.1 v hvq
    have hw : qface q ∈ interfacePerturbedWindowFaces φ T :=
      (memWindow q (hA hq)).mpr (h _ ⟨q, hA hq, rfl⟩ ⟨π v, htri, v, hvy, rfl⟩)
    have hw' : qface q ∈ qface '' F := hW ▸ (show qface q ∈ (interfacePerturbedWindowFaces φ T :
      Set (InterfaceFaceOf n a b)) from hw)
    obtain ⟨f, hf, he⟩ := hw'
    exact hAi (hF hf) hq he ▸ hf
  · intro h p hp hmeet
    obtain ⟨v, hvp, w, hwy, he⟩ := hmeet
    obtain ⟨c, j, hc, hc', hw⟩ := interfaceReference_triangle_cover φ hφ w
    let q : OrientedReferenceFace := ((c, j), true)
    have hq : q ∈ orientedReferenceFaces φ.1 := ⟨by
      change φ.1 c ≠ φ.1 (c + TiltedIsing.unitVec j)
      rw [hc, hc']
      decide, hc⟩
    have hwq : w ∈ projectedPlaquetteTriangles q.1 := by
      simpa [q, projectedPlaquetteTriangles] using hw
    have hm : (↑(projectedPlaquetteTriangles q.1) ∩ U.projectedCarrier none y).Nonempty :=
      ⟨w, hwq, hwy⟩
    have hFq := h q (hcover q hq hm) hm
    have hwq' : π w ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) (qface q).1 :=
      quotientHex_mem_interfaceQuotientPlaquetteTriangles q.1 w hwq
    have hpq := referenceFaceOrbit_eq_of_incidence φ hφ p (qface q) hp ⟨q, hq, rfl⟩
      v hvp (he ▸ hwq')
    rw [hpq]
    apply (memWindow q hq).mp
    show qface q ∈ (interfacePerturbedWindowFaces φ T : Set (InterfaceFaceOf n a b))
    rw [hW]
    exact ⟨q, hFq, rfl⟩

/-- In an embedded window the image of the physical label cutoff is the
intrinsic planar cutoff. It depends only on the planar triangle window
and the shared reference faces through its triangles. -/
theorem interfaceRetainedPlanarLabels_eq_of_patch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n a b) (hM : M ∈ gammaCompatible n a b)
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (height : ℤ) (ht : P.componentStabilizer root = ⊥)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (T : Finset (QuotientHexVertex (diagonalLattice n a b))) (Z : Set HexVertex)
    (hT : (T : Set _) = quotientHex (diagonalLattice n a b) '' Z)
    (hZ : Z ⊆ P.liftComponent root)
    (hZinj : Set.InjOn (quotientHex (diagonalLattice n a b)) (P.liftComponent root))
    (A F : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1) (hF : F ⊆ A)
    (hAi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A)
    (hW : (interfacePerturbedWindowFaces φ T : Set (InterfaceFaceOf n a b)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (hcover : ∀ q ∈ orientedReferenceFaces φ.1,
      (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty → q ∈ A)
    (hkeep : ∀ x, interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x →
      interfaceKeepOver U hn M P root x) :
    Set.range (fun x : {x // interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x} =>
        (U.planarLabelLift n a b hn M P hconn hMP root height ht ⟨x.1, hkeep x.1 x.2⟩).1) =
      {y | U.projectedCarrier none y ⊆ Z ∧ InterfacePlanarContactRetained U A F y} := by
  let e := U.planarLabelLift n a b hn M P hconn hMP root height ht
  have patch (y : U.family.Label none) (hy : U.projectedCarrier none y ⊆ Z) :
      ∀ q ∈ orientedReferenceFaces φ.1,
        (↑(projectedPlaquetteTriangles q.1) ∩ U.projectedCarrier none y).Nonempty → q ∈ A := by
    intro q hq hm
    obtain ⟨v, hv, hv'⟩ := hm
    exact hcover q hq ⟨v, hv, hy hv'⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let z : {x // interfaceKeepOver U hn M P root x} := ⟨x.1, hkeep x.1 x.2⟩
    have hy : U.projectedCarrier none (e z).1 ⊆ Z := by
      intro v hv
      have hπ : quotientHex (diagonalLattice n a b) v ∈ (T : Set _) := by
        have eq := interfacePlanarLabelLift_projectedCarrier_quotient_eq U hn M P hconn hMP root height ht z
        change quotientHex (diagonalLattice n a b) '' U.projectedCarrier none (e z).1 = _ at eq
        obtain ⟨w, hw, he⟩ := eq ▸
          (Set.mem_image_of_mem (quotientHex (diagonalLattice n a b)) hv)
        rw [← he]
        exact interfaceKeep_carrier_mem_ball U hn M hM φ hφ T x.1 x.2 w hw
      obtain ⟨w, hw, he⟩ := hT ▸ hπ
      have he' := hZinj (hZ hw) ((e z).2 hv) he
      exact he' ▸ hw
    exact ⟨hy, (interfaceRetainClosedContact_iff_of_planar_patch U hn M hM P hconn hMP root height
      ht φ hφ T A F hA hF hAi hW z (patch _ hy)).mp x.2⟩
  · rintro ⟨hy, hcut⟩
    let y' : InterfacePlanarLabelsOverPattern U.family P root := ⟨y, hy.trans hZ⟩
    let x := e.symm y'
    have he : (e x).1 = y := congrArg Subtype.val (e.apply_symm_apply y')
    have hcut' : InterfacePlanarContactRetained U A F (e x).1 := he.symm ▸ hcut
    have hx := (interfaceRetainClosedContact_iff_of_planar_patch U hn M hM P hconn hMP root height
      ht φ hφ T A F hA hF hAi hW x (patch _ (he.symm ▸ hy))).mpr hcut'
    exact ⟨⟨x.1, hx⟩, he⟩

end
end TiltedIsing.Impl.Interface
