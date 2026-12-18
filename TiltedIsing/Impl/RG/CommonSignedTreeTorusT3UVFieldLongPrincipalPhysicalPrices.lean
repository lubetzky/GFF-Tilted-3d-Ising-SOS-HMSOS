-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalOwnerLayout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMass
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget
import Mathlib.Tactic

/-! # Selected-line prices on the literal slotted site covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Matrix Weak51
open scoped ENNReal

local notation "Pt" => ℤ × ℤ
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Use the owner coordinates to bound the slotted site matrix. The
physical section may index the two colours at a coordinate separately. -/
theorem uvPrincipalSectionSelectedLine_inverse_le_of_ownerPositions
    {T : RGTorusShape} (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (ho : ∀ u, (o u : X[T]) = u)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt P.s0.val)
    {ι : Type*} {Cf : FirstStepFamilyConstants} (K : FirstStepFamilyData ι Cf)
    (member : ι) (haExt : a ≤ Cf.externalExponent) (haRow : a ≤ Cf.rowExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (s : Fin d → Pt) (loc : HexVertex → Fin d)
    (hs : ∀ q : X[T], ∀ c : Bool,
      s (loc (o q, c)) = torusFirstStepModeCoordinates (o q))
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖P.y‖ < 1) :
    let fast : Matrix (Fin d) (Fin d) ℂ := fun i j =>
      K.covariance.kernel member (s i-s j)
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt Cf.scale : ℂ) *
          K.externalKernel member (s i-v.val)) i j
    let W : Matrix (Fin m) (Fin d) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt Cf.scale : ℂ)⁻¹ *
          K.externalKernel member (v.val-s k)) j i
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let Mc := vacuumPlanarSpatial_windowCompensator P V ix
    let R := C₀ * (1 + Mc.transpose*C₀)⁻¹
    let site := fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * R a b * W b v)
    ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' v, vacuumTorusSelectedSupportLine T a
        (physicalT3MatchedSiteCovariance y o loc site) root v) ≤
        ENNReal.ofReal (4 * (Cf.rowMass +
          (Fintype.card JetLeg * (Real.sqrt Cf.scale * Cf.externalMass)) *
          (Fintype.card JetLeg * (Ci / P.s0.val)) *
          (Fintype.card JetLeg * ((Real.sqrt Cf.scale)⁻¹ * Cf.externalMass)) *
          (1 - 6 * Fintype.card JetLeg * Ci * ‖P.y‖)⁻¹)) := by
  intro fast B W C₀ Mc R site root
  let e := rgBerezinCoordinateIndex T
  let x (j : Fin (Fintype.card X[T])) := torusFirstStepModeCoordinates (o (e j))
  let l (v : HexVertex) := e.symm (v.1 : X[T])
  have hinj : Function.Injective x := by
    intro i j hij
    apply e.injective
    have ho' := torusFirstStepModeCoordinates.injective hij
    rw [← ho (e i), ← ho (e j), ho']
  have hloc (q : X[T]) (c : Bool) :
      x (l (o q, c)) = torusFirstStepModeCoordinates (o q) := by
    simp only [x, l, ho, Equiv.apply_symm_apply]
  let A : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
    fun i j => K.covariance.kernel member (x i - x j)
  let L : Matrix (Fin (Fintype.card X[T])) (Fin m) ℂ := fun i j =>
    vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun i v => (Real.sqrt Cf.scale : ℂ) * K.externalKernel member (x i - v.val)) i j
  let W' : Matrix (Fin (Fintype.card X[T])) (Fin m) ℂ := fun i j =>
    vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun k v => (Real.sqrt Cf.scale : ℂ)⁻¹ * K.externalKernel member (v.val - x k)) i j
  have hsite := uvPrincipalMatchedSiteCovariance_eq_of_ownerCoordinates y o ix O.shell.p s x
    loc l (fun q c => (hs q c).trans (hloc q c).symm)
    (K.covariance.kernel member)
    (fun z => (Real.sqrt Cf.scale : ℂ) * K.externalKernel member z)
    (fun z => (Real.sqrt Cf.scale : ℂ)⁻¹ * K.externalKernel member z) R
  have hprod (i j : Fin (Fintype.card X[T])) :
      (L * R * W'.transpose) i j = ∑ a, ∑ b, L i a * R a b * W' j b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hEq : physicalT3MatchedSiteCovariance y o loc site =
      physicalT3MatchedSiteCovariance y o l (A + L * R * W'.transpose) := by
    convert hsite using 2 <;> ext i j
    · rfl
    · exact congrArg (A i j + ·) (hprod i j)
  rw [hEq]
  exact uvPrincipalSectionSelectedLine_inverse_le_of_familyEnvelope
    y o ho P O H ha hκ K member haExt haRow ix x hinj l hloc hsmall root

/-- Every retained torus endpoint has its selected owner support in the root ball.
The projected support is lifted through the actual kept planar input. -/
theorem uvSectionEndpoint_patternInBall
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape) (root : HexCoord)
    (patch : Finset HexVertex) (p : UVNativeFieldEndpoint T)
    (hp : p ∈ uvSectionEndpoints D T root patch) :
    UVPatternInBall (uvSectionOwners T root) root (torusFirstTreesInputPattern p) := by
  obtain ⟨P, _, hkeep, hi, hproject⟩ := (Finset.mem_filter.mp hp).2
  cases p with
  | inr e => exact (Finset.notMem_empty e.val e.property).elim
  | inl q =>
    cases P with
    | inr e => simp [TorusFirstTreesPlanarInput.project] at hproject
    | inl Q =>
      have hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset Q : Set HexVertex) := hi
      have he : q = torusFirstTrees_projectPlanarPattern T Q hj := Sum.inl.inj hproject
      intro v hv
      change v ∈ rgTorusPatternSupport q at hv
      rw [he, torusFirstStep_projectedPattern_support_eq T Q hj] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      change momentumNorm (rgIntegerDisplacement (uvSectionOwners T root (↑u.1 : X[T]) - root)) < _
      rw [show uvSectionOwners T root (↑u.1 : X[T]) = u.1 from hkeep.owners_eq u hu]
      exact hkeep.support_inBall u hu

/-- The patch price's adjacency premise holds on the retained histories once
the torus systole exceeds twice the lengths of the three neighbour offsets. -/
theorem uvSectionKeptHistory_chartNeighbors
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    (root : HexCoord) (patch : Finset HexVertex) {k : ℕ}
    (h : UVNativeFieldHistory T k)
    (hh : h ∈ uvFieldLongPrincipalHistories k (uvSectionEndpoints D T root patch))
    (chart : ∀ p : UVNativeFieldEndpoint T, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hsys : ∀ r : Fin 3,
      momentumNorm (rgIntegerDisplacement (honeycombOffset r)) < vacuumTreeSystole T / 2) :
    ∀ i tag (l l' : Fin (chart (h.val.1 i) tag).n) (r : Fin 3),
      (chart (h.val.1 i) tag).selected.white l' =
        (chart (h.val.1 i) tag).selected.black l + honeycombOffset r →
      uvSectionOwners T root ((chart (h.val.1 i) tag).selected.white l' : HexCoord) =
        uvSectionOwners T root ((chart (h.val.1 i) tag).selected.black l : HexCoord) +
          honeycombOffset r := by
  have hh' : ∀ i, h.val.1 i ∈ uvSectionEndpoints D T root patch :=
    (Finset.mem_filter.mp hh).2
  intro i tag l l' r
  exact uvChart_oLift_adj_of_inBall (chart (h.val.1 i) tag) (uvSectionOwners T root)
    (fun q => physicalT3_uvMatchedSiteLift_project T root q) root hsys
    (uvSectionEndpoint_patternInBall D T root patch (h.val.1 i) (hh' i)) l l' r

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
