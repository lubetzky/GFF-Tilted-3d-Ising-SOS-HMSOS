-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimWord
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorIntegral

/-! # Signed decomposition of the finite Taylor-site interaction

The local terms are anchored inside each ordered monomial. On the
retained shell the sum of the two linear maps is the original readout.
The finite-volume local term here is the signed anchored one. Its
comparison with the bulk Taylor coefficients requires a separate
finite-size estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

/-- A jet site with its exterior generator color. -/
structure TaylorTrimLeg (N : ℕ) where
  plus : Bool
  site : TaylorJetSite N

variable {N : ℕ}

namespace TaylorTrimLeg

/-- The sampling grid index of a leg. -/
def point (a : TaylorTrimLeg N) : Fin N × Fin N := a.site.1.1

/-- The derivative index of a leg. -/
def order (a : TaylorTrimLeg N) : TaylorJetOrder := a.site.2

/-- The jet generator carried by a leg. -/
noncomputable def field (a : TaylorTrimLeg N) : Algebra (taylorJetDim N) :=
  taylorJetGenerator N a.plus a.site

/-- Move one leg to the grid point of another, preserving its labels. -/
def anchorAt (b a : TaylorTrimLeg N) : TaylorTrimLeg N :=
  ⟨b.plus, ((a.point, b.site.1.2), b.order)⟩

/-- The unreduced displacement from the anchor to the moved leg. -/
noncomputable def displacement (L : ℝ) (a b : TaylorTrimLeg N) : ℝ × ℝ :=
  samplePoint L N b.point - samplePoint L N a.point

/-- Sign of the period removed when lifting a leg relative to an anchor. -/
noncomputable def liftSign (L : ℝ) (a b : TaylorTrimLeg N) : ℂ :=
  imageSign (nearestTaylorPeriod L (a.displacement L b))

end TaylorTrimLeg

variable (c0 L : ℝ) (k : ℕ)

/-- The moved field at the anchor with its lift sign. -/
noncomputable def taylorTrimAnchorField (a b : TaylorTrimLeg N) : Algebra (taylorJetDim N) :=
  a.liftSign L b • (b.anchorAt a).field

/-- The first sampled Taylor difference with its lift sign. -/
noncomputable def taylorTrimFirstDifference (a b : TaylorTrimLeg N) : Algebra (taylorJetDim N) :=
  a.liftSign L b • firstTaylorJetField c0 L N b.plus b.site.1.2 (taylorTrimCutoff c0 k)
    (samplePoint L N a.point) (nearestTaylorDisplacement L (a.displacement L b))

/-- The second sampled Taylor difference with its lift sign. -/
noncomputable def taylorTrimSecondDifference (a b : TaylorTrimLeg N) : Algebra (taylorJetDim N) :=
  a.liftSign L b • secondTaylorJetField c0 L N b.plus b.site.1.2 (taylorTrimCutoff c0 k)
    (samplePoint L N a.point) (nearestTaylorDisplacement L (a.displacement L b))

/-- The affine slope term at the anchor with its lift sign. -/
noncomputable def taylorTrimSlopeField (a b : TaylorTrimLeg N) : Algebra (taylorJetDim N) :=
  a.liftSign L b • directionalJetOne N b.plus (a.point, b.site.1.2)
    (nearestTaylorDisplacement L (a.displacement L b))

/-- The signed Taylor difference of a first-coordinate jet. -/
noncomputable def taylorTrimDerivativeDifference (a b : TaylorTrimLeg N) (axis : Bool) :
    Algebra (taylorJetDim N) :=
  a.liftSign L b • firstTaylorDerivativeJetField c0 L N b.plus b.site.1.2 axis (taylorTrimCutoff c0 k)
    (samplePoint L N a.point) (nearestTaylorDisplacement L (a.displacement L b))

/-- Split an ordered word into its anchored local contribution and Taylor
remainder. At degree two subtract total derivative orders zero and one.
At degree four subtract the order-zero term. The empty word is scalar. -/
noncomputable def taylorTrimWord :
    List (TaylorTrimLeg N) → Algebra (taylorJetDim N) × Algebra (taylorJetDim N)
  | [] => (1, 0)
  | [a, b] =>
    if a.order = (0, 0) ∧ b.order = (0, 0) then
      (a.field * (taylorTrimAnchorField L a b + taylorTrimSlopeField L a b), a.field * taylorTrimSecondDifference c0 L k a b)
    else if b.order = (0, 0) ∧ (a.order = taylorCoordinateOrder false ∨
        a.order = taylorCoordinateOrder true) then
      (a.field * taylorTrimAnchorField L a b, a.field * taylorTrimFirstDifference c0 L k a b)
    else if a.order = (0, 0) ∧ b.order = taylorCoordinateOrder false then
      (a.field * taylorTrimAnchorField L a b, a.field * taylorTrimDerivativeDifference c0 L k a b false)
    else if a.order = (0, 0) ∧ b.order = taylorCoordinateOrder true then
      (a.field * taylorTrimAnchorField L a b, a.field * taylorTrimDerivativeDifference c0 L k a b true)
    else (0, a.field * b.field)
  | [a, b, d, e] =>
    if b.order = (0, 0) ∧ d.order = (0, 0) ∧ e.order = (0, 0) ∧ a.order = (0, 0) then
      (a.field * taylorTrimAnchorField L a b * taylorTrimAnchorField L a d * taylorTrimAnchorField L a e,
        a.field * taylorTrimFirstDifference c0 L k a b * d.field * e.field +
          a.field * taylorTrimAnchorField L a b * taylorTrimFirstDifference c0 L k a d * e.field +
          a.field * taylorTrimAnchorField L a b * taylorTrimAnchorField L a d * taylorTrimFirstDifference c0 L k a e)
    else (0, a.field * b.field * d.field * e.field)
  | word => (0, (word.map TaylorTrimLeg.field).prod)

variable {L} (hc : 0 < c0) (hL : 0 < L) (hN : 0 < N)
  (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)

include hc hL hN hgrid in
private theorem first_split (a b : TaylorTrimLeg N) (hb : b.order = (0, 0)) :
    retainedTaylorJetReadout c0 L N k b.field =
      retainedTaylorJetReadout c0 L N k (taylorTrimAnchorField L a b + taylorTrimFirstDifference c0 L k a b) := by
  have h := retainedTaylorJetReadout_value_first c0 hL N k hN hc hgrid
    b.plus b.site.1.2 a.point b.point
  rcases b with ⟨plus, ⟨⟨j, w⟩, order⟩⟩
  change order = (0, 0) at hb
  subst order
  simpa only [taylorTrimAnchorField, taylorTrimFirstDifference, TaylorTrimLeg.field, TaylorTrimLeg.anchorAt,
    TaylorTrimLeg.liftSign, TaylorTrimLeg.displacement, TaylorTrimLeg.order, TaylorTrimLeg.point, smul_add] using h

include hc hL hN hgrid in
private theorem second_split (a b : TaylorTrimLeg N) (hb : b.order = (0, 0)) :
    retainedTaylorJetReadout c0 L N k b.field =
      retainedTaylorJetReadout c0 L N k
        (taylorTrimAnchorField L a b + taylorTrimSlopeField L a b + taylorTrimSecondDifference c0 L k a b) := by
  have h := retainedTaylorJetReadout_value_second c0 hL N k hN hc hgrid
    b.plus b.site.1.2 a.point b.point
  rcases b with ⟨plus, ⟨⟨j, w⟩, order⟩⟩
  change order = (0, 0) at hb
  subst order
  simpa only [taylorTrimAnchorField, taylorTrimSlopeField, taylorTrimSecondDifference, TaylorTrimLeg.field, TaylorTrimLeg.anchorAt,
    TaylorTrimLeg.liftSign, TaylorTrimLeg.displacement, TaylorTrimLeg.order, TaylorTrimLeg.point, smul_add] using h

include hc hL hN hgrid in
private theorem derivative_split (a b : TaylorTrimLeg N) (axis : Bool)
    (hb : b.order = taylorCoordinateOrder axis) :
    retainedTaylorJetReadout c0 L N k b.field = retainedTaylorJetReadout c0 L N k
      (taylorTrimAnchorField L a b + taylorTrimDerivativeDifference c0 L k a b axis) := by
  have h := retainedTaylorJetReadout_derivative_first c0 hL N k hN hc hgrid
    b.plus b.site.1.2 axis a.point b.point
  rcases b with ⟨plus, ⟨⟨j, w⟩, order⟩⟩
  change order = taylorCoordinateOrder axis at hb
  subst order
  simpa only [taylorTrimAnchorField, taylorTrimDerivativeDifference, TaylorTrimLeg.field, TaylorTrimLeg.anchorAt,
    TaylorTrimLeg.liftSign, TaylorTrimLeg.displacement, TaylorTrimLeg.order, TaylorTrimLeg.point, smul_add] using h

include hc hL hN hgrid in
private theorem pair_split (a b : TaylorTrimLeg N) :
    let (localPart, rest) := taylorTrimWord c0 L k [a, b]
    retainedTaylorJetReadout c0 L N k (localPart + rest) =
      retainedTaylorJetReadout c0 L N k (a.field * b.field) := by
  simp only [taylorTrimWord]
  split_ifs with h₂ h₁ hₓ hᵧ
  · rw [← mul_add, map_mul, ← second_split c0 k hc hL hN hgrid a b h₂.2, map_mul]
  · rw [← mul_add, map_mul, ← first_split c0 k hc hL hN hgrid a b h₁.1, map_mul]
  · rw [← mul_add, map_mul, ← derivative_split c0 k hc hL hN hgrid a b false hₓ.2, map_mul]
  · rw [← mul_add, map_mul, ← derivative_split c0 k hc hL hN hgrid a b true hᵧ.2, map_mul]
  · rw [zero_add]

include hc hL hN hgrid in
private theorem quartic_split (a b d e : TaylorTrimLeg N) :
    let (localPart, rest) := taylorTrimWord c0 L k [a, b, d, e]
    retainedTaylorJetReadout c0 L N k (localPart + rest) =
      retainedTaylorJetReadout c0 L N k (a.field * b.field * d.field * e.field) := by
  let f := retainedTaylorJetReadout c0 L N k
  simp only [taylorTrimWord]
  split_ifs with h
  · have hdiff (v : TaylorTrimLeg N) (hv : v.order = (0, 0)) :
        f (taylorTrimFirstDifference c0 L k a v) = f v.field - f (taylorTrimAnchorField L a v) := by
      have hv' := first_split c0 k hc hL hN hgrid a v hv
      rw [map_add] at hv'
      dsimp only [f]
      rw [hv']
      abel
    change f (_ + _) = f _
    simp only [map_add, map_mul, hdiff b h.1, hdiff d h.2.1, hdiff e h.2.2.1]
    rw [← orderedQuartic_sub_anchored]
    abel
  · rw [zero_add]

include hc hL hN hgrid in
/-- The signed anchored split of every word has its original retained
readout. This accounts for all homogeneous degrees, including the scalar. -/
theorem retainedTaylorJetReadout_taylorTrimWord (word : List (TaylorTrimLeg N)) :
    let (localPart, rest) := taylorTrimWord c0 L k word
    retainedTaylorJetReadout c0 L N k (localPart + rest) =
      retainedTaylorJetReadout c0 L N k (word.map TaylorTrimLeg.field).prod := by
  cases word with
  | nil => simp [taylorTrimWord]
  | cons a word =>
    cases word with
    | nil => simp [taylorTrimWord]
    | cons b word =>
      cases word with
      | nil => simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          using pair_split c0 k hc hL hN hgrid a b
      | cons d word =>
        cases word with
        | nil => simp [taylorTrimWord]
        | cons e word =>
          cases word with
          | nil => simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              mul_assoc] using quartic_split c0 k hc hL hN hgrid a b d e
          | cons v word => simp [taylorTrimWord]

/-- The exterior basis indexes each word in the order of its generator
indices. Its color and derivative labels are those of the jet sites. -/
noncomputable def taylorTrimBasisWord (S : Finset (Fin (2 * taylorJetDim N))) :
    List (TaylorTrimLeg N) :=
  List.ofFn fun i : Fin S.card =>
    let g := S.orderEmbOfFin rfl i
    ⟨!(genBlack g), (taylorJetEquiv N).symm (genSite g)⟩

/-- The ordered generator word evaluates to its exterior basis element. -/
theorem taylorTrimBasisWord_prod (S : Finset (Fin (2 * taylorJetDim N))) :
    ((taylorTrimBasisWord S).map TaylorTrimLeg.field).prod = monomialBasis (taylorJetDim N) S := by
  rw [SiteCluster.monomialBasis_eq_ιMulti S, ExteriorAlgebra.ιMulti_apply, taylorTrimBasisWord, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  dsimp only [Function.comp_apply, TaylorTrimLeg.field, taylorJetGenerator]
  rw [Equiv.apply_symm_apply]
  congr 1
  cases h : genBlack (S.orderEmbOfFin rfl i) <;> simpa only [h, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false] using fastVector_eq (S.orderEmbOfFin rfl i)

variable (L)

/-- Extend the per-word split linearly, using the actual exterior basis. -/
noncomputable def taylorTrimLinear (localPart : Bool) :
    Algebra (taylorJetDim N) →ₗ[ℂ] Algebra (taylorJetDim N) :=
  (monomialBasis (taylorJetDim N)).constr ℂ fun S =>
    let p := taylorTrimWord c0 L k (taylorTrimBasisWord S)
    if localPart then p.1 else p.2

include hc hL hN hgrid in
/-- Signed Taylor localization of the complete finite jet interaction
commutes with the actual retained-mode readout. -/
theorem retainedTaylorJetReadout_taylorTrimLinear (Y : Algebra (taylorJetDim N)) :
    retainedTaylorJetReadout c0 L N k
        (taylorTrimLinear c0 L k true Y + taylorTrimLinear c0 L k false Y) =
      retainedTaylorJetReadout c0 L N k Y := by
  have h : (retainedTaylorJetReadout c0 L N k).toLinearMap.comp
      (taylorTrimLinear c0 L k true + taylorTrimLinear c0 L k false) =
      (retainedTaylorJetReadout c0 L N k).toLinearMap := by
    apply (monomialBasis (taylorJetDim N)).ext
    intro S
    simp only [LinearMap.comp_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, taylorTrimLinear,
      Module.Basis.constr_basis, ite_true, Bool.false_eq_true, ite_false]
    simpa only [taylorTrimBasisWord_prod] using
      retainedTaylorJetReadout_taylorTrimWord c0 k hc hL hN hgrid (taylorTrimBasisWord S)
  exact LinearMap.congr_fun h Y

end TiltedIsing.Impl.Reference.GMT20Parameters
