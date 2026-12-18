-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import TiltedIsing.Impl.RG.CoefficientRgComplexReferencePositionSymmetry
import Mathlib.Tactic

/-! # Change of variables for the exact routed reference graph -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The full route follows the same change of coordinates as its
charges and independent loop momenta. This fixes the transformation
on both the tree lines and the loop lines of the actual Wick graph. -/
theorem DiracConnectedIncidence.routeMomenta_map
    {V X Y : Type*} [Fintype V] [AddCommGroup X] [AddCommGroup Y]
    {q : ℕ} (G : DiracConnectedIncidence V q) (T : X →+ Y) (a : V → X)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → X) :
    G.routeMomenta (T ∘ a) (T ∘ k) = T ∘ G.routeMomenta a k := by
  symm
  have h (v : V) (hv : v ≠ G.root) :
      (T ∘ a) v + G.momentumDivergence (T ∘ G.routeMomenta a k) v = 0 := by
    rw [G.momentumDivergence_map T, Function.comp_apply, ← map_add,
      G.routeMomenta_conserves a k v hv, map_zero]
  rw [G.eq_routeMomenta_of_conserves (T ∘ a) (T ∘ G.routeMomenta a k) h]
  congr 1
  funext e
  simp only [Function.comp_apply, G.routeMomenta_loop]

/-- The incoming vertex charges follow the physical momentum map if
the Fermi charge of each complete child word vanishes. This also
allows an exchange of flavors that preserves the signed momentum of
each retained occurrence in the rotated coordinates. -/
theorem GaussianOccurrenceFamily.wickCenterCharges_map_of_fermiNeutral
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (p : Fin 2 → ℝ × ℝ)
    (w w' : Fin q → Fin 2) (α α' : Fin n → Fin 4)
    (u u' : Fin n → ℝ × ℝ) (R : ReferenceSamplingPlane →+ ReferenceSamplingPlane)
    (T : (ℝ × ℝ) →+ (ℝ × ℝ))
    (hR : ∀ x, referenceWickAngularMomentum (R x) = T (referenceWickAngularMomentum x))
    (hu : ∀ i, jetLabelSign (α' i) • u' i = T (jetLabelSign (α i) • u i)) :
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let b' := Fin.append (Fin.append (fun e => jetBlackLabel (w' (σ.symm e)))
      (fun e => jetWhiteLabel (w' e))) α'
    (∀ v, jetWordMomentum p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) = 0) →
    (∀ v, jetWordMomentum p (fun i => (b' ((A.words v).get i), JetMultiIndex.zero)) = 0) →
    A.wickCenterCharges σ p w' α' u' = R ∘ A.wickCenterCharges σ p w α u := by
  intro b b' hb hb'
  funext v
  apply referenceWickAngularMomentum_injective
  change referenceWickAngularMomentum (A.wickCenterCharges σ p w' α' u' v) =
    referenceWickAngularMomentum (R (A.wickCenterCharges σ p w α u v))
  rw [hR]
  simp only [GaussianOccurrenceFamily.wickCenterCharges, referenceWickAngularMomentum_center]
  change (jetWordMomentum p (fun i => (b' ((A.words v).get i), JetMultiIndex.zero)) +
        ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α' i) • u' i else 0) =
    T (jetWordMomentum p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
      ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0)
  simp only [hb v, hb' v, zero_add, map_sum, apply_ite, map_zero, hu]

/-- The adapted phase of the unperiodized amplitude is preserved
when integrating its actual independent loop momenta. The route
and measure use one common linear change of coordinates. In
particular an adapted rotation supplies its measure preservation by
`referenceAdapted_isometry_measurePreserving` (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.integral_routeMomenta_phase
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (R : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane) (hR : MeasurePreserving R)
    (a : V → ReferenceSamplingPlane)
    (B B' : (Fin q → ReferenceSamplingPlane) → ℂ) (c : ℂ)
    (h : ∀ k, B' (R ∘ k) = c * B k) :
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    (∫ k : L → ReferenceSamplingPlane, B' (G.routeMomenta (R ∘ a) k)) =
      c * ∫ k : L → ReferenceSamplingPlane, B (G.routeMomenta a k) := by
  intro L
  let Q := MeasurableEquiv.piCongrRight (fun _ : L => R.toHomeomorph.toMeasurableEquiv)
  have hQ : MeasurePreserving Q := volume_preserving_pi (fun _ => hR)
  rw [← hQ.integral_comp' (fun k => B' (G.routeMomenta (R ∘ a) k)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  change B' (G.routeMomenta (R ∘ a) (R ∘ k)) = c * B (G.routeMomenta a k)
  have hroute := G.routeMomenta_map R.toLinearEquiv.toAddEquiv.toAddMonoidHom a k
  exact (congrArg B' hroute).trans (h (G.routeMomenta a k))

end TiltedIsing.Impl.RG
