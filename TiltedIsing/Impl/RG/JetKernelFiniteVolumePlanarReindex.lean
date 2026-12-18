-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization
import Mathlib.Tactic

/-! # Signed reindexing of consistent images, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]

A rooted connected contraction graph fixes the vertex lifts uniquely from
the edge images when those images are consistent. Fermion order and the BBF
sign stay attached to the contraction datum throughout the spatial reindexing.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Two vertices are adjacent when an edge has these endpoints in
either orientation. -/
@[expose] def finiteVolumeImageAdjacent
    {V E : Type*} (head tail : E → V) (a b : V) : Prop :=
  ∃ e, (head e = a ∧ tail e = b) ∨ (tail e = a ∧ head e = b)

/-- Consistent images on the edges of a rooted connected graph are in
bijection with tuples of period shifts at vertices, pinned at the root. -/
@[expose] noncomputable def finiteVolumePlanarImageEquiv
    {V E : Type*} (Γ : AddSubgroup (ℤ × ℤ)) (root : V) (head tail : E → V)
    (hconnected : ∀ v, Relation.ReflTransGen (finiteVolumeImageAdjacent head tail) root v) :
    {η : V → Γ // η root = 0} ≃
      {γ : E → Γ // ∃ η : {η : V → Γ // η root = 0},
        ∀ e, γ e = η.val (head e) - η.val (tail e)} := by
  apply Equiv.ofBijective (fun η => ⟨fun e => η.val (head e) - η.val (tail e),
    ⟨η, fun _ => rfl⟩⟩)
  constructor
  · intro η ζ h
    have he (e : E) : η.val (head e) - η.val (tail e) =
        ζ.val (head e) - ζ.val (tail e) :=
      congrFun (congrArg Subtype.val h) e
    have hc {a b : V} (hab : finiteVolumeImageAdjacent head tail a b)
        (ha : η.val a = ζ.val a) : η.val b = ζ.val b := by
      obtain ⟨e, hforward | hbackward⟩ := hab
      · obtain ⟨rfl, rfl⟩ := hforward
        simpa [ha] using he e
      · obtain ⟨rfl, rfl⟩ := hbackward
        simpa [ha] using he e
    apply Subtype.ext
    funext v
    induction hconnected v with
    | refl => exact η.property.trans ζ.property.symm
    | tail _ hab ih => exact hc hab ih
  · rintro ⟨γ, η, hη⟩
    exact ⟨η, Subtype.ext (funext fun e => (hη e).symm)⟩

/-- The period shift of a contracted edge splits into the two charged
occurrence phases. This identity applies to each determinant entry,
including the pairing selected in a signed determinant permutation. -/
theorem finiteVolumeEdgeImage_phase
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (a b : Γ) :
    τ (a - b) = τ a * τ (-b) := by
  simpa only [sub_eq_add_neg] using τ.map_add_eq_mul a (-b)

/-- Each paired black and white occurrence can be removed from the endpoint
phase product against its contracted pairing. The order of the fields,
encoded by the scalar sign, is independent of this cancellation. -/
theorem finiteVolumeInternalImagePhases_cancel
    {V E : Type*} [Fintype E] (Γ : AddSubgroup (ℤ × ℤ))
    (head tail : E → V) (τ : E → AddChar Γ ℂ) (η : V → Γ)
    (f : E → ℂ) (sign : ℂ) :
    (∏ e, τ e (-η (head e)) * τ e (η (tail e))) *
        (sign * ∏ e, τ e (η (head e) - η (tail e)) * f e) =
      sign * ∏ e, f e := by
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  have hχ (x : Γ) : τ e (-x) * τ e x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [finiteVolumeEdgeImage_phase]
  calc
    _ = (τ e (-η (head e)) * τ e (η (head e))) *
        (τ e (-η (tail e)) * τ e (η (tail e))) * f e := by ring
    _ = _ := by rw [hχ, hχ, one_mul, one_mul]

/-- A determinant permutation and its BBF sign can be fixed before
reindexing. For a consistent image assignment the displacement on each
edge is the difference of the lifted positions. The phase is kept
exactly, including for a signed product with a distinguished edge. -/
theorem finiteVolumePlanarImages_signed_tsum
    {V E : Type*} [Fintype E]
    (Γ : AddSubgroup (ℤ × ℤ)) (root : V) (head tail : E → V)
    (hconnected : ∀ v, Relation.ReflTransGen (finiteVolumeImageAdjacent head tail) root v)
    (x : V → ℤ × ℤ) (τ : E → AddChar Γ ℂ) (g : E → (ℤ × ℤ) → ℂ) (sign : ℂ) :
    (∑' γ : {γ : E → Γ // ∃ η : {η : V → Γ // η root = 0},
        ∀ e, γ e = η.val (head e) - η.val (tail e)},
      sign * ∏ e, τ e (γ.val e) * g e (x (head e) - x (tail e) + (γ.val e).val)) =
    ∑' η : {η : V → Γ // η root = 0},
      sign * ∏ e,
        (τ e (η.val (head e)) * τ e (-η.val (tail e))) *
          g e ((x (head e) + (η.val (head e)).val) -
            (x (tail e) + (η.val (tail e)).val)) := by
  let equiv := finiteVolumePlanarImageEquiv Γ root head tail hconnected
  rw [← equiv.tsum_eq]
  apply tsum_congr
  intro η
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  change τ e (η.val (head e) - η.val (tail e)) *
    g e (x (head e) - x (tail e) + ((η.val (head e) - η.val (tail e) : Γ)).val) = _
  rw [finiteVolumeEdgeImage_phase, show
    ((η.val (head e) - η.val (tail e) : Γ)).val =
      (η.val (head e)).val - (η.val (tail e)).val from rfl]
  congr 2
  abel

end TiltedIsing.Impl.RG
