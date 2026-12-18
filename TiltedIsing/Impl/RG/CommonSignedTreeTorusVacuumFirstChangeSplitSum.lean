-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOrder
import Mathlib.Tactic

/-! # Sum each regular side on its own length partition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

private abbrev SplitFibre (short : Prop) (U J : Type*) (shortPlane : Set U) :=
  ({u : Unit // short} × J) ⊕ ({u : Unit // ¬ short} ⊕ (shortPlaneᶜ : Set U))

private theorem tsum_of_unique {ι : Type*} [Unique ι] (f : ι → ℂ) :
    (∑' i, f i) = f default :=
  tsum_eq_single default fun i hi => (hi (Subsingleton.elim i default)).elim

private theorem splitFibre_hasSum {U J : Type*} (short : Prop) (shortPlane : Set U)
    (u₀ : U) (hshort : ∀ u, u ∈ shortPlane ↔ u = u₀ ∧ short)
    (torus : ℂ) (plane : U → ℂ) (change : J → ℂ)
    (hp : Summable (fun u => ‖plane u‖)) (hc : short → Summable (fun j => ‖change j‖))
    (hs : short → HasSum change (torus - plane u₀)) :
    let row : SplitFibre short U J shortPlane → ℂ :=
      Sum.elim (fun i => change i.2) (Sum.elim (fun _ => torus) (fun u => -plane u.val))
    Summable (fun i => ‖row i‖) ∧ HasSum row (torus - ∑' u, plane u) := by
  intro row
  let X := {u : Unit // short}
  let Y := {u : Unit // ¬ short}
  let Z := (shortPlaneᶜ : Set U)
  let f (i : X × J) := change i.2
  let g : Y → ℂ := fun _ => torus
  let p (i : Z) := plane i.val
  have hf : Summable (fun i => ‖f i‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i => hc i.property, Summable.of_finite⟩
  have hg : Summable (fun i => ‖g i‖) := Summable.of_finite
  have hpn : Summable (fun i => ‖p i‖) := hp.comp_injective Subtype.val_injective
  have hn : Summable (fun i : Z => ‖-p i‖) := by simpa only [norm_neg] using hpn
  have hv : Summable (fun i : Y ⊕ Z => ‖Sum.elim g (fun u => -p u) i‖) :=
    Summable.sum _ hg hn
  have hrow : Summable (fun i => ‖row i‖) := Summable.sum _ hf hv
  refine ⟨hrow, hrow.of_norm.hasSum_iff.mpr ?_⟩
  rw [Summable.tsum_sum (f := row) hf.of_norm hv.of_norm]
  change (∑' i, f i) + (∑' i : Y ⊕ Z, Sum.elim g (fun u => -p u) i) = _
  rw [Summable.tsum_sum (f := Sum.elim g (fun u => -p u)) hg.of_norm hn.of_norm]
  change (∑' i, f i) + ((∑' i, g i) + ∑' i, -p i) = _
  rw [tsum_neg, hf.of_norm.tsum_prod]
  have hsplit := hp.of_norm.tsum_subtype_add_tsum_subtype_compl shortPlane
  change (∑' u : shortPlane, plane u.val) + (∑' i, p i) = (∑' u, plane u) at hsplit
  by_cases h : short
  · letI : Unique X := ⟨⟨⟨(), h⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    letI : IsEmpty Y := ⟨fun i => i.property h⟩
    letI : Unique shortPlane :=
      ⟨⟨⟨u₀, (hshort u₀).mpr ⟨rfl,h⟩⟩⟩, fun i => Subtype.ext ((hshort i.val).mp i.property).1⟩
    have he : (∑' u : shortPlane, plane u.val) = plane u₀ := tsum_of_unique _
    rw [he] at hsplit
    have hY : (∑' i, g i) = 0 := tsum_empty
    have hX : (∑' i : X, ∑' j : J, f (i,j)) = torus - plane u₀ :=
      (tsum_of_unique _).trans (hs h).tsum_eq
    rw [hX, hY, zero_add, ← hsplit]
    ring
  · letI : IsEmpty X := ⟨fun i => h i.property⟩
    letI : Unique Y := ⟨⟨⟨(), h⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    letI : IsEmpty shortPlane := ⟨fun i => h ((hshort i.val).mp i.property).2⟩
    rw [tsum_empty, zero_add] at hsplit
    have hX : (∑' i : X, ∑' j : J, f (i,j)) = 0 := tsum_empty
    have hY : (∑' i, g i) = torus := tsum_of_unique _
    rw [hX, hY, zero_add, ← hsplit, sub_eq_add_neg]

private theorem splitFibre_hasSum_reindex {U F J : Type*} (e : U ≃ F)
    (short : Prop) (shortPlane : Set U) (u₀ : U) (hshort : ∀ u, u ∈ shortPlane ↔ u = u₀ ∧ short)
    (torus : ℂ) (plane : F → ℂ) (change : J → ℂ)
    (hp : Summable (fun u => ‖plane u‖))
    (hc : short → Summable (fun j => ‖change j‖))
    (hs : short → HasSum change (torus - plane (e u₀))) :
    let row : SplitFibre short U J shortPlane → ℂ :=
      Sum.elim (fun i => change i.2) (Sum.elim (fun _ => torus) (fun u => -plane (e u.val)))
    Summable (fun i => ‖row i‖) ∧ HasSum row (torus - ∑' u, plane u) := by
  have hp' : Summable (fun u => ‖plane (e u)‖) := hp.comp_injective e.injective
  have h := splitFibre_hasSum short shortPlane u₀ hshort torus (plane ∘ e) change hp' hc hs
  refine ⟨h.1, ?_⟩
  have he : (∑' u, (plane ∘ e) u) = ∑' u, plane u := e.tsum_eq plane
  rw [← he]
  exact h.2

private abbrev RegularSplit
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :=
  Σ _ : Fin 2, Σ a : VacuumRegularAllocatedHistory D T (k := k+1) e,
    SplitFibre (a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4)
      (a.Lifts hT) a.Change {u | a.treeLength hT u < vacuumTreeSystole T / 4}

private def splitEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :
    RegularSplit D hT e k ⊕
      (ExceptionalChanges D T e k ⊕
        (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner)) ≃
      PhysicalVacuumTreeSplitIndex D hT e k where
  toFun
    | .inl ⟨j, a, .inl ⟨h, c⟩⟩ => .short j a h.property c
    | .inl ⟨j, a, .inr (.inl h)⟩ => .longTorus j a (le_of_not_gt h.property)
    | .inl ⟨j, a, .inr (.inr u)⟩ => .longPlane j a u.val (le_of_not_gt u.property)
    | .inr (.inl ⟨i, owner, v, c⟩) => .exceptional i owner.val owner.property.1 v c
    | .inr (.inr ⟨owner, row⟩) => .omitted owner row
  invFun
    | .short j a h c => .inl ⟨j, a, .inl (⟨(), h⟩, c)⟩
    | .longTorus j a h => .inl ⟨j, a, .inr (.inl ⟨(), not_lt_of_ge h⟩)⟩
    | .longPlane j a u h => .inl ⟨j, a, .inr (.inr ⟨u, not_lt_of_ge h⟩)⟩
    | .exceptional i owner h v c =>
      .inr (.inl ⟨i, ⟨owner,h,not_regular_of_firstExceptional D v⟩, v, c⟩)
    | .omitted owner row => .inr (.inr ⟨owner,row⟩)
  left_inv := by
    rintro (⟨j,a,(⟨⟨⟨⟩,hs⟩,c⟩ | (⟨⟨⟩,hl⟩ | ⟨u,hu⟩))⟩ |
      (⟨i,⟨owner,h⟩,v,c⟩ | ⟨owner,row⟩)) <;> rfl
  right_inv := by intro z; cases z <;> rfl

private theorem signedCutoffs_hasMass
    {A : Type*} [Finite A] {F B : A → Type*}
    (P : Fin 2 → (a : A) → F a → ℂ) (Q : Fin 2 → A → ℂ)
    (reg : Fin 2 → (a : A) → B a → ℂ)
    (hp : ∀ j a, Summable (fun u => ‖P j a u‖))
    (hl : ∀ j a, Summable (fun i => ‖reg j a i‖) ∧ HasSum (reg j a) (Q j a - ∑' u, P j a u)) :
    let sign (j : Fin 2) : ℂ := if j = 1 then 1 else -1
    let regular (z : Σ _ : Fin 2, Σ a : A, B a) := sign z.1 * reg z.1 z.2.1 z.2.2
    let planarSum (j : Fin 2) := ∑' z : Σ a : A, F a, P j z.1 z.2
    let torusSum (j : Fin 2) := ∑' a : A, Q j a
    Summable (fun z => ‖regular z‖) ∧
      (∑' z, regular z) = (torusSum 1 - planarSum 1) - (torusSum 0 - planarSum 0) := by
  intro sign regular planarSum torusSum
  have hRegular (j : Fin 2) :
      Summable (fun z : (Σ a, B a) => ‖sign j * reg j z.1 z.2‖) ∧
        (∑' z : (Σ a, B a), sign j * reg j z.1 z.2) =
          sign j * (torusSum j - planarSum j) := by
    have hr := tsum_finite_sigma_of_norm (reg j) (fun a => (hl j a).1)
    have hP := tsum_finite_sigma_of_norm (P j) (hp j)
    refine ⟨?_, ?_⟩
    · simpa only [norm_mul] using hr.1.mul_left ‖sign j‖
    · rw [tsum_mul_left, hr.2]
      unfold torusSum planarSum
      rw [hP.2, ← Summable.tsum_sub Summable.of_finite Summable.of_finite]
      congr 1
      exact tsum_congr fun a => (hl j a).2.tsum_eq
  have hReg : Summable (fun z => ‖regular z‖) :=
    (tsum_finite_sigma_of_norm (fun (j : Fin 2) (z : Σ a, B a) => sign j * reg j z.1 z.2)
      (fun j => (hRegular j).1)).1
  have hRS : (∑' z, regular z) = (torusSum 1 - planarSum 1) - (torusSum 0 - planarSum 0) := by
    rw [hReg.of_norm.tsum_sigma, tsum_fintype, Fin.sum_univ_two]
    change ((∑' z : (Σ a, B a), sign 0 * reg 0 z.1 z.2) +
      (∑' z : (Σ a, B a), sign 1 * reg 1 z.1 z.2)) = _
    rw [(hRegular 0).2, (hRegular 1).2]
    simp only [sign, Fin.zero_ne_one, ite_false, ite_true, neg_one_mul, one_mul]
    abel
  exact ⟨hReg,hRS⟩

private theorem splitFibre_physical_hasSum
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :
    let A := VacuumRegularAllocatedHistory D T (k := k+1) e
    let F (a : A) :=
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1}
    let P (j : Fin 2) (a : A) (u : F a) :=
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a.1 a.2.1 a.2.2 u j
    let Q (j : Fin 2) (a : A) :=
      physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a
    let plane (j : Fin 2) (a : A) (u : a.Lifts hT) :=
    physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a u
    let short (j : Fin 2) (a : A) :=
    physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT)
    let reg (j : Fin 2) (a : A) :
        SplitFibre (a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4)
          (a.Lifts hT) a.Change {u | a.treeLength hT u < vacuumTreeSystole T / 4} → ℂ :=
      Sum.elim (fun i => short j a i.2) (Sum.elim (fun _ => Q j a) (fun u => -plane j a u.val))
    ∀ (j : Fin 2) (a : A), Summable (fun u => ‖P j a u‖) →
      Summable (fun v => ‖reg j a v‖) ∧ HasSum (reg j a) (Q j a - ∑' u, P j a u) := by
  intro A F P Q plane short reg j a hP
  let el : a.Lifts hT ≃ F a := VacuumRegularAllocatedHistory.planarLiftEquiv D hT a
  let u₀ := a.shortestLift hT
  let small := a.treeLength hT u₀ < vacuumTreeSystole T / 4
  let shortSet : Set (a.Lifts hT) := {u | a.treeLength hT u < vacuumTreeSystole T / 4}
  have hc (_ : small) : Summable (fun c => ‖short j a c‖) ∧
      HasSum (short j a) (Q j a - P j a (el u₀)) :=
    physicalVacuumRegularShortTree_hasSum_of_periodization
      D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r j (himage j) e a u₀
  exact splitFibre_hasSum_reindex el small shortSet u₀ (a.shortLift_iff hT)
    (Q j a) (P j a) (short j a) hP (fun h => (hc h).1) (fun h => (hc h).2)

private theorem splitRegularMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :
    let A := VacuumRegularAllocatedHistory D T (k := k+1) e
    let F (a : A) :=
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1}
    let P (j : Fin 2) (a : A) (u : F a) :=
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a.1 a.2.1 a.2.2 u j
    let Q (j : Fin 2) (a : A) :=
      physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a
    let sign (j : Fin 2) : ℂ := if j = 1 then 1 else -1
    let plane (j : Fin 2) (a : A) (u : a.Lifts hT) :=
    physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a u
    let short (j : Fin 2) (a : A) :=
    physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT)
    let reg (j : Fin 2) (a : A) :
        SplitFibre (a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4)
          (a.Lifts hT) a.Change {u | a.treeLength hT u < vacuumTreeSystole T / 4} → ℂ :=
      Sum.elim (fun i => short j a i.2) (Sum.elim (fun _ => Q j a) (fun u => -plane j a u.val))
    let regular (z : RegularSplit D hT e k) := sign z.1 * reg z.1 z.2.1 z.2.2
    let planarSum (j : Fin 2) := ∑' z : Σ a : A, F a, P j z.1 z.2
    let torusSum (j : Fin 2) := ∑' a : A, Q j a
    (∀ j : Fin 2, Summable (fun z : Σ a : A, F a => ‖P j z.1 z.2‖)) →
    Summable (fun z => ‖regular z‖) ∧
      (∑' z, regular z) = (torusSum 1 - planarSum 1) - (torusSum 0 - planarSum 0) := by
  intro A F P Q sign plane short reg regular planarSum torusSum hRegularPlanar
  have hP (j : Fin 2) (a : A) : Summable (fun u => ‖P j a u‖) :=
    (hRegularPlanar j).sigma_factor a
  exact signedCutoffs_hasMass P Q reg hP (fun j a =>
    splitFibre_physical_hasSum D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage e k j a (hP j a))

/-- At each connected order, first split both regular sums, then take
their signed difference. Exceptional and omitted endpoints keep their
original marks and cutoff signs. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumTreeSplit_hasSum_order_word_of_periodization_and_bareMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ)
    (hOmitted : ∀ j : Fin 2,
      Summable (fun v : (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner) =>
        ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          v.1 v.2.1 v.2.2.1 j‖)) :
    let row := physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (k := k)
    let A := VacuumRegularAllocatedHistory D T (k := k+1) e
    let F (a : A) :=
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1}
    let bare (j : Fin 2) :=
      (∑' u : Σ a : A, F a,
        physicalVacuumPlanarCutoffRow D β ξ hT cut S O e u.1.1 u.1.2.1 u.1.2.2 u.2 j) +
      (∑' v : (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner),
        physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          v.1 v.2.1 v.2.2.1 j)
    let read := coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 (k+1)) e
    (∀ j : Fin 2, Summable (fun z : Σ a : A, F a =>
      ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e z.1.1 z.1.2.1 z.1.2.2 z.2 j‖)) →
    Summable (fun z => ‖row z‖) ∧ HasSum row (read - (bare 1 - bare 0)) := by
  intro row A F bare read hRegularPlanar
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites
  let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
  let P (j : Fin 2) (a : A) (u : F a) :=
    physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a.1 a.2.1 a.2.2 u j
  let Q (j : Fin 2) (a : A) :=
    physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist (C j) e a.outer a.1
  let R := RegularSplit D hT e k
  let H := ExceptionalChanges D T e k
  let K := (Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner)
  let sign (j : Fin 2) : ℂ := if j = 1 then 1 else -1
  let plane (j : Fin 2) (a : A) (u : a.Lifts hT) :=
    physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a u
  let short (j : Fin 2) (a : A) :=
    physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT)
  let reg (j : Fin 2) (a : A) :
      SplitFibre (a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4)
        (a.Lifts hT) a.Change {u | a.treeLength hT u < vacuumTreeSystole T / 4} → ℂ :=
    Sum.elim (fun i => short j a i.2) (Sum.elim (fun _ => Q j a) (fun u => -plane j a u.val))
  let regular (z : R) := sign z.1 * reg z.1 z.2.1 z.2.2
  let exc (i : I) owner c := physicalVacuumAllocatedChange D β ξ hT cut G.twist C e i owner c
  let exceptional (z : H) := exc z.1 z.2.1.val z.2.2.2
  let omitRow (j : Fin 2) (v : K) :=
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      v.1 v.2.1 v.2.2.1 j
  let omitted (v : K) := omitRow 0 v - omitRow 1 v
  let torus : R ⊕ (H ⊕ K) ≃ PhysicalVacuumTreeSplitIndex D hT e k :=
    splitEquiv D hT e k
  let planarSum (j : Fin 2) := ∑' z : Σ a : A, F a, P j z.1 z.2
  let torusSum (j : Fin 2) := ∑' a : A, Q j a
  obtain ⟨hReg, hRS⟩ := splitRegularMass D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage e k
    hRegularPlanar
  change Summable (fun z => ‖regular z‖) at hReg
  change (∑' z, regular z) = (torusSum 1 - planarSum 1) - (torusSum 0 - planarSum 0) at hRS
  have hEx : Summable (fun z => ‖exceptional z‖) := Summable.of_finite
  have hOm : Summable (fun z => ‖omitted z‖) :=
    ((hOmitted 0).add (hOmitted 1)).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => norm_sub_le _ _
  have hSum (z : R ⊕ (H ⊕ K)) :
      row (torus z) = Sum.elim regular (Sum.elim exceptional omitted) z := by
    rcases z with ⟨j,a,(⟨h,c⟩ | (h | u))⟩ | (⟨i,owner,v,c⟩ | ⟨owner,z⟩)
    · rfl
    · rfl
    · change (if j = 1 then (-1 : ℂ) else 1) * plane j a u.val = sign j * -plane j a u.val
      by_cases hj : j = 1 <;> simp [sign, hj]
    · rfl
    · rfl
  let excluded :=
    ∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
      @ite ℂ (VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1)
        (Classical.propDecidable _) (∑' _mark : VacuumFirstExceptionalEndpoint D i.1,
          ∑ c, exc i owner c) 0
  have hES : (∑' z, exceptional z) = excluded :=
    exceptionalChanges_tsum_eq
      (M := fun i => VacuumFirstExceptionalEndpoint D i.1)
      (fun i owner => VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1) exc
  have hread : read = (torusSum 1 - torusSum 0) + excluded :=
    physicalTorusNativeVacuumOrder_readout_eq_regularCutoff_and_exceptional D β ξ hT G S O cut r G.sites e k
  have hb (j : Fin 2) : bare j = planarSum j + ∑' z, omitRow j z := rfl
  have ho : (∑' z, omitted z) = (∑' z, omitRow 0 z) - ∑' z, omitRow 1 z :=
    (hOmitted 0).of_norm.tsum_sub (hOmitted 1).of_norm
  rw [hread, hb 0, hb 1, ← firstChange_order_algebra]
  exact hasSum_firstChange_of_parts torus regular exceptional omitted row hSum hReg hEx hOm hRS hES ho

/-- On the common chart, the absolute bare mass supplies
all omitted histories at each cutoff. The plane sum is the original
bare planar contraction series at that connected order. -/
theorem physicalVacuumTreeSplit_hasSum_order_of_periodization_and_barePlanarMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (k : ℕ)
    (hbare : VacuumBarePlanarJointAbsoluteMass D β ξ cut.cutoff.weights S O
      (Subtype.val ∘ e)) :
    let row := physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (k := k)
    let bare (j : Fin 2) := ∑' z : VacuumFullPlanarCutoffHistory T (Subtype.val ∘ e) k,
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        z.1 z.2.1 z.2.2 j
    let read := coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 (k+1)) e
    Summable (fun z => ‖row z‖) ∧ HasSum row (read - (bare 1 - bare 0)) := by
  intro row bare read
  have h := physicalVacuumTreeSplit_hasSum_order_word_of_periodization_and_bareMass
    D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r himage e k (fun j => hbare.omittedAt j k)
    (fun j => ((hbare.regular hT cut e).prod_factor j).sigma_factor k)
  have h0 := physicalVacuumPlanarCutoff_order_eq_original_of_jointMass hT cut e hbare 0 k
  have h1 := physicalVacuumPlanarCutoff_order_eq_original_of_jointMass hT cut e hbare 1 k
  change Summable (fun z => ‖row z‖) ∧ HasSum row
    (read - (physicalVacuumPlanarCutoffOrder D β ξ hT cut S O e 1 k -
      physicalVacuumPlanarCutoffOrder D β ξ hT cut S O e 0 k)) at h
  rw [h0, h1] at h
  exact h

end TiltedIsing.Impl.RG.Packet3

