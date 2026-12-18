-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSingletonWindowAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedOrder
import Mathlib.Tactic

/-! # Bare planar regular and omitted orders at positive source multiplicity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- Regular bare planar histories of order `k+1`, with their allocation,
quotient projection, compatible contraction history and complete lift. -/
abbrev VacuumPositiveRegularPlanarCutoffHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :=
  Σ a : VacuumRegularAllocatedHistory D T (k := k+1) e,
    {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1}

/-- Omitted bare planar histories of order `k+1`. The first large endpoint
and the full planar contraction history remain on the index. -/
abbrev VacuumPositiveOmittedPlanarCutoffHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (k : ℕ) :=
  Σ owner : Fin (m+1) → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) e owner

/-- The independent regular and omitted bare planar contractions, with
the connected and source factorials in each row. All source slots are
labelled even when they designate the same edge. -/
@[expose] noncomputable def physicalVacuumPositivePlanarCutoffOrder
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (j : Fin 2) (k : ℕ) : ℂ :=
  (∑' u : VacuumPositiveRegularPlanarCutoffHistory D hT e k,
    physicalVacuumPlanarCutoffRow D β ξ hT cut S O e u.1.1 u.1.2.1 u.1.2.2 u.2 j) +
  (∑' u : VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k,
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      u.1 u.2.1 u.2.2.1 j)

/-- On the complete projection fibre the planar tuple determines the
quotient tuple. This changes the sigma order without changing any
history or relative source image. -/
@[expose] noncomputable def vacuumPositiveRegularPlanarCutoffHistory_fibreEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :
    VacuumPositiveRegularPlanarCutoffHistory D hT e k ≃
      (Σ a : Fin (m+1) → Fin (k+1),
        Σ u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a // VacuumPlanarTupleRegular D u},
          VacuumTorusTupleHistory (vacuumRegularPlanarTupleProject D T hT e a u).val) where
  toFun u := ⟨u.1.1,u.2.val,u.2.property.symm ▸ u.1.2.2⟩
  invFun v := ⟨⟨v.1,vacuumRegularPlanarTupleProject D T hT e v.1 v.2.1,v.2.2⟩,⟨v.2.1,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨a,p,h⟩,u,hu⟩
    let q := vacuumRegularPlanarTupleProject D T hT e a u
    have hcast (p' : VacuumRegularTorusAllocatedTuple D T e a) (eq : q = p')
        (h' : VacuumTorusTupleHistory p'.val) :
        (⟨⟨a,q,eq.symm ▸ h'⟩,⟨u,rfl⟩⟩ : VacuumPositiveRegularPlanarCutoffHistory D hT e k) =
          ⟨⟨a,p',h'⟩,⟨u,eq⟩⟩ := by
      cases eq
      rfl
    exact hcast p hu h
  right_inv := by rintro ⟨a,u,h⟩; rfl

/-- The original majorant supplies joint absolute convergence for the
regular projection-fibre evaluator as well as the omitted component.
The regular sum is taken at the same two absorbed cutoffs. -/
theorem physicalVacuumPositivePlanarCutoff_regularMass_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (habs : ∀ j : Fin 2, Summable (fun v : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        v.2.1 v.2.2.1 v.2.2.2 j‖)) :
    Summable (fun v : Fin 2 × (Σ k, VacuumPositiveRegularPlanarCutoffHistory D hT e k) =>
      ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
        v.2.2.1.1 v.2.2.1.2.1 v.2.2.1.2.2 v.2.2.2 v.1‖) := by
  let I := Σ r, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) r
  let R := Σ r, VacuumPositiveRegularPlanarCutoffHistory D hT e r
  let row (j : Fin 2) (v : I) := physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights
      S O (Subtype.val ∘ e) v.2.1 v.2.2.1 v.2.2.2 j
  let reg (j : Fin 2) (v : R) := physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
    v.2.1.1 v.2.1.2.1 v.2.1.2.2 v.2.2 j
  have hab (j : Fin 2) : Summable (fun v => ‖row j v‖) := habs j
  have hreg (j : Fin 2) : Summable (fun v => ‖reg j v‖) := by
    have hm : (∑' v, ENNReal.ofReal ‖reg j v‖) ≤ ∑' v, ENNReal.ofReal ‖row j v‖ := by
      rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← (vacuumPositiveRegularPlanarCutoffHistory_fibreEquiv D hT e k).symm.tsum_eq,
        ENNReal.tsum_sigma', ENNReal.tsum_sigma']
      apply ENNReal.tsum_le_tsum
      intro a
      rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
      calc
        _ ≤ ∑' u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a // VacuumPlanarTupleRegular D u},
            ∑' h : VacuumBarePlanarHistory u.val.val.1, ENNReal.ofReal ‖row j ⟨k,a,u.val,h⟩‖ := by
          apply ENNReal.tsum_le_tsum
          intro u
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Summable.of_finite,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Summable.of_finite]
          apply ENNReal.ofReal_le_ofReal
          exact physicalVacuumPlanarCutoff_historyMass_le_original D β ξ hT cut S O e a
            (vacuumRegularPlanarTupleProject D T hT e a u) ⟨u,rfl⟩ j
        _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun u : VacuumPlanarTuple T (Subtype.val ∘ e) a =>
            ∑' h : VacuumBarePlanarHistory u.val.1, ENNReal.ofReal ‖row j ⟨k,a,u,h⟩‖)
    have hn := ENNReal.summable_toReal
      (ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hab j) ▸ ENNReal.ofReal_ne_top) hm)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hn
  exact (summable_prod_of_nonneg (fun v : Fin 2 × R => norm_nonneg (reg v.1 v.2))).mpr
    ⟨hreg, Summable.of_finite⟩

private theorem positivePlanar_omitted_readout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k : ℕ} {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (a : Fin (m+1) → Fin k)
    (f : (u : VacuumPlanarTuple T e a) → VacuumBarePlanarHistory u.val.1 → ℂ) :
    let eq := vacuumOmittedPlanarHistoryEquiv D (T := T) e a
    ∀ i : Σ u : {u : VacuumPlanarTuple T e a // ¬ VacuumPlanarTupleRegular D u},
      VacuumBarePlanarHistory u.val.val.1,
      f (eq.symm i).1 (eq.symm i).2.1 = f i.1.val i.2 := by
  intro eq i
  let F (z : Σ u : {u : VacuumPlanarTuple T e a // ¬ VacuumPlanarTupleRegular D u},
      VacuumBarePlanarHistory u.val.val.1) := f z.1.val z.2
  exact congrArg F (eq.apply_symm_apply i)

private theorem positivePlanar_regular_fibre_symm_apply
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) (a : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a // VacuumPlanarTupleRegular D u})
    (h : VacuumTorusTupleHistory (vacuumRegularPlanarTupleProject D T hT e a u).val) :
    (vacuumPositiveRegularPlanarCutoffHistory_fibreEquiv D hT e k).symm ⟨a,u,h⟩ =
      ⟨⟨a,vacuumRegularPlanarTupleProject D T hT e a u,h⟩,⟨u,rfl⟩⟩ := rfl

/-- The omitted planar histories retain their first large endpoint. The
underlying history has the absolute bound on the full carrier. -/
theorem physicalVacuumPositivePlanarCutoff_omittedMass_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (_hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (habs : ∀ j : Fin 2, Summable (fun v : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        v.2.1 v.2.2.1 v.2.2.2 j‖)) (j : Fin 2) (k : ℕ) :
    Summable (fun x : VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        x.1 x.2.1 x.2.2.1 j‖) := by
  let G := Fin (m+1) → Fin (k+1)
  let U (a : G) := VacuumPlanarTuple T (Subtype.val ∘ e) a
  let J (a : G) (u : U a) := VacuumBarePlanarHistory u.val.1
  let p (a : G) : Set (U a) := {u | VacuumPlanarTupleRegular D u}
  let Omit (a : G) := VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a
  let f (a : G) (u : U a) (h : J a u) :=
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e) a u h j
  let omitted (a : G) (i : Omit a) := f a i.1 i.2.1
  change Summable (fun i : Σ a : G, Omit a => ‖omitted i.1 i.2‖)
  have hFull : Summable (fun i : Σ a : G, Σ u : U a, J a u => ‖f i.1 i.2.1 i.2.2‖) :=
    (habs j).sigma_factor k
  apply (summable_sigma_of_nonneg (fun i : Σ a : G, Omit a => norm_nonneg (omitted i.1 i.2))).2
  refine ⟨fun a => ?_, Summable.of_finite⟩
  let e₁ := vacuumOmittedPlanarHistoryEquiv D (T := T) (Subtype.val ∘ e) a
  let e₂ : (Σ u : ((p a)ᶜ : Set (U a)), J a u.val) ↪ (Σ u : U a, J a u) :=
    (Function.Embedding.subtype (fun u : U a => u ∈ (p a)ᶜ)).sigmaMap
      (fun _ => Function.Embedding.refl _)
  have h := (hFull.sigma_factor a).comp_injective e₂.injective
  apply e₁.symm.summable_iff.mp
  exact h.congr (fun i => congrArg norm
    (positivePlanar_omitted_readout D (Subtype.val ∘ e) a (f a) i).symm)

/-- At each absorbed cutoff the signed regular and omitted evaluations
partition the original bare history sum. The connected order is the
bare order throughout this identity. -/
theorem physicalVacuumPositivePlanarCutoff_order_eq_original_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (habs : ∀ j : Fin 2, Summable (fun v : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        v.2.1 v.2.2.1 v.2.2.2 j‖))
    (j : Fin 2) (k : ℕ) :
    physicalVacuumPositivePlanarCutoffOrder D β ξ hT cut S O e j k =
      ∑' i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k,
        physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          i.1 i.2.1 i.2.2 j := by
  let G := Fin (m+1) → Fin (k+1)
  let U (a : G) := VacuumPlanarTuple T (Subtype.val ∘ e) a
  let p (a : G) : Set (U a) := {u | VacuumPlanarTupleRegular D u}
  let J (a : G) (u : U a) := VacuumBarePlanarHistory u.val.1
  let f (a : G) (u : U a) (h : J a u) :=
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e) a u h j
  let R := VacuumPositiveRegularPlanarCutoffHistory D hT e k
  let Omitted := VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k
  let q (a : G) (u : p a) := vacuumRegularPlanarTupleProject D T hT e a u
  let reg (u : R) := physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
    u.1.1 u.1.2.1 u.1.2.2 u.2 j
  let om (a : G) (u : VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a) := f a u.1 u.2.1
  have hF : Summable (fun i : Σ (a : G) (u : U a), J a u => ‖f i.1 i.2.1 i.2.2‖) :=
    (habs j).sigma_factor k
  let er := vacuumPositiveRegularPlanarCutoffHistory_fibreEquiv D hT e k
  let eo (a : G) := vacuumOmittedPlanarHistoryEquiv D (T := T) (Subtype.val ∘ e) a
  have hr₀ : Summable (fun i : R => ‖reg i‖) :=
    ((physicalVacuumPositivePlanarCutoff_regularMass_of_summable hT cut e habs).prod_factor j).sigma_factor k
  have ho : Summable (fun i : Omitted => ‖om i.1 i.2‖) :=
    physicalVacuumPositivePlanarCutoff_omittedMass_of_summable hT cut e habs j k
  have hreg (a : G) (u : p a) :
      (∑' h : VacuumTorusTupleHistory (q a u).val, reg (er.symm ⟨a,u,h⟩)) =
        ∑' h : J a u.val, f a u.val h := by
    have hrow (h : VacuumTorusTupleHistory (q a u).val) : reg (er.symm ⟨a,u,h⟩) =
        physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a (q a u) h ⟨u,rfl⟩ j :=
      congrArg reg (positivePlanar_regular_fibre_symm_apply D hT e k a u h)
    exact (tsum_congr hrow).trans
      (physicalVacuumPlanarCutoff_historySum_eq_original D β ξ hT cut S O e a (q a u) ⟨u,rfl⟩ j)
  have hom (a : G) (i : Σ u : ((p a)ᶜ : Set (U a)), J a u.val) :
      om a ((eo a).symm i) = f a i.1.val i.2 :=
    positivePlanar_omitted_readout D (Subtype.val ∘ e) a (f a) i
  change (∑' i, reg i) + (∑' i : Omitted, om i.1 i.2) =
    ∑' i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k, f i.1 i.2.1 i.2.2
  exact vacuumPlanar_merge_cutoff (G := G) (R := R) (U := U) (J := J) p
    (O := fun a => VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a)
    (K := fun a u => VacuumTorusTupleHistory (q a u).val) er eo reg om f hr₀ ho hF hreg hom

end TiltedIsing.Impl.RG.Packet3

