-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSingletonSplitOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSingletonSplitOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedOrder
import Mathlib.Tactic

/-! # Original source positions in the cutoff-zero plane sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- Selecting relative source images commutes with the signed regrouping
of the bare planar histories into regular and omitted endpoint fibres.
The image selection is constant across each signed history fibre. -/
theorem physicalT3_nativeUV_planarOrder_filter_images_of_bareMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (habs : ∀ j : Fin 2, Summable (fun v : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        v.2.1 v.2.2.1 v.2.2.2 j‖))
    (keep : (Fin m → rgPeriodLattice T.basis) → Prop) (j : Fin 2) (k : ℕ) :
    (∑' u : VacuumPositiveRegularPlanarCutoffHistory D hT e k,
      if keep u.2.val.val.val.2 then
        physicalVacuumPlanarCutoffRow D β ξ hT cut S O e u.1.1 u.1.2.1 u.1.2.2 u.2 j else 0) +
    (∑' u : VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k,
      if keep u.2.1.val.2 then physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
        (Subtype.val ∘ e) u.1 u.2.1 u.2.2.1 j else 0) =
    ∑' i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k,
      if keep i.2.1.val.2 then physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
        (Subtype.val ∘ e) i.1 i.2.1 i.2.2 j else 0 := by
  let G := Fin (m+1) → Fin (k+1)
  let U (a : G) := VacuumPlanarTuple T (Subtype.val ∘ e) a
  let p (a : G) : Set (U a) := {u | VacuumPlanarTupleRegular D u}
  let J (a : G) (u : U a) := VacuumBarePlanarHistory u.val.1
  let f₀ (a : G) (u : U a) (h : J a u) :=
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e) a u h j
  let f (a : G) (u : U a) (h : J a u) := if keep u.val.2 then f₀ a u h else 0
  let R := VacuumPositiveRegularPlanarCutoffHistory D hT e k
  let Omitted := VacuumPositiveOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k
  let q (a : G) (u : p a) := vacuumRegularPlanarTupleProject D T hT e a u
  let reg₀ (u : R) := physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
    u.1.1 u.1.2.1 u.1.2.2 u.2 j
  let reg (u : R) := if keep u.2.val.val.val.2 then reg₀ u else 0
  let om (a : G) (u : VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a) := f a u.1 u.2.1
  have hF : Summable (fun i : Σ (a : G) (u : U a), J a u => ‖f i.1 i.2.1 i.2.2‖) :=
    ((habs j).sigma_factor k).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      by_cases hi : keep i.2.1.val.2 <;> simp [f, f₀, hi]
  let er := vacuumPositiveRegularPlanarCutoffHistory_fibreEquiv D hT e k
  let eo (a : G) := vacuumOmittedPlanarHistoryEquiv D (T := T) (Subtype.val ∘ e) a
  have hr₀ : Summable (fun i : R => ‖reg i‖) := by
    have hr := ((physicalVacuumPositivePlanarCutoff_regularMass_of_summable hT cut e habs).prod_factor j).sigma_factor k
    exact hr.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      by_cases hi : keep i.2.val.val.val.2 <;> simp [reg, reg₀, hi]
  have ho : Summable (fun i : Omitted => ‖om i.1 i.2‖) := by
    have ho₀ := physicalVacuumPositivePlanarCutoff_omittedMass_of_summable hT cut e habs j k
    exact ho₀.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      by_cases hi : keep i.2.1.val.2 <;> simp [om, f, f₀, hi]
  have hreg (a : G) (u : p a) :
      (∑' h : VacuumTorusTupleHistory (q a u).val, reg (er.symm ⟨a,u,h⟩)) =
        ∑' h : J a u.val, f a u.val h := by
    have hrow (h : VacuumTorusTupleHistory (q a u).val) : reg (er.symm ⟨a,u,h⟩) =
        if keep u.val.val.2 then
          physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a (q a u) h ⟨u,rfl⟩ j else 0 :=
      congrArg reg (positivePlanar_regular_fibre_symm_apply D hT e k a u h)
    rw [tsum_congr hrow]
    by_cases hk : keep u.val.val.2
    · simpa only [hk, ite_true, f, f₀] using
        physicalVacuumPlanarCutoff_historySum_eq_original D β ξ hT cut S O e a (q a u) ⟨u,rfl⟩ j
    · simp only [hk, ite_false, f, tsum_zero]
  have hom (a : G) (i : Σ u : ((p a)ᶜ : Set (U a)), J a u.val) :
      om a ((eo a).symm i) = f a i.1.val i.2 :=
    positivePlanar_omitted_readout D (Subtype.val ∘ e) a (f a) i
  change (∑' i, reg i) + (∑' i : Omitted, om i.1 i.2) =
    ∑' i : VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k, f i.1 i.2.1 i.2.2
  exact vacuumPlanar_merge_cutoff (G := G) (R := R) (U := U) (J := J) p
    (O := fun a => VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a)
    (K := fun a u => VacuumTorusTupleHistory (q a u).val) er eo reg om f hr₀ ho hF hreg hom

/-- The complete planar UV comparison includes every relative source
image. Its zero-image fibre uses the prescribed labelled source positions,
while the remaining fibres are exactly the source-image tail. Both
restrictions include every original bare endpoint and history.
See the root lift in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalT3_nativeUV_planarOrders_eq_zeroImage_add_tail_of_bareMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (j : Fin 2) :
    let I := Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k
    let bare (l : Fin 2) (z : I) :=
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        z.2.1 z.2.2.1 z.2.2.2 l
    let original : Set I := {z | z.2.2.1.val.2 = 0}
    (∀ l, Summable (fun z => ‖bare l z‖)) →
    let main := ∑' z : original, bare j z.val
    let tail := ∑' z : (originalᶜ : Set I), bare j z.val
    HasSum (physicalVacuumPositivePlanarCutoffOrder D β ξ hT cut S O e j) (main + tail) ∧
      ‖tail‖ ≤ ∑' z : (originalᶜ : Set I), ‖bare j z.val‖ := by
  intro I bare original habs main tail
  have hs := (habs j).of_norm
  have hsplit : main + tail = ∑' z, bare j z :=
    hs.tsum_subtype_add_tsum_subtype_compl original
  refine ⟨?_, norm_tsum_le_tsum_norm ((habs j).subtype _)⟩
  rw [hsplit]
  have h := hs.hasSum.sigma (fun k => (hs.sigma_factor k).hasSum)
  exact h.congr_fun (fun k =>
    (physicalVacuumPositivePlanarCutoff_order_eq_original_of_summable hT cut e habs j k))

end TiltedIsing.Impl.RG.Packet3
