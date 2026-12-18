-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumJointRegular
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOmittedPlanar
import Mathlib.Tactic

/-! # Reconstituting the signed bare order before the corrected limit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

private theorem vacuumPlanar_omitted_readout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k : ℕ} (e : Fin 2 → CoefficientRgEdge) (a : Fin 2 → Fin k)
    (f : (u : VacuumPlanarTuple T e a) → VacuumBarePlanarHistory u.val.1 → ℂ) :
    let eq := vacuumOmittedPlanarHistoryEquiv D (T := T) e a
    ∀ i : Σ u : {u : VacuumPlanarTuple T e a // ¬ VacuumPlanarTupleRegular D u},
      VacuumBarePlanarHistory u.val.val.1,
      f (eq.symm i).1 (eq.symm i).2.1 = f i.1.val i.2 := by
  intro eq i
  let F (z : Σ u : {u : VacuumPlanarTuple T e a // ¬ VacuumPlanarTupleRegular D u},
      VacuumBarePlanarHistory u.val.val.1) := f z.1.val z.2
  exact congrArg F (eq.apply_symm_apply i)

private theorem vacuumPlanar_regular_fibre_symm_apply
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
    (e : Fin 2 → E) (k : ℕ) (a : Fin 2 → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a // VacuumPlanarTupleRegular D u})
    (h : VacuumTorusTupleHistory (vacuumRegularPlanarTupleProject D T hT e a u).val) :
    (vacuumRegularPlanarCutoffHistory_fibreEquiv D hT e k).symm ⟨a,u,h⟩ =
      ⟨⟨a,vacuumRegularPlanarTupleProject D T hT e a u,h⟩,⟨u,rfl⟩⟩ := rfl

private theorem vacuumPlanar_split_sigmaTsum {A : Type*} {B : A → Type*}
    (s : Set A) (f : (Σ a, B a) → ℂ) (hf : Summable (fun i => ‖f i‖)) :
    (∑' a : s, ∑' b : B a.val, f ⟨a.val,b⟩) +
      (∑' a : (sᶜ : Set A), ∑' b : B a.val, f ⟨a.val,b⟩) = ∑' i, f i := by
  let g (a : A) := ∑' b : B a, f ⟨a,b⟩
  have h := (summable_sigma_of_nonneg (fun i => norm_nonneg (f i))).mp hf
  have hg : Summable (fun a => ‖g a‖) :=
    h.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => norm_tsum_le_tsum_norm (h.1 a))
  rw [hf.of_norm.tsum_sigma]
  exact hg.of_norm.tsum_subtype_add_tsum_subtype_compl s

private theorem vacuumPlanar_merge_cutoff
    {G R : Type*} [Finite G] {U : G → Type*} {J : ∀ a, U a → Type*}
    (p : ∀ a, Set (U a)) {O : G → Type*} {K : ∀ a, p a → Type*}
    (er : R ≃ Σ (a : G) (u : p a), K a u)
    (eo : ∀ a, O a ≃ Σ u : ((p a)ᶜ : Set (U a)), J a u.val)
    (reg : R → ℂ) (om : ∀ a, O a → ℂ) (f : ∀ a u, J a u → ℂ)
    (hr : Summable (fun i => ‖reg i‖)) (ho : Summable (fun i : Σ a, O a => ‖om i.1 i.2‖))
    (hf : Summable (fun i : Σ (a : G) (u : U a), J a u => ‖f i.1 i.2.1 i.2.2‖))
    (hreg : ∀ a (u : p a), (∑' h, reg (er.symm ⟨a,u,h⟩)) = ∑' h, f a u.val h)
    (hom : ∀ a (i : Σ u : ((p a)ᶜ : Set (U a)), J a u.val), om a ((eo a).symm i) = f a i.1.val i.2) :
    (∑' i, reg i) + (∑' i : Σ a, O a, om i.1 i.2) =
      ∑' i : Σ (a : G) (u : U a), J a u, f i.1 i.2.1 i.2.2 := by
  let r (i : Σ (a : G) (u : p a), K a u) := reg (er.symm i)
  have hr' : Summable (fun i => ‖r i‖) := er.symm.summable_iff.mpr hr
  have hsum (X Y : G → ℂ) : (∑' a, (X a + Y a)) = (∑' a, X a) + (∑' a, Y a) :=
    (Summable.of_finite (f := X)).tsum_add (Summable.of_finite (f := Y))
  rw [← er.symm.tsum_eq reg, hr'.of_norm.tsum_sigma, ho.of_norm.tsum_sigma,
    hf.of_norm.tsum_sigma, ← hsum]
  apply tsum_congr
  intro a
  have hl : (∑' i : Σ u : p a, K a u, reg (er.symm ⟨a,i⟩)) = ∑' (u : p a) (h : J a u.val), f a u.val h := by
    rw [(hr'.sigma_factor a).of_norm.tsum_sigma]
    exact tsum_congr (hreg a)
  have hm : (∑' i, om a i) = ∑' (u : ((p a)ᶜ : Set (U a))) (h : J a u.val), f a u.val h := by
    have hs : Summable (fun i : Σ u : ((p a)ᶜ : Set (U a)), J a u.val => ‖f a i.1.val i.2‖) :=
      ((eo a).symm.summable_iff.mpr (ho.sigma_factor a)).congr (fun i => congrArg norm (hom a i))
    rw [← (eo a).symm.tsum_eq (om a), ← hs.of_norm.tsum_sigma]
    exact tsum_congr (hom a)
  rw [hl,hm]
  exact vacuumPlanar_split_sigmaTsum (p a) (fun i => f a i.1 i.2) (hf.sigma_factor a)

/-- At each absorbed cutoff the signed regular and omitted evaluations
partition the original bare history sum. The connected order is the
bare order throughout this identity. -/
theorem physicalVacuumPlanarCutoff_order_eq_original_of_jointMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (habs : VacuumBarePlanarJointAbsoluteMass D β ξ cut.cutoff.weights S O (Subtype.val ∘ e))
    (j : Fin 2) (k : ℕ) :
    physicalVacuumPlanarCutoffOrder D β ξ hT cut S O e j k =
      ∑' i : VacuumFullPlanarCutoffHistory T (Subtype.val ∘ e) k,
        physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
          i.1 i.2.1 i.2.2 j := by
  let G := Fin 2 → Fin (k+1)
  let U (a : G) := VacuumPlanarTuple T (Subtype.val ∘ e) a
  let p (a : G) : Set (U a) := {u | VacuumPlanarTupleRegular D u}
  let J (a : G) (u : U a) := VacuumBarePlanarHistory u.val.1
  let f (a : G) (u : U a) (h : J a u) :=
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e) a u h j
  let R := VacuumRegularPlanarCutoffHistory D hT e k
  let Omitted := VacuumOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k
  let q (a : G) (u : p a) := vacuumRegularPlanarTupleProject D T hT e a u
  let reg (u : R) := physicalVacuumPlanarCutoffRow D β ξ hT cut S O e
    u.1.1 u.1.2.1 u.1.2.2 u.2 j
  let om (a : G) (u : VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a) := f a u.1 u.2.1
  obtain ⟨M,hM,hf⟩ := habs.1
  have hF : Summable (fun i : Σ (a : G) (u : U a), J a u => ‖f i.1 i.2.1 i.2.2‖) :=
    (hM.of_nonneg_of_le (fun _ => norm_nonneg _) (hf j)).sigma_factor k
  let er := vacuumRegularPlanarCutoffHistory_fibreEquiv D hT e k
  let eo (a : G) := vacuumOmittedPlanarHistoryEquiv D (T := T) (Subtype.val ∘ e) a
  have hr₀ : Summable (fun i : R => ‖reg i‖) := ((habs.regular hT cut e).prod_factor j).sigma_factor k
  have ho : Summable (fun i : Omitted => ‖om i.1 i.2‖) := habs.omittedAt j k
  have hreg (a : G) (u : p a) :
      (∑' h : VacuumTorusTupleHistory (q a u).val, reg (er.symm ⟨a,u,h⟩)) =
        ∑' h : J a u.val, f a u.val h := by
    have hrow (h : VacuumTorusTupleHistory (q a u).val) : reg (er.symm ⟨a,u,h⟩) =
        physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a (q a u) h ⟨u,rfl⟩ j :=
      congrArg reg (vacuumPlanar_regular_fibre_symm_apply D hT e k a u h)
    exact (tsum_congr hrow).trans
      (physicalVacuumPlanarCutoff_historySum_eq_original D β ξ hT cut S O e a (q a u) ⟨u,rfl⟩ j)
  have hom (a : G) (i : Σ u : ((p a)ᶜ : Set (U a)), J a u.val) :
      om a ((eo a).symm i) = f a i.1.val i.2 :=
    vacuumPlanar_omitted_readout D (Subtype.val ∘ e) a (f a) i
  change (∑' i, reg i) + (∑' i : Omitted, om i.1 i.2) =
    ∑' i : VacuumFullPlanarCutoffHistory T (Subtype.val ∘ e) k, f i.1 i.2.1 i.2.2
  exact vacuumPlanar_merge_cutoff (G := G) (R := R) (U := U) (J := J) p
    (O := fun a => VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) a)
    (K := fun a u => VacuumTorusTupleHistory (q a u).val) er eo reg om f hr₀ ho hF hreg hom

end TiltedIsing.Impl.RG.Packet3

