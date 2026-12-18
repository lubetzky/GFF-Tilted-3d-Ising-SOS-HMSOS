-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionColorSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Colour support of arbitrary-order native quartic corrections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

/-- Colour on each half of a selected pair and on the two slots of each
quadratic child. These are the local conditions for transporting a single
colour along a correction chain. The ordered pairs come from the deletion
history even if several physical labels coincide. -/
@[expose] def physicalT3QuarticCorrectionColorSupport
    {n q : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n+1))
    (α : Fin 4 → JetLeg) (x : Fin 4 → Pt) : Prop :=
  (∀ ij ∈ (contractionHistoryBlack v.2.2.2.2.val).zip
      (contractionHistoryWhite v.2.2.2.2.val),
    (v.2.2.1.val (Fin.castAdd q ij.1)).1.1.val % 2 = 0 ∧
    (v.2.2.1.val (Fin.natAdd q ij.2)).1.1.val % 2 = 1) ∧
  (∀ i ≠ tag, ∀ j k : Fin (a.words i).length, j ≠ k →
    (physicalT3PlaneChildWord α x v i j).1.1.val % 2 ≠
    (physicalT3PlaneChildWord α x v i k).1.1.val % 2)

private theorem parity_ne_of_quadratic
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (b : Fin 2 → JetLeg) (y : Fin 2 → Pt)
    (h : (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2 b y ≠ 0)
    (j k : Fin 2) (hjk : j ≠ k) : (b j).1.val % 2 ≠ (b k).1.val % 2 := by
  obtain ⟨_, w, η, π, hπ⟩ := physicalT3_compensatingJet_support P p b y h
  let a := jetQuadraticWord w (η.elim JetMultiIndex.zero JetMultiIndex.unit)
  have hj : b j = a (π.symm j) := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hπ (π.symm j)
  have hk : b k = a (π.symm k) := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hπ (π.symm k)
  have hne := π.symm.injective.ne hjk
  generalize π.symm j = u at hj hne
  generalize π.symm k = v at hk hne
  rw [hj, hk]
  fin_cases u <;> fin_cases v <;> try contradiction
  · change 2 * w.val % 2 ≠ (2 * w.val + 1) % 2
    omega
  · change (2 * w.val + 1) % 2 ≠ 2 * w.val % 2
    omega

private theorem zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ)
    (l : List α) (m : List β) :
    List.zipWith f l m = (l.zip m).map (fun ij => f ij.1 ij.2) := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a l ih =>
    cases m with
    | nil => rfl
    | cons b m => rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, ih]

/-- The signed native weight at every correction order is supported on
colour-preserving paths. A wrong-colour selected pair kills its covariance.
A same-colour quadratic child kills its localized compensating coefficient.
The cut, masks, tagged primitive and receiving permutation are arbitrary. -/
theorem physicalT3_taggedQuartic_weight_eq_zero_of_not_colorSupport
    {n q : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup)
    (R : Raw) (α : Fin 4 → JetLeg) (x : Fin 4 → Pt) (u z : ℂ)
    (h : ¬ physicalT3QuarticCorrectionColorSupport v tag α x) :
    let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    let J := (JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)).value
    let U : SourceWord → Raw := fun _ k b y =>
      (if k = 4 then u * R k b y else 0) + (if k = 2 then z * J k b y else 0)
    physicalT3ProductionVertexWeight mask g U α x v = 0 := by
  intro g J U
  by_contra hweight
  let C := jetKernelOneStepCovariance g v.2.2.1.val
  let H := v.2.2.2.2.val
  let occ := physicalT3PlaneOccurrences α x v
  let K := sourceRGRawMaskedInput a mask (fun i => U (subword [] v.1 i))
  have hw : physicalT3CutoffVertexFactor [] v.1 v.2.1 *
      (jetKernelOneStepDatumNormalization a *
        (jetKernelOneStepInputProduct a K occ *
          renormalizedVertexBBFChannel a C v.2.2.2.1.val H)) ≠ 0 := hweight
  have hinput := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).2).2).1
  have hchannel := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).2).2).2
  have hres := (physicalT3_taggedQuartic_pairs_and_residual_of_childDegrees a tag hlen
    v.2.2.2.1.property).2
  rw [physicalT3_correctionChannel_eq_selected_of_allPairs _ _ _ _ hres] at hchannel
  have hcov := (mul_ne_zero_iff.mp hchannel).2
  apply h
  constructor
  · intro ij hij
    rw [jetKernelOneStep_history_covariance_slots, zipWith_eq_map_zip] at hcov
    have hc : C ij.1 ij.2 ≠ 0 := by
      intro hz
      exact hcov (List.prod_eq_zero (List.mem_map.mpr ⟨ij, hij, hz⟩))
    have hpair : (v.2.2.1.val (Fin.castAdd q ij.1)).1.1.val % 2 = 0 ∧
        (v.2.2.1.val (Fin.natAdd q ij.2)).1.1.val % 2 = 1 ∧
        infraredLabelFlavor (v.2.2.1.val (Fin.castAdd q ij.1)).1.1 =
          infraredLabelFlavor (v.2.2.1.val (Fin.natAdd q ij.2)).1.1 := by
      by_contra hpair
      exact hc (ite_eq_right hpair)
    exact ⟨hpair.1, hpair.2.1⟩
  · intro i hi j k hjk
    let word := physicalT3PlaneChildWord α x v i
    have hk : K i (Prod.fst ∘ word) (Prod.snd ∘ word) ≠ 0 := by
      intro hz
      exact hinput (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    have hu : U (subword [] v.1 i) (a.words i).length
        (Prod.fst ∘ word) (Prod.snd ∘ word) ≠ 0 := by
      intro hz
      apply hk
      simp [K, sourceRGRawMaskedInput, hz]
    have hlen₂ : (a.words i).length = 2 := by simpa [hi] using hlen i
    have localSupport (m : ℕ) (hm : m = 2) (w : Fin m → JetLeg × Pt)
        (hU : U [] m (Prod.fst ∘ w) (Prod.snd ∘ w) ≠ 0)
        (r s : Fin m) (hrs : r ≠ s) : (w r).1.1.val % 2 ≠ (w s).1.1.val % 2 := by
      subst m
      have hJ : J 2 (Prod.fst ∘ w) (Prod.snd ∘ w) ≠ 0 := by
        intro hz
        exact hU (by simp [U, hz])
      exact parity_ne_of_quadratic P O.shell.p (Prod.fst ∘ w) (Prod.snd ∘ w) hJ r s hrs
    exact localSupport _ hlen₂ word hu j k hjk

/-- On a finite native correction cut the physical signed sum is
unchanged after filtering to the colour-preserving addresses. -/
theorem physicalT3_taggedQuartic_finiteContraction_eq_colorSupport_sum
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup)
    (R : Raw) (α : Fin 4 → JetLeg) (x : Fin 4 → Pt) (u z : ℂ) :
    let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    let J := (JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)).value
    let U : SourceWord → Raw := fun _ k b y =>
      (if k = 4 then u * R k b y else 0) + (if k = 2 then z * J k b y else 0)
    physicalT3FiniteNativeContraction a [] S mask g U α x =
      ∑ v ∈ Finset.univ.filter (fun v : PhysicalT3ProductionVertex a [] S =>
        physicalT3QuarticCorrectionColorSupport v tag α x),
        physicalT3ProductionVertexWeight mask g U α x v := by
  intro g J U
  have heven (i : Fin (n+1)) : Even (a.words i).length := by
    rw [hlen]
    split_ifs <;> decide
  rw [physicalT3FiniteNativeContraction_eq_productionSum a heven, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs with h
  · rfl
  · exact physicalT3_taggedQuartic_weight_eq_zero_of_not_colorSupport v tag hlen
      mask O P R α x u z h

end TiltedIsing.Impl.RG.Packet3
