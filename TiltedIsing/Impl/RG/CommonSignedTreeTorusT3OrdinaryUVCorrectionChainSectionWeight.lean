-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainAddressEquiv
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainPhysicalFibre
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # Signed weights on the original addresses of the finite correction section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- Read a finite reciprocal section coordinate in the original plane. -/
@[expose] def physicalT3CorrectionSectionCoord {m : ℕ} {V : Finset Pt}
    (ix : Fin m ≃ JetLeg × V) (i : Fin m) : JetLeg × Pt := ((ix i).1,(ix i).2.val)

theorem physicalT3CorrectionSectionCoord_injective {m : ℕ} {V : Finset Pt}
    (ix : Fin m ≃ JetLeg × V) : Function.Injective (physicalT3CorrectionSectionCoord ix) := by
  intro i j h
  exact ix.injective (Prod.ext (congrArg (fun x : JetLeg × Pt => x.1) h) (Subtype.ext (congrArg (fun x : JetLeg × Pt => x.2) h)))

/-- The original tested quartic and the four Neumann chain summands
labelled by their actual receiving slots. -/
@[expose] noncomputable def physicalT3SectionChainSummand [LinearOrder FieldOccurrence]
    {m n : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) {output : Fin 4 → Fin m}
    (r : PhysicalT3ChainLengths n)
    (b : PhysicalT3ChainAssignment (fun i => decide ((ix i).1.1.val % 2 = 0)) output r.val)
    (test : Fin 4 → Fin m → ℂ) (K : Finset FieldOccurrence → ℂ) (u z : ℂ) : ℂ :=
  let coord := physicalT3CorrectionSectionCoord ix
  let R := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K O.shell.p)
  let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
  let J := vacuumPlanarSpatial_windowCompensator P V ix
  u * z^n * (R 4 (Prod.fst ∘ coord ∘ b.start) (Prod.snd ∘ coord ∘ b.start) *
    ∏ l, physicalT3NeumannChainWeight C J (decide ((ix (b.start l)).1.1.val % 2 = 0))
      (test l) (r.val l) (b.start l) (b.path l))

/-- The tested native coefficient on the original finite correction
address, with the quartic tagged by `u` and the compensator by `z`. -/
@[expose] noncomputable def physicalT3SectionCorrectionWeight [LinearOrder FieldOccurrence]
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {V : Finset Pt} (ix : Fin m ≃ JetLeg × V) (output : Fin 4 → Fin m)
    (test : Fin 4 → Fin m → ℂ) (K : Finset FieldOccurrence → ℂ) (u z : ℂ)
    {F : PhysicalT3PlaneShellCutoff} {k : ℕ} (a : PhysicalT3TaggedCorrectionAddress F k) : ℂ :=
  let ext := physicalT3_chainAddress_external (physicalT3CorrectionSectionCoord ix) output a
  let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
  let R := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K O.shell.p)
  let Q := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
  let U : SourceWord → Raw := fun _ d b x =>
    (if d = 4 then u * R d b x else 0) + (if d = 2 then z * Q.value d b x else 0)
  (∏ l, test l (output l)) *
    physicalT3ProductionVertexWeight a.1.val.mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) a.2.2

/-- A supported original address contributes exactly one labelled share
of its reference chain summand. -/
theorem physicalT3_sectionCorrectionWeight_eq_of_realizes [LinearOrder FieldOccurrence]
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {V : Finset Pt} (ix : Fin m ≃ JetLeg × V) (output : Fin 4 → Fin m)
    (test : Fin 4 → Fin m → ℂ) (K : Finset FieldOccurrence → ℂ) (u z : ℂ)
    {F : PhysicalT3PlaneShellCutoff} {k : ℕ} (a : PhysicalT3TaggedCorrectionAddress F k)
    (b : PhysicalT3ChainPlacements (fun i => decide ((ix i).1.1.val % 2 = 0)) output (k+1))
    (hs : PhysicalT3ChainAddressSupport (physicalT3CorrectionSectionCoord ix) output a)
    (h : PhysicalT3ChainRealizes (physicalT3CorrectionSectionCoord ix) a.1.property.2.2
      a.1.val.family (F := F) a.2.2 a.2.1.val b) :
    physicalT3SectionCorrectionWeight P O ix output test K u z a =
      physicalT3SectionChainSummand P O V ix b.1 b.2.1 test K u z /
        (Fintype.card (PhysicalT3LabelledCorrectionOrbit b.1.val (k+1)) : ℂ) := by
  let coord := physicalT3CorrectionSectionCoord ix
  let c (i : Fin m) := decide ((ix i).1.1.val % 2 = 0)
  let n := k+1
  let g := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
  let R := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K O.shell.p)
  let Q := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
  let U : SourceWord → Raw := fun _ d b x =>
    (if d = 4 then u * R d b x else 0) + (if d = 2 then z * Q.value d b x else 0)
  have aux {q t : ℕ} (hq : q = n) (ht : t = 4)
      (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t))
      (v : PhysicalT3ProductionVertex a [] (F.internal q)) (tag : Fin (n+1))
      (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
      (h : PhysicalT3ChainRealizes coord ht a (F := F) v tag b) :
      let ext (i : Fin t) := coord (output (Fin.cast ht i))
      (∀ i, mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) →
      (∏ l, test l (output l)) * physicalT3ProductionVertexWeight mask g U
          (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
        physicalT3SectionChainSummand P O V ix b.1 b.2.1 test K u z /
          (Fintype.card (PhysicalT3LabelledCorrectionOrbit b.1.val n) : ℂ) := by
    subst q
    subst t
    intro ext hm
    rcases h with ⟨_,e,σ,τ,hd,hB,hW,hE,hpair,hword,hfull⟩
    let edge := physicalT3ChainLinkOrder b.1
    let value := physicalT3ChainSlotValue b.1.val (c ∘ b.2.1.start) b.2.1.start b.2.1.path
    let full := coord ∘ value ∘ physicalT3ChainGroupedSlots (c ∘ b.2.1.start) edge
    have hcolor : c ∘ b.2.1.start = c ∘ output := b.2.1.start_color
    have hgroup : full = coord ∘ physicalT3ChainCoordinates b := by
      change (coord ∘ physicalT3ChainSlotValue _ _ _ _ ∘ physicalT3ChainGroupedSlots _ _) = _
      rw [hcolor]
      rfl
    have hword' (i : Fin (n+1)) (j : Fin (a.words i).length) :
        e ((a.words i).get j) = physicalT3ChainChildOrder (c ∘ b.2.1.start) edge b.2.2
          ⟨i,Fin.cast (hd i) j⟩ := by
      rw [hcolor]
      exact hword i j
    have hz : v.2.2.1.val = (fun i : Fin (n+n) => full (e (Fin.castAdd 4 i))) := by
      rw [hgroup]
      funext j
      have hh := congrFun hfull (Fin.castAdd 4 j)
      simp only [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply] at hh
      exact hh
    have hext : (fun l : Fin 4 => full (Fin.natAdd (n+n) l)) = ext := by
      rw [hgroup]
      exact funext fun l => congrArg coord (physicalT3_chainCoordinates_receiving b l)
    have hm' (i : Fin (n+1)) :
        mask i (Prod.fst ∘ physicalT3PlaneChildWord
          (Prod.fst ∘ fun l => full (Fin.natAdd (n+n) l))
          (Prod.snd ∘ fun l => full (Fin.natAdd (n+n) l)) v i) := by
      rw [hext]
      exact hm i
    have htest (l : Fin 4) :
        value (physicalT3ChainReceivingSlot b.1.val (c ∘ b.2.1.start) l) = output l :=
      (physicalT3_chainSlotValue_moving _ _ _ _ _ _).trans (b.2.1.receives l)
    have hweight := physicalT3_sectionNeumann_nativeWeight_of_groupedLabels P O V ix b.1.val b.1.property
      b.2.1.start b.2.1.path test K u z edge b.2.2 a hd F v e σ τ
      hB hW hE hpair mask b.2.1.colors hword' hz hm'
    have hupper : (∏ l, test l (value (physicalT3ChainReceivingSlot b.1.val (c ∘ b.2.1.start) l))) =
        ∏ l, test l (output l) := Finset.prod_congr rfl fun l _ => congrArg (test l) (htest l)
    change _ * physicalT3ProductionVertexWeight mask g U
      (Prod.fst ∘ fun l => full (Fin.natAdd (n+n) l))
      (Prod.snd ∘ fun l => full (Fin.natAdd (n+n) l)) v = _ at hweight
    rw [hext] at hweight
    -- Move the common tag past the orbit denominator.
    rw [physicalT3SectionChainSummand, mul_div_assoc]
    exact hupper ▸ hweight
  exact aux a.1.property.2.1 a.1.property.2.2 _ _ _ _ h hs.2.1

end TiltedIsing.Impl.RG.Packet3
