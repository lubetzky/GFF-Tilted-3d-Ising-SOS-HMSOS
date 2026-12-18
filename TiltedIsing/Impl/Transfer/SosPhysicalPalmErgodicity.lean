-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionErgodicity
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionPalmGeometry
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDecoratedPalmAction

/-! # Ergodicity of the SOS physical reconstruction from its decorated Palm law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped Classical ENNReal
noncomputable section

variable {D : Type*} [MeasurableSpace D]

/-- The horizontal-face section keeps the full history decoration. -/
abbrev SosDecoratedPalmSample (D : Type*) :=
  {x : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D // x.1 ∈ physicalPalmSection}

/-- The diagonal anchor of a physical translation on the Palm section. -/
def sosDecoratedPalmAnchor (v : HexCoord) (x : SosDecoratedPalmSample D) : HexCoord :=
  physicalHorizontalAnchor x.val.1 (v + (1,1))

variable {μ : Measure (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D)}
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D) μ)
    (hbase : ∀ z x, (A.shift z x).1 = translatePlaneMatching (-z) x.1)

include hbase in
private theorem sosDecoratedPalm_shift_ref (v : HexCoord) (x : SosDecoratedPalmSample D) :
    (A.shift (sosDecoratedPalmAnchor v x) x.val).1 = physicalRerootMatching x.val.1 v := by
  rw [hbase, physicalRerootMatching,
    physicalHorizontalAnchor_root x.val.1 x.property.1 x.property.2]
  simp [sosDecoratedPalmAnchor]

/-- Reroot the matching and the whole SOS history at the same physical
face anchor. The second coordinate is carried by the given joint action. -/
def sosDecoratedPalmTranslate (v : HexCoord) (x : SosDecoratedPalmSample D) :
    SosDecoratedPalmSample D :=
  ⟨A.shift (sosDecoratedPalmAnchor v x) x.val, by
    rw [show (A.shift (sosDecoratedPalmAnchor v x) x.val).1 =
      physicalRerootMatching x.val.1 v from sosDecoratedPalm_shift_ref A hbase v x]
    exact physicalPalmSection_reroot_stable x.val.1 x.property v⟩

private theorem sosDecoratedPalmTranslate_zero (x : SosDecoratedPalmSample D) :
    sosDecoratedPalmTranslate A hbase 0 x = x := by
  apply Subtype.ext
  change A.shift (physicalHorizontalAnchor x.val.1 (0+(1,1))) x.val = x.val
  rw [zero_add, physicalHorizontalAnchor_root x.val.1 x.property.1 x.property.2]
  change A.shift (0,0) x.val = x.val
  rw [A.shift_zero]
  rfl

private theorem sosDecoratedPalmTranslate_add (v w : HexCoord) (x : SosDecoratedPalmSample D) :
    sosDecoratedPalmTranslate A hbase v (sosDecoratedPalmTranslate A hbase w x) =
      sosDecoratedPalmTranslate A hbase (v+w) x := by
  apply Subtype.ext
  let b := sosDecoratedPalmAnchor w x
  let a := sosDecoratedPalmAnchor v (sosDecoratedPalmTranslate A hbase w x)
  have ha : a = sosDecoratedPalmAnchor (v+w) x - b := by
    change physicalHorizontalAnchor (A.shift b x.val).1 (v+(1,1)) = _
    rw [sosDecoratedPalm_shift_ref A hbase w x,
      physicalHorizontalAnchor_reroot x.val.1 w v x.property.1 x.property.2]
    rfl
  change A.shift a (A.shift b x.val) = A.shift (sosDecoratedPalmAnchor (v+w) x) x.val
  rw [← show A.shift (a+b) x.val = A.shift a (A.shift b x.val) by rw [A.shift_add]; rfl,
    ha, sub_add_cancel]

private theorem sosDecoratedPalmAnchor_measurable (v : HexCoord) :
    Measurable (sosDecoratedPalmAnchor (D := D) v) := by
  let f (x : SosDecoratedPalmSample D) : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ physicalPalmSection} :=
    ⟨x.val.1, x.property⟩
  have hf0 : Measurable (fun x : SosDecoratedPalmSample D => x.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hf : Measurable f := hf0.subtype_mk
  have ha := measurable_physicalHorizontalAnchor_on_graph_section physicalPalmSection
    (fun (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) hx => hx.1) (v+(1,1))
  change Measurable ((fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
    M ∈ physicalPalmSection} => physicalHorizontalAnchor x.val (v+(1,1))) ∘ f)
  exact ha.comp hf

private theorem sosDecoratedPalmTranslate_measurable (v : HexCoord) :
    Measurable (sosDecoratedPalmTranslate A hbase v) := by
  have ht : Measurable (fun p : HexCoord × (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D) => A.shift p.1 p.2) :=
    measurable_from_prod_countable_right (fun k => (A.shift k).measurable)
  exact (ht.comp ((sosDecoratedPalmAnchor_measurable v).prodMk measurable_subtype_coe)).subtype_mk

private def sosDecoratedPalmEquiv (v : HexCoord) :
    SosDecoratedPalmSample D ≃ᵐ SosDecoratedPalmSample D where
  toFun := sosDecoratedPalmTranslate A hbase v
  invFun := sosDecoratedPalmTranslate A hbase (-v)
  left_inv x := by
    rw [sosDecoratedPalmTranslate_add, neg_add_cancel, sosDecoratedPalmTranslate_zero]
  right_inv x := by
    rw [sosDecoratedPalmTranslate_add, add_neg_cancel, sosDecoratedPalmTranslate_zero]
  measurable_toFun := sosDecoratedPalmTranslate_measurable A hbase v
  measurable_invFun := sosDecoratedPalmTranslate_measurable A hbase (-v)

private theorem sosDecoratedPalm_orbits (x y : SosDecoratedPalmSample D) :
    (∃ k : HexCoord, A.shift k x.val = y.val) ↔
      ∃ v : HexCoord, sosDecoratedPalmTranslate A hbase v x = y := by
  constructor
  · rintro ⟨k, hk⟩
    have hm := (hbase k x.val).symm.trans (congrArg Prod.fst hk)
    have hroot : x.val.1.val (blackVertex k) = 2 := by
      have hh := y.property.2
      rw [← hm] at hh
      simpa [translatePlaneMatching, translateHex, blackVertex] using hh
    obtain ⟨z, hz⟩ := physicalHorizontalAnchor_surjective x.val.1 x.property.1 k hroot
    refine ⟨z-(1,1), Subtype.ext ?_⟩
    change A.shift (physicalHorizontalAnchor x.val.1 (z-(1,1)+(1,1))) x.val = y.val
    simpa only [sub_add_cancel, hz] using hk
  · rintro ⟨v, hv⟩
    exact ⟨sosDecoratedPalmAnchor v x, congrArg Subtype.val hv⟩

/-- The decoded SOS triple is ergodic when reconstructed as an
equivariant factor of the ergodic diagonal history law on the actual
horizontal-face section. The orbit comparison is proved for the full
decoration by the geometric anchor, §6.4 [`sec:sos-physical-limit`]. -/
theorem sosPhysicalTriple_ergodic_of_decoratedPalm [IsProbabilityMeasure μ]
    (decode : SosDecoratedPalmSample D → SosPhysicalTriple) (hd : Measurable decode)
    (hcov : ∀ v, ∀ᵐ x ∂μ.comap ((↑) : SosDecoratedPalmSample D → _),
      decode (sosDecoratedPalmTranslate A hbase v x) = sosPhysicalTripleShift v (decode x))
    (c : ℝ≥0∞) (E : Set SosPhysicalTriple) (hE : MeasurableSet E)
    (hinv : ∀ v, sosPhysicalTripleShift v ⁻¹' E = E) :
    (c • (μ.comap ((↑) : SosDecoratedPalmSample D → _)).map decode) E = 0 ∨
      (c • (μ.comap ((↑) : SosDecoratedPalmSample D → _)).map decode) Eᶜ = 0 := by
  let S : Set (TiltedIsing.Impl.Dimers.PlaneHoneycombMatching × D) := Prod.fst ⁻¹' physicalPalmSection
  have hS : MeasurableSet S := physicalPalmSection_measurable.preimage measurable_fst
  let P := sosDecoratedPalmEquiv A hbase
  have hz : P (0,0) = MeasurableEquiv.refl (SosDecoratedPalmSample D) := by
    apply MeasurableEquiv.ext
    funext x
    exact sosDecoratedPalmTranslate_zero A hbase x
  have hadd (v w : HexCoord) : P (v+w) = (P w).trans (P v) := by
    apply MeasurableEquiv.ext
    funext x
    exact (sosDecoratedPalmTranslate_add A hbase v w x).symm
  have hi (v : HexCoord) : P v ⁻¹' (decode ⁻¹' E) =ᵐ[
      μ.comap ((↑) : SosDecoratedPalmSample D → _)] decode ⁻¹' E := by
    filter_upwards [hcov v] with x hx
    change (decode (sosDecoratedPalmTranslate A hbase v x) ∈ E) = (decode x ∈ E)
    rw [hx]
    exact propext (Set.ext_iff.mp (hinv v) (decode x))
  obtain h | h := physical_reconstruction_palm_section_ergodic A S hS P hz hadd
    (decode ⁻¹' E) (hd hE) hi (sosDecoratedPalm_orbits A hbase)
  · left
    rw [Measure.smul_apply, Measure.map_apply hd hE]
    exact (congrArg (c • ·) h).trans (smul_zero c)
  · right
    rw [Measure.smul_apply, Measure.map_apply hd hE.compl, Set.preimage_compl]
    exact (congrArg (c • ·) h).trans (smul_zero c)

end
end TiltedIsing.Impl.Transfer
end
