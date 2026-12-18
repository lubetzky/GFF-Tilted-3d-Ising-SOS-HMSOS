-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodizedObservation

/-! # Geometric translation of the complete wrapping marks -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Translate one full datum in sorting coordinates. -/
def hmsosPeriodicDefectDatumSpatialShift {n Θ₁ Θ₂ : ℕ+} (p : HexCoord)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) : HmsosLocalDefectDatum n Θ₁ Θ₂ :=
  ⟨d.support.image (fun x => x - QuotientAddGroup.mk p),
    fun c => d.spinChange (c + (p.1,p.2,0))⟩

private theorem spatialDatum_commonShift {n Θ₁ Θ₂ : ℕ+} (p : HexCoord) (k : ℤ)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) :
    hmsosPeriodicDefectDatumSpatialShift p (hmsosTranslateDefectDatum k d) =
      hmsosTranslateDefectDatum k (hmsosPeriodicDefectDatumSpatialShift p d) := by
  apply congrArg₂ HmsosLocalDefectDatum.mk
  · change ((hmsosTranslateDefectSupport k d.support).image _) =
        hmsosTranslateDefectSupport k (d.support.image _)
    simp only [hmsosTranslateDefectSupport, Finset.image_image]
    have he (x : TransverseTorus n Θ₁ Θ₂) :
        (x - QuotientAddGroup.mk (k,k)) - QuotientAddGroup.mk p =
          (x - QuotientAddGroup.mk p) - QuotientAddGroup.mk (k,k) := by abel
    ext x
    simp only [Finset.mem_image, Function.comp_apply, he]
  · funext c
    change d.spinChange (c + (p.1,p.2,0) + (k,k,k)) =
      d.spinChange (c + (k,k,k) + (p.1,p.2,0))
    congr 1
    abel

/-- Translate the whole list by a spatial vector, retaining its
common-lift equivalence and its full periodic spin-change functions. -/
def hmsosPeriodicDefectListSpatialShift {n Θ₁ Θ₂ : ℕ+} (p : HexCoord)
    (L : HmsosLocalDefectList n Θ₁ Θ₂) : HmsosLocalDefectList n Θ₁ Θ₂ :=
  Quotient.lift (fun F => Quotient.mk _ (F.image (hmsosPeriodicDefectDatumSpatialShift p)))
    (by
      rintro F G ⟨k,rfl⟩
      apply Quotient.sound
      refine ⟨k,?_⟩
      simp only [hmsosTranslateDefectList, Finset.image_image]
      apply Finset.image_congr
      intro d _
      exact (spatialDatum_commonShift p k d).symm) L

private theorem seed_spatialShift (n Θ₁ Θ₂ : ℕ+) (p : HexCoord) (C : Finset Cube) (c : Cube) :
    hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ (C.image (fun b => b - (p.1,p.2,0))) c =
      hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ C (c + (p.1,p.2,0)) := by
  apply Bool.decide_congr
  constructor
  · rintro ⟨b,hb,u,hu⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨a,ha,u,?_⟩
    rw [← hu]
    ext <;> simp [quotientTranslateCube] <;> ring
  · rintro ⟨b,hb,u,hu⟩
    refine ⟨b-(p.1,p.2,0), Finset.mem_image.mpr ⟨b,hb,rfl⟩,u,?_⟩
    calc
      _ = quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) u b - (p.1,p.2,0) := by
        ext <;> simp [quotientTranslateCube] <;> ring
      _ = c := by rw [hu, add_sub_cancel_right]

/-- Translate a finite presentation while retaining every period label. -/
@[reducible] def hmsosPeriodicListCodeSpatialShift (p : HexCoord) (code : HmsosPeriodicListCode) :
    HmsosPeriodicListCode :=
  ⟨code.1, code.2.1, code.2.2.1, code.2.2.2.image (fun d =>
    (d.1.image (fun x => x - QuotientAddGroup.mk p),
      d.2.image (fun c => c - (p.1,p.2,0))))⟩

private def spatialDecoded (p : HexCoord)
    (d : Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂) :
    Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂ :=
  ⟨d.1, d.2.1, d.2.2.1, hmsosPeriodicDefectListSpatialShift p d.2.2.2⟩

private theorem decode_spatialCode (p : HexCoord) (code : HmsosPeriodicListCode) :
    hmsosDecodePeriodicList (hmsosPeriodicListCodeSpatialShift p code) =
      spatialDecoded p (hmsosDecodePeriodicList code) := by
  rcases code with ⟨n,a,b,F⟩
  apply congrArg (fun L : HmsosLocalDefectList n a b =>
    (⟨n,a,b,L⟩ : Σ n : ℕ+, Σ a : ℕ+, Σ b : ℕ+, HmsosLocalDefectList n a b))
  apply congrArg (Quotient.mk _)
  let f (d : Finset (TransverseTorus n a b) × Finset Cube) :=
    (d.1.image (fun x => x - QuotientAddGroup.mk p), d.2.image (fun c => c - (p.1,p.2,0)))
  change (F.image f).image (hmsosDecodePeriodicMark n a b) =
    (F.image (hmsosDecodePeriodicMark n a b)).image (hmsosPeriodicDefectDatumSpatialShift p)
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro d _
  apply congrArg₂ HmsosLocalDefectDatum.mk rfl
  funext c
  exact seed_spatialShift n a b p d.2 c

/-- The wrapping branch carries a genuine spatial readout translation:
the periods are retained, and all translated seeds decode to the
translated complete list. -/
def hmsosPeriodicCommonListSpatialShift (p : HexCoord) (L : HmsosPeriodicCommonList) :
    HmsosPeriodicCommonList :=
  Quotient.lift (fun c => Quotient.mk _ (hmsosPeriodicListCodeSpatialShift p c))
    (fun a b h => (hmsosPeriodicCommonList_eq_iff _ _).2 (by
      change hmsosDecodePeriodicList a = hmsosDecodePeriodicList b at h
      rw [decode_spatialCode, decode_spatialCode, h])) L

/-- A spatial translation of a wrapping code commutes with full decoding,
including the dependent period labels (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPeriodicCommonListDecode_spatialShift (p : HexCoord)
    (L : HmsosPeriodicCommonList) :
    hmsosPeriodicCommonListDecode (hmsosPeriodicCommonListSpatialShift p L) =
      ⟨(hmsosPeriodicCommonListDecode L).1, (hmsosPeriodicCommonListDecode L).2.1,
        (hmsosPeriodicCommonListDecode L).2.2.1,
        hmsosPeriodicDefectListSpatialShift p (hmsosPeriodicCommonListDecode L).2.2.2⟩ := by
  induction L using Quotient.inductionOn with
  | h c => exact decode_spatialCode p c

/-- Wrapping marks obey the spatial group law with the periods fixed. -/
theorem hmsosPeriodicCommonListSpatialShift_add (p q : HexCoord) (L : HmsosPeriodicCommonList) :
    hmsosPeriodicCommonListSpatialShift p (hmsosPeriodicCommonListSpatialShift q L) =
      hmsosPeriodicCommonListSpatialShift (p + q) L := by
  induction L using Quotient.inductionOn with
  | h code =>
    rcases code with ⟨n, a, b, F⟩
    apply congrArg (fun D => (Quotient.mk _ ⟨n, a, b, D⟩ : HmsosPeriodicCommonList))
    change (F.image _).image _ = F.image _
    rw [Finset.image_image]
    apply Finset.image_congr
    intro d _
    apply Prod.ext
    · simp only [Function.comp_apply, Finset.image_image, QuotientAddGroup.mk_add]
      apply Finset.image_congr
      intro x _
      change (x - QuotientAddGroup.mk q) - QuotientAddGroup.mk p =
        x - (QuotientAddGroup.mk p + QuotientAddGroup.mk q)
      abel
    · simp only [Function.comp_apply, Finset.image_image]
      apply Finset.image_congr
      intro c _
      change (c - (q.1,q.2,0)) - (p.1,p.2,0) = c - ((p + q).1,(p + q).2,0)
      ext <;> simp <;> ring

@[simp] theorem hmsosPeriodicCommonListSpatialShift_zero (L : HmsosPeriodicCommonList) :
    hmsosPeriodicCommonListSpatialShift 0 L = L := by
  induction L using Quotient.inductionOn with
  | h code =>
    rcases code with ⟨n, a, b, F⟩
    apply congrArg (fun D => (Quotient.mk _ ⟨n, a, b, D⟩ : HmsosPeriodicCommonList))
    change F.image _ = F
    refine Eq.trans (Finset.image_congr (g := id) ?_) Finset.image_id
    intro d _
    apply Prod.ext
    · simp
    · change d.2.image (fun c => c - (0 : Cube)) = d.2
      simp

end
end TiltedIsing.Impl.Transfer
end
