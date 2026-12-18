-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelStatement
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationGlue
import TiltedIsing.Impl.Sos.PlanarHistoryLiftAlignment
import TiltedIsing.Impl.Lozenge.GeometryMixedFamilyTransport

/-! # Transport of the full planar radius kernel on aligned columns -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

private theorem bondColumns_near_support (D : Finset Square) (b : Bond)
    (h : squareOfCube b.1 ∈ D ∨ squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∈ D) :
    squareOfCube b.1 ∈ nbhd2 (D : Set Square) ∧
      squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∈ nbhd2 (D : Set Square) := by
  have hnear {x y : Square} (hx : x ∈ D) (hxy : sqStarDist y x ≤ 2) :
      y ∈ nbhd2 (D : Set Square) :=
    (sInf_le ⟨x, hx, rfl⟩ :
      sqStarDistToSet y (D : Set Square) ≤ (sqStarDist y x : WithTop ℕ)).trans
        (WithTop.coe_le_coe.mpr hxy)
  have hz (x : Square) : sqStarDist x x ≤ 2 := by simp [sqStarDist_eq_supDist]
  rcases b with ⟨c, i⟩
  have hf : sqStarDist (squareOfCube (c + TiltedIsing.unitVec i)) (squareOfCube c) ≤ 2 := by
    fin_cases i <;> simp [sqStarDist_eq_supDist, squareOfCube,
      TiltedIsing.unitVec, Prod.add_def]
  have hb : sqStarDist (squareOfCube c) (squareOfCube (c + TiltedIsing.unitVec i)) ≤ 2 := by
    fin_cases i <;> simp [sqStarDist_eq_supDist, squareOfCube,
      TiltedIsing.unitVec, Prod.add_def]
  rcases h with h | h
  · exact ⟨hnear h (hz _), hnear h hf⟩
  · exact ⟨hnear h hb, hnear h (hz _)⟩

/-- The isolated energy uses only the full columns in the footprint
two-neighbourhood. Bonds away from the changed cubes have zero excess. -/
theorem hmsosPlanarMarkExcess_eq_of_columnAgreement
    (φ ψ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : d.2.image squareOfCube = d.1)
    (hcol : ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → φ.spin c = ψ.spin c) :
    hmsosPlanarMarkExcess φ d = hmsosPlanarMarkExcess ψ d := by
  unfold hmsosPlanarMarkExcess
  apply tsum_congr
  intro b
  by_cases hb : b.1 ∈ d.2 ∨ b.1 + TiltedIsing.unitVec b.2 ∈ d.2
  · have hn := bondColumns_near_support d.1 b
      (hb.imp (fun h => hd ▸ Finset.mem_image_of_mem squareOfCube h)
        (fun h => hd ▸ Finset.mem_image_of_mem squareOfCube h))
    simp only [sosLocalityBondWeight, hmsosPlanarMarkedSpin, hcol _ hn.1, hcol _ hn.2]
    rfl
  · obtain ⟨hb₀, hb₁⟩ := not_or.mp hb
    simp [sosLocalityBondWeight, hmsosPlanarMarkedSpin, hb₀, hb₁]

private theorem pattern_eq_of_columnAgreement (φ ψ : PlanarFootprintReference)
    (D : Finset Square)
    (hcol : ∀ c, squareOfCube c ∈ nbhd2 (D : Set Square) → φ.spin c = ψ.spin c) :
    footprintStackPattern φ.spin D = footprintStackPattern ψ.spin D := by
  have h := footprintStackPattern_eq_of_shifted_columns ψ.spin φ.spin 0 D
  have hzero : diagonalShiftSupport 0 D = D := by
    simp [diagonalShiftSupport, show ((0, 0) : Square) = 0 from rfl]
  rw [hzero] at h
  apply h
  intro z hz
  have hz' : z ∈ nbhd2 (D : Set Square) := by
    rw [← footprintStackNeighborhood_coe]
    exact hz
  have he : column φ.spin z = column ψ.spin z := by
    funext t
    exact hcol (z.1,z.2,t) hz'
  simp only [Prod.mk_zero_zero, add_zero, sub_zero]
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  exact congrArg charge he

private def radiusGasTransport (φ ψ : PlanarFootprintReference)
    (o : HexVertex) (r : ℕ)
    (h : ∀ F : HmsosPlanarRadiusGasState φ o r, ∀ d ∈ F.val,
      ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → φ.spin c = ψ.spin c)
    (F : HmsosPlanarRadiusGasState φ o r) : HmsosPlanarRadiusGasState ψ o r :=
  ⟨F.val, (fun d hd =>
      hmsosPlanarMarkAdmissible_of_columnAgreement ψ φ d (F.property.1 d hd)
        (fun c hc => (h F d hd c hc).symm)),
    F.property.2.1, fun d hd t ht =>
      F.property.2.2 d hd t (pattern_eq_of_columnAgreement φ ψ d.1 (h F d hd) ▸ ht)⟩

private theorem planarRadiusKernel_eq_of_equiv
    (β : ℝ) (φ ψ : PlanarFootprintReference) (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r)
    (hweight : ∀ F, hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F))
    (hread : ∀ F, hmsosPlanarRadiusGasObservation φ o r A F =
      hmsosPlanarRadiusGasObservation ψ o r A (e F)) :
    hmsosPlanarRadiusKernel β φ A o r = hmsosPlanarRadiusKernel β ψ A o r := by
  unfold hmsosPlanarRadiusKernel
  have hZ : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) =
      ∑' F, hmsosPlanarRadiusGasWeight β ψ o r F := by
    simp_rw [hweight]
    exact e.tsum_eq (hmsosPlanarRadiusGasWeight β ψ o r)
  rw [hZ]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul, hweight, hread]
  exact e.tsum_eq (fun F => hmsosPlanarRadiusGasWeight β ψ o r F *
    Measure.dirac (hmsosPlanarRadiusGasObservation ψ o r A F) E)

private theorem radiusGasEquiv_of_columnAgreement
    (β : ℝ) (φ ψ : PlanarFootprintReference) (o : HexVertex) (r : ℕ)
    (hφ : ∀ F : HmsosPlanarRadiusGasState φ o r, ∀ d ∈ F.val,
      ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → φ.spin c = ψ.spin c)
    (hψ : ∀ F : HmsosPlanarRadiusGasState ψ o r, ∀ d ∈ F.val,
      ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → ψ.spin c = φ.spin c) :
    ∃ e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r,
      (∀ F, hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F)) ∧
      ∀ A F, hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation ψ o r A (e F) := by
  let e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r :=
    ⟨radiusGasTransport φ ψ o r hφ, radiusGasTransport ψ φ o r hψ,
      fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  have hweight (F : HmsosPlanarRadiusGasState φ o r) :
      hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F) := by
    apply Finset.prod_congr rfl
    intro d hd
    rw [hmsosPlanarMarkExcess_eq_of_columnAgreement φ ψ d
      (F.property.1 d hd).2.2.1 (hφ F d hd)]
  have hread (A : Finset HexVertex) (F : HmsosPlanarRadiusGasState φ o r) :
      hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation ψ o r A (e F) := by
    apply congrArg (Quotient.mk _)
    apply Finset.filter_congr
    intro d hd
    rw [pattern_eq_of_columnAgreement φ ψ d.1 (hφ F d hd)]
  exact ⟨e, hweight, hread⟩

/-- With aligned columns on the footprints of the cutoff families in both
references, reindex the radius kernel by the identical finite mark family.
This compares normalized laws, including the full selection in the window,
and has no common ambient period assumption. -/
theorem hmsosPlanarRadiusKernel_eq_of_columnAgreement
    (β : ℝ) (φ ψ : PlanarFootprintReference) (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (hφ : ∀ F : HmsosPlanarRadiusGasState φ o r, ∀ d ∈ F.val,
      ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → φ.spin c = ψ.spin c)
    (hψ : ∀ F : HmsosPlanarRadiusGasState ψ o r, ∀ d ∈ F.val,
      ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → ψ.spin c = φ.spin c) :
    hmsosPlanarRadiusKernel β φ A o r = hmsosPlanarRadiusKernel β ψ A o r := by
  obtain ⟨e, hw, hr⟩ := radiusGasEquiv_of_columnAgreement β φ ψ o r hφ hψ
  exact planarRadiusKernel_eq_of_equiv β φ ψ A o r e hw (hr A)

private theorem markShift_injective (k : ℤ) : Function.Injective (hmsosPlanarMarkShift k) := by
  intro d e h
  have he := congrArg (hmsosPlanarMarkShift (-k)) h
  simpa only [hmsosPlanarMarkShift_add, add_neg_cancel, hmsosPlanarMarkShift_zero] using he

private def radiusGasShift (φ ψ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, ψ.spin c = φ.spin (c + (k,k,k))) (o : HexVertex) (r : ℕ)
    (F : HmsosPlanarRadiusGasState φ o r) : HmsosPlanarRadiusGasState ψ o r := by
  refine ⟨hmsosPlanarListShift k F.val, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    exact hmsosPlanarMarkAdmissible_shift φ ψ k hshift a (F.property.1 a ha)
  · intro d hd e he hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    exact (footprintIncompatible_shift k a.1 b.1).not.mpr
      (F.property.2.1 a ha b hb (fun h => hne (congrArg (hmsosPlanarMarkShift k) h)))
  · intro d hd t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    rw [hmsosPlanarMarkShift_footprint φ ψ k hshift a] at ht
    exact F.property.2.2 a ha t ht

private theorem radiusGasEquiv_of_commonShift
    (β : ℝ) (φ ψ : PlanarFootprintReference) (o : HexVertex) (r : ℕ)
    (k : ℤ) (hshift : ∀ c, ψ.spin c = φ.spin (c + (k,k,k))) :
    ∃ e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r,
      (∀ F, hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F)) ∧
      ∀ A F, hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation ψ o r A (e F) := by
  have hback (c : Cube) : φ.spin c = ψ.spin (c + (-k,-k,-k)) := by
    rw [hshift]
    congr 1
    ext <;> simp [Prod.add_def]
  let e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r :=
    ⟨radiusGasShift φ ψ k hshift o r, radiusGasShift ψ φ (-k) hback o r,
      fun F => Subtype.ext (by
        change hmsosPlanarListShift (-k) (hmsosPlanarListShift k F.val) = F.val
        rw [hmsosPlanarListShift_add, add_neg_cancel, hmsosPlanarListShift_zero]),
      fun F => Subtype.ext (by
        change hmsosPlanarListShift k (hmsosPlanarListShift (-k) F.val) = F.val
        rw [hmsosPlanarListShift_add, neg_add_cancel, hmsosPlanarListShift_zero])⟩
  have henergy (d : HmsosPlanarDefectMark) :
      hmsosPlanarMarkExcess ψ (hmsosPlanarMarkShift k d) = hmsosPlanarMarkExcess φ d := by
    unfold hmsosPlanarMarkExcess
    let bshift : Bond ≃ Bond := (Equiv.addRight ((k,k,k) : Cube)).prodCongr (Equiv.refl _)
    rw [← bshift.tsum_eq (fun b => sosLocalityBondWeight (hmsosPlanarMarkedSpin φ d) φ.spin b)]
    apply tsum_congr
    intro b
    simp only [sosLocalityBondWeight, hmsosPlanarMarkedSpin_shift φ ψ k hshift,
      diagonalShiftSpin, hshift]
    change (_ : ℤ) = sosLocalityBondWeight (hmsosPlanarMarkedSpin φ d) φ.spin
      (b.1 + (k,k,k), b.2)
    unfold sosLocalityBondWeight
    rw [add_right_comm b.1 (TiltedIsing.unitVec b.2) ((k,k,k) : Cube)]
  have hweight (F : HmsosPlanarRadiusGasState φ o r) :
      hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F) := by
    unfold hmsosPlanarRadiusGasWeight
    change _ = ∏ d ∈ F.val.image (hmsosPlanarMarkShift k), _
    rw [Finset.prod_image (fun _ _ _ _ h => markShift_injective k h)]
    simp only [henergy]
  have hread (A : Finset HexVertex) (F : HmsosPlanarRadiusGasState φ o r) :
      hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation ψ o r A (e F) := by
    unfold hmsosPlanarRadiusGasObservation
    apply Quotient.sound
    refine ⟨k, ?_⟩
    symm
    change ((F.val.image (hmsosPlanarMarkShift k)).filter _) =
      (F.val.filter _).image (hmsosPlanarMarkShift k)
    rw [Finset.filter_image]
    apply congrArg (Finset.image (hmsosPlanarMarkShift k))
    apply Finset.filter_congr
    intro d hd
    rw [hmsosPlanarMarkShift_footprint φ ψ k hshift d]
  exact ⟨e, hweight, hread⟩

/-- The normalized radius kernel is invariant under changing the common
diagonal lift, with full marked offsets retained in the quotient. -/
theorem hmsosPlanarRadiusKernel_commonShift
    (β : ℝ) (φ ψ : PlanarFootprintReference) (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (k : ℤ) (hshift : ∀ c, ψ.spin c = φ.spin (c + (k,k,k))) :
    hmsosPlanarRadiusKernel β φ A o r = hmsosPlanarRadiusKernel β ψ A o r := by
  obtain ⟨e, hw, hr⟩ := radiusGasEquiv_of_commonShift β φ ψ o r k hshift
  exact planarRadiusKernel_eq_of_equiv β φ ψ A o r e hw (hr A)

private theorem columns_agree_of_cutoff_faces (φ ψ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) (D : Finset Square)
    (hfaces : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ P} =
      {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ P})
    (hP : footprintStackPattern φ.spin D ⊆ P) :
    ∀ c, squareOfCube c ∈ nbhd2 (D : Set Square) → φ.spin c = ψ.spin c := by
  rintro ⟨x,y,z⟩ hc
  let a : Square := (x,y)
  let b := footprintStackDot φ.spin a
  have ha : a ∈ footprintStackNeighborhood D := by
    rw [← Finset.mem_coe, footprintStackNeighborhood_coe]
    exact hc
  have hface : IsSurfacePlaquette φ.spin b.1 b.2 :=
    footprintStack_dot_face φ.spin (footprintStack_graph φ.spin φ.monotone (φ.ends 2)) a
  have htile : plaquetteEdge b.1 b.2 ∈ P := by
    apply hP
    exact Finset.mem_image.mpr ⟨b, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a, ha, rfl⟩), rfl⟩
  have hb : (b, true) ∈ {q ∈ orientedReferenceFaces φ.spin |
      SosFinitePlanarHistory.faceTile q ∈ P} := by
    refine ⟨⟨?_, hface.1⟩, htile⟩
    unfold IsReferencePlaquette
    rw [hface.1, hface.2]
    decide
  rw [hfaces] at hb
  have hψb : IsSurfacePlaquette ψ.spin b.1 2 := by
    refine ⟨hb.1.2, ?_⟩
    have hh := hb.1.1
    change ψ.spin b.1 ≠ ψ.spin (b.1 + TiltedIsing.unitVec 2) at hh
    rw [hb.1.2] at hh
    cases he : ψ.spin (b.1 + TiltedIsing.unitVec 2)
    · rfl
    · exact (hh he.symm).elim
  have hh := surface_dot_columnHeight ψ _ hψb
  have he : TiltedIsing.columnHeight ψ.spin a = TiltedIsing.columnHeight φ.spin a := by
    change TiltedIsing.columnHeight ψ.spin a = _ at hh
    simpa [b, footprintStackDot] using hh
  change φ.spin (a.1, a.2, z) = ψ.spin (a.1, a.2, z)
  rw [footprintStack_graph φ.spin φ.monotone (φ.ends 2),
    footprintStack_graph ψ.spin ψ.monotone (ψ.ends 2), he]

/-- A single reindexing preserves the weights and all window observations
for references realizing the same connected finite cutoff patch. -/
theorem hmsosPlanarRadiusGas_equiv_of_commonTilePatch
    (β : ℝ) (φ ψ : PlanarFootprintReference) (o : HexVertex) (r : ℕ)
    (P : Finset (HexVertex × HexVertex)) (hφ : (P : Set _) ⊆ φ.tiling)
    (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (hpatch : ∀ t, t ∈ φ.tiling ∪ ψ.tiling →
      t.1 ∈ honeycomb.ball o (r : ℕ∞) → t.2 ∈ honeycomb.ball o (r : ℕ∞) → t ∈ P) :
    ∃ e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r,
      (∀ F, hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F)) ∧
      ∀ A F, hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation ψ o r A (e F) := by
  obtain ⟨k, hfaces⟩ := planarHistory_commonLift_after_diagonalShift φ ψ P hφ hψ hconn
  let τ := planarHistory_referenceShift (k,k,k) ψ
  have hshift (c : Cube) : τ.spin c = ψ.spin (c + (k,k,k)) := rfl
  have htiling : τ.tiling = ψ.tiling := planarHistory_referenceShift_tiling_diagonal k ψ
  obtain ⟨e₂, hw₂, hr₂⟩ := radiusGasEquiv_of_commonShift β ψ τ o r k hshift
  suffices hex : ∃ e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState τ o r,
      (∀ F, hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β τ o r (e F)) ∧
      ∀ A F, hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation τ o r A (e F) by
    obtain ⟨e₁, hw₁, hr₁⟩ := hex
    exact ⟨e₁.trans e₂.symm, fun F => (hw₁ F).trans (by rw [hw₂]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]),
      fun A F => (hr₁ A F).trans (by rw [hr₂]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply])⟩
  apply radiusGasEquiv_of_columnAgreement
  · intro F d hd
    apply columns_agree_of_cutoff_faces φ τ P d.1 hfaces
    intro t ht
    have hm := F.property.2.2 d hd t ht
    exact hpatch t (Or.inl (by
      rw [← Finset.mem_coe, footprintStackPattern_coe _]
        at ht
      · obtain ⟨q, _, rfl⟩ := ht
        exact ⟨q, rfl⟩
      · exact footprintStack_graph φ.spin φ.monotone (φ.ends 2))) hm.1 hm.2
  · intro F d hd
    apply columns_agree_of_cutoff_faces τ φ P d.1 hfaces.symm
    intro t ht
    have hm := F.property.2.2 d hd t ht
    exact hpatch t (Or.inr (by
      rw [← htiling]
      rw [← Finset.mem_coe, footprintStackPattern_coe _] at ht
      · obtain ⟨q, _, rfl⟩ := ht
        exact ⟨q, rfl⟩
      · exact footprintStack_graph τ.spin τ.monotone (τ.ends 2))) hm.1 hm.2

/-- One finite connected tile patch determines the normalized planar
cutoff kernel whenever it contains the tiles with both endpoints in
the cutoff ball, at either reference. No common torus is used. -/
theorem hmsosPlanarRadiusKernel_eq_of_commonTilePatch
    (β : ℝ) (φ ψ : PlanarFootprintReference) (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (P : Finset (HexVertex × HexVertex)) (hφ : (P : Set _) ⊆ φ.tiling)
    (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (hpatch : ∀ t, t ∈ φ.tiling ∪ ψ.tiling →
      t.1 ∈ honeycomb.ball o (r : ℕ∞) → t.2 ∈ honeycomb.ball o (r : ℕ∞) → t ∈ P) :
    hmsosPlanarRadiusKernel β φ A o r = hmsosPlanarRadiusKernel β ψ A o r := by
  obtain ⟨e, hw, hr⟩ := hmsosPlanarRadiusGas_equiv_of_commonTilePatch β φ ψ o r P hφ hψ hconn hpatch
  exact planarRadiusKernel_eq_of_equiv β φ ψ A o r e hw (hr A)

/-- On the same connected finite tile patch, two identified periodic
kernels coincide even when they have different period lattices. The
comparison takes place on the common carrier of full planar lists. -/
theorem hmsosPulledBackPeriodicRadiusKernel_eq_of_commonTilePatch
    {n Θ₁ Θ₂ m Ξ₁ Ξ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (ψ : PeriodicFootprintReference m Ξ₁ Ξ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S T : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hφ : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference φ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β φ A o r S hβ)
    (hψ : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r T hβ)
    (P : Finset (HexVertex × HexVertex))
    (hPφ : (P : Set _) ⊆ (periodicSortingPlanarReference φ).tiling)
    (hPψ : (P : Set _) ⊆ (periodicSortingPlanarReference ψ).tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (hpatch : ∀ t, t ∈ (periodicSortingPlanarReference φ).tiling ∪
        (periodicSortingPlanarReference ψ).tiling →
      t.1 ∈ honeycomb.ball o (r : ℕ∞) → t.2 ∈ honeycomb.ball o (r : ℕ∞) → t ∈ P) :
    hmsosPulledBackPeriodicRadiusKernel β φ A o r S hβ =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r T hβ := by
  rw [← hφ, ← hψ]
  exact hmsosPlanarRadiusKernel_eq_of_commonTilePatch β _ _ A o r P hPφ hPψ hconn hpatch

end
end TiltedIsing.Impl.Transfer
end
