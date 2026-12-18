-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumDatum
import Mathlib.Tactic

/-! # The original vacuum datum on the finite native covariance section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- At least one occurrence is available in every native vacuum datum. -/
theorem vacuumPlanarSpatial_vacuumOccurrence_pos {r : ℕ}
    (d : SourceRGVacuumColorDatum (r+1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    let q := firstTreeRoleCount role .fastBlack
    0 < q+q := by
  intro role q
  have hlen : 0 < (d.family.words 0).length := by rw [d.length]; omega
  let j := (d.family.words 0).get ⟨0, hlen⟩
  have hj := j.isLt
  change j.val < q+q+firstTreeRoleCount role .external at hj
  have hv : firstTreeRoleCount role .external = 0 := d.vacuum
  have hpos : 0 < q+q+firstTreeRoleCount role .external :=
    lt_of_le_of_lt (Nat.zero_le j.val) hj
  simpa only [hv, add_zero] using hpos

/-- Extend the native section index to all spatial labels. Every label
used by the finite datum is in the section. The fallback is selected
from an actual occurrence of the datum. -/
@[expose] noncomputable def vacuumPlanarSpatial_nativeSectionIndex
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (z : BulkVacuumOccurrences d) (hz : ∀ i, (z i).2 ∈ V)
    (l : JetLeg × Pt) : Fin m :=
  if h : l.2 ∈ V then ix.symm (l.1,⟨l.2,h⟩)
  else
    let j := ⟨0,vacuumPlanarSpatial_vacuumOccurrence_pos d⟩
    ix.symm ((z j).1,⟨(z j).2,hz j⟩)

/-- Apply the vacuum Taylor identity to one canonical native datum at
one occurrence assignment in the actual spatial section. The angular
and derivative labels are retained in the section matrix, and the
allocations and compatible histories remain finite at this scope. -/
theorem vacuumPlanarSpatial_nativeDatum_taylor_eq_rows
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {r m : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (z : BulkVacuumOccurrences d) (hz : ∀ i, (z i).2 ∈ V)
    (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) (e : SourceWord) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let b := vacuumPlanarSpatial_nativeSectionIndex d V ix z hz
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let σ := firstTreeBalancedRoleEnum role d.balanced
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let coord := occ ∘ σ.symm
    let polynomial := finiteVolumeBBFChoicePolynomial C
      (jetKernelOneStepInputFamily (fun i => d.degree i + 2))
      role d.balanced (b ∘ coord) (b ∘ coord) (fun _ => (0 : GeneratorSpace m))
    let F (t : A) := ((r+1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
      jetKernelOneStepInputProduct d.family
        (sourceRGRawMaskedInput d.family d.mask
          (fun _ => vacuumPlanarSpatialRestrict V (fun _ => f t) [])) occ *
      grassmannScalarPart m polynomial
    (e.length.factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ e.length F x₀ (direction ∘ e.get) =
      ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
          d.family.blackVertex d.family.whiteVertex,
        bulkVacuumBBFRow g
          (vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀))
          e ⟨r,d,o,z,h⟩ := by
  intro C b role σ occ coord polynomial F
  apply vacuumPlanarSpatial_vacuumDatum_taylor_eq_rows d g C b b (fun _ => (0 : GeneratorSpace m))
    z V f x₀ direction hf e
  intro i j
  simp only [C, b, vacuumPlanarSpatial_nativeSectionIndex, dite_eq_left (hz _),
    Equiv.apply_symm_apply]

end TiltedIsing.Impl.RG.Packet3

