-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCumulantPositionIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.Tactic

/-! # Independent vertex integration in the pinned bare chart

An interaction vertex carries two position slots and a source vertex
carries one. Reordering the flat Haar factors by vertex leaves the
chosen pin as a Dirac measure in its own vertex law.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

local instance {r q : ℕ} : LinearOrder (Fin r ⊕ Fin q) :=
  LinearOrder.lift' (finSumFinEquiv (m := r) (n := q)) finSumFinEquiv.injective

/-- Position slots grouped by bare interaction and source vertices. -/
@[expose] def referenceUV_bareVertexSites {r q : ℕ} : Fin r ⊕ Fin q → Type :=
  Sum.elim (fun _ => Fin 2) (fun _ => Unit)

instance {r q : ℕ} (i : Fin r ⊕ Fin q) : Fintype (referenceUV_bareVertexSites i) := by
  cases i
  · exact inferInstanceAs (Fintype (Fin 2))
  · exact inferInstanceAs (Fintype Unit)

/-- The vertex position slots in the order of the bare position chart. -/
@[expose] def referenceUV_bareVertexSiteEquiv (r q : ℕ) :
    (Σ i : Fin r ⊕ Fin q, referenceUV_bareVertexSites i) ≃ Fin (2*r+q) :=
  let interaction := (Equiv.sigmaEquivProd (Fin r) (Fin 2)).trans
    ((finProdFinEquiv (m := r) (n := 2)).trans (finCongr (Nat.mul_comm r 2)))
  let source : (Σ _ : Fin q, Unit) ≃ Fin q :=
    (Equiv.sigmaEquivProd (Fin q) Unit).trans
      ⟨Prod.fst, fun i => (i, ()), by rintro ⟨i, ⟨⟩⟩; rfl, fun _ => rfl⟩
  ((Equiv.sumSigmaDistrib referenceUV_bareVertexSites).trans
    (interaction.sumCongr source)).trans finSumFinEquiv

@[simp] theorem referenceUV_bareVertexSiteEquiv_interaction {r q : ℕ} (i : Fin r) (j : Fin 2) :
    referenceUV_bareVertexSiteEquiv r q ⟨Sum.inl i, j⟩ = referenceUV_barePair i j := by
  apply Fin.ext
  change j.val + 2*i.val = 2*i.val+j.val
  omega

@[simp] theorem referenceUV_bareVertexSiteEquiv_source {r q : ℕ} (i : Fin q) :
    referenceUV_bareVertexSiteEquiv r q ⟨Sum.inr i, ()⟩ = referenceUV_bareSource (r := r) i := rfl

/-- The finite Haar law within one bare vertex, including a possible
point mass at the pinned site. -/
@[expose] noncomputable def referenceUV_bareVertexHaar {r q : ℕ}
    (L : ℝ) (a : Fin (2*r+q)) (i : Fin r ⊕ Fin q) :
    Measure (referenceUV_bareVertexSites i → ℝ × ℝ) :=
  Measure.pi fun j =>
    if referenceUV_bareVertexSiteEquiv r q ⟨i,j⟩ = a then Measure.dirac 0
    else volume.restrict (Metric.closedBall 0 (L/2))

instance {r q : ℕ} (L : ℝ) (a : Fin (2*r+q)) (i : Fin r ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_bareVertexHaar L a i) := by
  unfold referenceUV_bareVertexHaar
  have (j : referenceUV_bareVertexSites i) :
      IsFiniteMeasure (if referenceUV_bareVertexSiteEquiv r q ⟨i,j⟩ = a then
        Measure.dirac (0 : ℝ × ℝ) else volume.restrict (Metric.closedBall 0 (L/2))) := by
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  infer_instance

/-- Read the coordinates of a bare configuration in vertex order. -/
@[expose] def referenceUV_barePositionByVertex {r q : ℕ}
    (x : ReferenceUVBarePositions r q) (i : Fin r ⊕ Fin q)
    (j : referenceUV_bareVertexSites i) : ℝ × ℝ :=
  x (referenceUV_bareVertexSiteEquiv r q ⟨i,j⟩)

/-- Group any finite product of bare position laws by vertex, with
the original vertex order. In the full cell all of the site laws are
Haar restrictions. In a pinned chart one factor is Dirac. -/
theorem referenceUV_barePositionByVertex_measurePreserving {r q : ℕ}
    (m : Fin (2*r+q) → Measure (ℝ × ℝ)) [∀ i, SigmaFinite (m i)] :
    MeasurePreserving (referenceUV_barePositionByVertex (r := r) (q := q))
      (Measure.pi m) (Measure.pi fun i : Fin r ⊕ Fin q =>
        Measure.pi fun j : referenceUV_bareVertexSites i =>
          m (referenceUV_bareVertexSiteEquiv r q ⟨i,j⟩)) := by
  let I := Fin r ⊕ Fin q
  let J := @referenceUV_bareVertexSites r q
  let e := referenceUV_bareVertexSiteEquiv r q
  let n (i : Σ i : I, J i) := m (e i)
  have hn (i : Σ i : I, J i) : SigmaFinite (n i) := inferInstanceAs (SigmaFinite (m (e i)))
  have hflat := referenceUV_measurePreserving_vertexFlatten (X := fun _ : Σ i : I, J i => ℝ × ℝ) n
  have hperm := measurePreserving_piCongrLeft (α := fun _ => ℝ × ℝ) m e
  let E : ((i : I) → J i → ℝ × ℝ) ≃ᵐ ReferenceUVBarePositions r q :=
    (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => ℝ × ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e)
  have hE : MeasurePreserving E (Measure.pi fun i : I => Measure.pi fun j : J i => n ⟨i,j⟩)
      (Measure.pi m) := hperm.comp hflat
  exact hE.symm E

/-- The ordered product chart with the vertices numbered by the
original `Fin (r+q)` labels of the bare Grassmann words. -/
abbrev ReferenceUVBareFinVertexSites (r q : ℕ) (i : Fin (r+q)) :=
  referenceUV_bareVertexSites ((finSumFinEquiv (m := r) (n := q)).symm i)

/-- Read a full bare position configuration in its ordered vertex chart. -/
@[expose] def referenceUV_barePositionByFinVertex {r q : ℕ}
    (x : ReferenceUVBarePositions r q) (i : Fin (r+q)) :
    ReferenceUVBareFinVertexSites r q i → ℝ × ℝ :=
  referenceUV_barePositionByVertex x ((finSumFinEquiv (m := r) (n := q)).symm i)

/-- The full-cell law remains a product in the ordered vertex chart.
This is the law before restoring or pinning a surviving coordinate. -/
theorem referenceUV_barePositionByFinVertex_measurePreserving {r q : ℕ}
    (m : Measure (ℝ × ℝ)) [SigmaFinite m] :
    MeasurePreserving (referenceUV_barePositionByFinVertex (r := r) (q := q))
      (Measure.pi fun _ : Fin (2*r+q) => m)
      (Measure.pi fun i : Fin (r+q) =>
        Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m) := by
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let Y (i : Fin r ⊕ Fin q) := referenceUV_bareVertexSites i → ℝ × ℝ
  let μ (i : Fin r ⊕ Fin q) : Measure (Y i) := Measure.pi fun _ => m
  let E := MeasurableEquiv.piCongrLeft Y e.symm
  have hE : MeasurePreserving E (Measure.pi fun i => μ (e.symm i)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e.symm
  exact (hE.symm E).comp
    (referenceUV_barePositionByVertex_measurePreserving (fun _ : Fin (2*r+q) => m))

/-- The actual bare law in vertex coordinates is a product over vertices. -/
theorem referenceUV_bareHaarOnLift_measurePreserving_vertices {r q : ℕ}
    (L : ℝ) (a : Fin (2*r+q)) :
    MeasurePreserving (referenceUV_barePositionByVertex (r := r) (q := q))
      (referenceUV_bareHaarOnLift L a) (Measure.pi (referenceUV_bareVertexHaar L a)) := by
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = a then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have hm (i : Fin (2*r+q)) : IsFiniteMeasure (m i) := by
    unfold m
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  exact referenceUV_barePositionByVertex_measurePreserving m

/-- For a fixed retained selection, the compact pinned chart can take
the normalized Gaussian cumulant after integrating each bare vertex. -/
theorem referenceUV_torusBareCumulant_integral {r q n d : ℕ} (L : ℝ) (a : Fin (2*r+q))
    (C : Matrix (Fin n) (Fin n) ℂ)
    (v : (i : Fin r ⊕ Fin q) → (referenceUV_bareVertexSites i → ℝ × ℝ) → GaussianExternalAlgebra n d)
    (hv : ∀ i, Integrable (v i) (referenceUV_bareVertexHaar L a i)) :
    (∫ x, gaussianCovarianceJointCumulant C (fun i => v i (referenceUV_barePositionByVertex x i))
      ∂referenceUV_bareHaarOnLift L a) =
      gaussianCovarianceJointCumulant C (fun i => ∫ z, v i z ∂referenceUV_bareVertexHaar L a i) := by
  have h := referenceUV_bareHaarOnLift_measurePreserving_vertices (r := r) (q := q) L a
  let E := (MeasurableEquiv.piCurry (fun (i : Fin r ⊕ Fin q) (_ : referenceUV_bareVertexSites i) =>
    ℝ × ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) (referenceUV_bareVertexSiteEquiv r q))
  have h' : MeasurePreserving E.symm (referenceUV_bareHaarOnLift L a)
      (Measure.pi (referenceUV_bareVertexHaar L a)) := h
  calc
    _ = ∫ z, gaussianCovarianceJointCumulant C (fun i => v i (z i))
        ∂Measure.pi (referenceUV_bareVertexHaar L a) :=
      h'.integral_comp' (fun z => gaussianCovarianceJointCumulant C (fun i => v i (z i)))
    _ = _ := referenceUV_gaussianCumulant_integral_pi _ C v hv

end TiltedIsing.Impl.RG
