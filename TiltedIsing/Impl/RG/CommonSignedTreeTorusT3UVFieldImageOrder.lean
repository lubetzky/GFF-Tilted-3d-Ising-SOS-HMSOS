-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldDegreeFibre
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants

/-! # The signed outgoing-image expansion at one native connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Replace the Fourier assignment of an outer history by the unique
fixed zero assignment into the auxiliary mode-slot type, retaining its tuple, mask, forest and compatible history. -/
private noncomputable def uvFieldModeEquiv
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (k m : ℕ) :
    PhysicalTorusOuterHistory J k m ≃
      Σ h : {h : PhysicalTorusOuterHistory J k 1 // h.2.2.2.2 = fun _ => 0},
        Fin (physicalT3OuterEmittedDegree h.val) → Fin (2 * m) where
  toFun h := ⟨⟨h.withModeAssignment (fun _ => 0), rfl⟩, h.2.2.2.2⟩
  invFun h := h.1.val.withModeAssignment h.2
  left_inv := by
    rintro ⟨p, c, f, a, u⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨p, c, f, a, u⟩, hu⟩, z⟩
    change u = (fun _ => 0) at hu
    subst u
    rfl

private theorem uvFieldEmptySourceAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {k m : ℕ} (h : PhysicalTorusOuterHistory
      ((∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k m)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m) :
    physicalT3OuterEmissionAmplitude F β ξ hT cut y
      (torusFirstStepProjectSources T ∅ 0) C L h =
        physicalT3OuterAllocatedAmplitude F β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) L h Fin.elim0 := by
  let w : Fin 0 → (∅ : Finset CoefficientRgEdge) := Fin.elim0
  letI emptyOwner : Unique (Fin 0 → Fin k) :=
    { default := Fin.elim0, uniq := fun _ => funext fun i => i.elim0 }
  have hsum := physicalT3OuterEmissionAmplitude_eq_allocatedSum F β ξ hT cut y w C L h
  rw [coefficientRgSourceTaylorReadout_zero_order, Fintype.sum_unique] at hsum
  have hOwner : (default : Fin 0 → Fin k) = Fin.elim0 := Subsingleton.elim _ _
  rwa [hOwner] at hsum

private theorem uvFieldHistory_sum_assignment
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ} {B : Type*}
    [AddCommMonoid B] (f : PhysicalTorusOuterHistory J k m → B) :
    (∑ h, f h) =
      ∑ h : {h : PhysicalTorusOuterHistory J k 1 // h.2.2.2.2 = fun _ => 0},
        ∑ u : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2 * m),
          f (h.val.withModeAssignment u) := by
  let e := uvFieldModeEquiv (J := J) k m
  calc
    _ = ∑ a, f (e.symm a) := (e.symm.sum_comp f).symm
    _ = _ := Fintype.sum_sigma _

/-- The native signed image coefficient of one original BBF history at an
ordered receiving word, with the connected factorial in the BBF factor. -/
@[expose] noncomputable def physicalT3UVFieldHistoryImageCoefficient
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) {d : ℕ}
    (b : ℂ) (p : Fin d → Fin (Fintype.card X[T]) × Fin 2)
    (α : Fin d → Fin 4) (x : Fin d → Q[T]) : ℂ :=
  ∑ q : Fin d → X[T], ∑' γ : Fin d → Γ[T], b *
    ∏ i, physicalT3UVReceivingImage G S O cut r o (p i) (α i) (x i) (q i) (γ i)

private theorem uvFieldHistory_sum_fourier_empty
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {k m : ℕ} (h : PhysicalTorusOuterHistory
      ((∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 1)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (slot : Fin (2*m)) :
    let d := physicalT3OuterEmittedDegree h
    let w : Fin 0 → (∅ : Finset CoefficientRgEdge) := Fin.elim0
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C w h Fin.elim0
    let a (u : Fin d → Fin (2*m)) := h.withModeAssignment u
    (∑ u, physicalT3OuterEmissionAmplitude F β ξ hT cut y
        (torusFirstStepProjectSources T ∅ 0) C L (a u) • physicalT3OuterEmittedWord (a u)) =
      b • ExteriorAlgebra.ιMulti ℂ d
        (fun i => L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))) := by
  intro d w b a
  let h' := h.withModeAssignment (fun _ => slot)
  have hwords := physicalT3_outerAllocated_sum_fourier_eq_word F β ξ hT cut y C w L h' Fin.elim0
  refine Eq.trans ?_ hwords
  refine Finset.sum_congr rfl fun u _ => ?_
  exact congrArg (fun z : ℂ => z • physicalT3OuterEmittedWord (a u))
    (uvFieldEmptySourceAmplitude F β ξ hT cut y (a u) C L)

private theorem uvFieldHistory_signedImageReadout
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {k : ℕ} (h : PhysicalTorusOuterHistory
      ((∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 1) :
    let d := physicalT3OuterEmittedDegree h
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h Fin.elim0
    let D := physicalNativeShellChart (movingNativeChart O)
    (∑ u : Fin d → Fin (2 * G.modes), let a := h.withModeAssignment u
      physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
        (torusFirstStepProjectSources T ∅ 0) C L a • physicalT3OuterEmittedWord a) =
      ∑ α : Fin d → Fin 4, ∑ x : Fin d → Q[T],
        physicalT3UVFieldHistoryImageCoefficient G S O cut r o b
          (physicalT3OuterEmittingLabel h) α x •
        ExteriorAlgebra.ιMulti ℂ d (fun i =>
          physicalT3SiteGenerator G D ((α i, JetMultiIndex.zero), x i)) := by
  intro d C L b D
  let slot := colorSumEquiv G.modes (Sum.inl (G.grid.symm (0, 0)))
  have hw := uvFieldHistory_sum_fourier_empty F β ξ hT cut G.twist h C L slot
  exact hw.trans (physicalT3_uvFieldImageWord_readout G S O cut r
    (physicalT3OuterEmittingLabel h) o ho b)

/-- At every positive connected order the native field polynomial, with
its scalar term removed, is the signed sum of absolute receiving words.
The outgoing sites and images are summed at a fixed original BBF history
and receiving word before the exterior test. -/
theorem physicalT3_uvNativeFieldOrder_eq_signedImageWords
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) :
    let E : Finset CoefficientRgEdge := ∅
    let X : CoefficientRgFiniteSource E := 0
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let H := {h : PhysicalTorusOuterHistory J (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    let D := physicalNativeShellChart (movingNativeChart O)
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 =
      ∑ h : H, if 2 ≤ physicalT3OuterEmittedDegree h.val then
        let d := physicalT3OuterEmittedDegree h.val
        let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C
          (Fin.elim0 : Fin 0 → E) h.val Fin.elim0
        let p := physicalT3OuterEmittingLabel h.val
        ∑ α : Fin d → Fin 4, ∑ x : Fin d → Q[T],
          physicalT3UVFieldHistoryImageCoefficient G S O cut r o b p α x •
          ExteriorAlgebra.ιMulti ℂ d (fun i =>
            physicalT3SiteGenerator G D ((α i, JetMultiIndex.zero), x i))
      else 0 := by
  intro E X J C H
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  intro D
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
  let f (h : PhysicalTorusOuterHistory J (k+1) G.modes) :=
    if 2 ≤ physicalT3OuterEmittedDegree h then
      physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) C L h • physicalT3OuterEmittedWord h
    else 0
  have hRaw : physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 = ∑ h, f h :=
    physicalT3_uvNativeFieldOrder_eq_positiveHistorySum F β ξ hT G S O cut r k
  refine hRaw.trans ((uvFieldHistory_sum_assignment (J := J) (k := k+1) (m := G.modes) f).trans ?_)
  apply Finset.sum_congr rfl
  intro h _
  let d := physicalT3OuterEmittedDegree h.val
  have hTerm (u : Fin d → Fin (2*G.modes)) :
      physicalT3OuterEmittedDegree (h.val.withModeAssignment u) = d := rfl
  by_cases hd : 2 ≤ d
  · simp only [f, hTerm, hd, ite_true, d]
    exact uvFieldHistory_signedImageReadout F β ξ hT G S O cut r o ho h.val
  · simp only [f, hTerm, hd, ite_false, Finset.sum_const_zero, d]

/-- The signed outgoing-image coefficients collected at an absolute
receiving word. The degree test only selects histories with exactly the
prescribed number of retained occurrences. -/
@[expose] noncomputable def physicalT3UVFieldImageFibre
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) (o : X[T] → HexCoord)
    (d : ℕ) (α : Fin d → Fin 4) (x : Fin d → Q[T]) : ℂ :=
  let E : Finset CoefficientRgEdge := ∅
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let H := {h : PhysicalTorusOuterHistory J (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  ∑ h : H, if e : d = physicalT3OuterEmittedDegree h.val then
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → E) h.val Fin.elim0
    physicalT3UVFieldHistoryImageCoefficient G S O cut r o b
      (physicalT3OuterEmittingLabel h.val) (fun i => α (Fin.cast e.symm i))
      (fun i => x (Fin.cast e.symm i))
  else 0

/-- Read the native positive-degree field order after summing the signed
outgoing images and histories at each fixed absolute receiving word. -/
theorem physicalT3_uvNativeFieldOrder_eq_signedImageFibres
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let D := physicalNativeShellChart (movingNativeChart O)
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ α : Fin (n+2) → Fin 4, ∑ x : Fin (n+2) → Q[T],
        physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2) α x •
          ExteriorAlgebra.ιMulti ℂ (n+2) (fun i =>
            physicalT3SiteGenerator G D ((α i, JetMultiIndex.zero), x i)) := by
  let E : Finset CoefficientRgEdge := ∅
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let H := {h : PhysicalTorusOuterHistory J (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let degree (h : H) := physicalT3OuterEmittedDegree h.val
  let a (h : H) (α : Fin (degree h) → Fin 4) (x : Fin (degree h) → Q[T]) :=
    physicalT3UVFieldHistoryImageCoefficient G S O cut r o
      (physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h.val Fin.elim0) (physicalT3OuterEmittingLabel h.val) α x
  intro X D
  exact (physicalT3_uvNativeFieldOrder_eq_signedImageWords F β ξ hT G S O cut r k o ho).trans
    (physicalT3_uvReceivingDegreeFibre_readout G D degree a)

end TiltedIsing.Impl.RG.Packet3
