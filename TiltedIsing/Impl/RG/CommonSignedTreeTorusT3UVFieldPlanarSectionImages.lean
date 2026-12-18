-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionExhaustion
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionSupport

/-! # Finite receiving images of the actual section-restricted planar row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical

/-- A finite section admits only finitely many images of a pinned receiving word. -/
theorem uvFieldPlanarSectionImages_finite
    (Γ : AddSubgroup Pt) {n : ℕ} (q : Fin (n+1) → Pt ⧸ Γ) (V : Finset Pt) :
    let x (u : Fin (n+1) → Γ) : Fin (n+2) → Pt :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u))
    Finite {u // ∀ i, x u i ∈ V} := by
  intro x
  let tail (u : {u // ∀ i, x u i ∈ V}) (i : Fin (n+1)) : V :=
    ⟨x u.val i.succ, u.property i.succ⟩
  apply Finite.of_injective tail
  intro u v h
  apply Subtype.ext
  have hx : finiteVolumeRelativeImageEquiv Γ _ (q,u.val) =
      finiteVolumeRelativeImageEquiv Γ _ (q,v.val) := by
    funext i
    have hi := congrArg (fun v : V => v.val) (congrFun h i)
    exact hi
  exact congrArg Prod.snd ((finiteVolumeRelativeImageEquiv Γ _).injective hx)

/-- Regroup the actual section-restricted chart row into its finite
receiving images. Each surviving image uses the complete signed root
sum at its own ordered word and keeps its original boundary phase. -/
theorem uvFieldPlanarTaggedImageRow_section_eq_sum_of_rootReadback
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : ℕ → Raw) (k : ℕ) (V : Finset Pt)
    (j : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let lift (u : Fin (j.1+1) → Γ) := finiteVolumeRelativeImageEquiv Γ _ (j.2.2,u)
    let y u : Fin (j.1+2) → Pt := Fin.cons 0 (lift u)
    let phase (u : Fin (j.1+1) → Γ) := ∏ i,
      finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (j.2.1 i.succ).1 (u i)
    let U (m : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K m) []
    let row u h := physicalT3NativeUVPlanarTaggedRoot g U k h (j.1+2) j.2.1 (y u)
    let Image := {u // ∀ i, y u i ∈ V}
    let : Finite Image := uvFieldPlanarSectionImages_finite Γ j.2.2 V
    let : Fintype Image := Fintype.ofFinite Image
    ∀ (read : Image → ℂ),
      Summable (fun u : (Fin (j.1+1) → Γ) × OrderedFieldRoot => phase u.1 * row u.1 u.2) →
      (∀ u : Image, (∑' h, row u.val h) = read u) →
      uvFieldPlanarTaggedImageRow G D g U k j = ∑ u : Image, phase u.val * read u := by
  intro Γ lift y phase U row Image hFinite hFintype read hMass hRead
  let f (u : Fin (j.1+1) → Γ) := phase u * ∑' h, row u h
  have hSupported : Function.support f ⊆ {u | ∀ i, y u i ∈ V} := by
    intro u hu
    by_contra hOutside
    apply hu
    obtain ⟨i, hi⟩ := not_forall.mp hOutside
    have hRow (h : OrderedFieldRoot) : row u h = 0 :=
      physicalT3_uvPlanarTaggedRoot_zero_of_outsideSection g K k V h j.2.1 (y u) i hi
    simp only [f, hRow, tsum_zero, mul_zero]
  calc
    _ = ∑' u, f u := by
      unfold uvFieldPlanarTaggedImageRow
      rw [hMass.tsum_prod]
      refine tsum_congr fun u => ?_
      change (∑' h, phase u * row u h) = phase u * ∑' h, row u h
      exact tsum_mul_left
    _ = ∑' u : Image, f u.val := (tsum_subtype_eq_of_support_subset hSupported).symm
    _ = ∑ u : Image, f u.val := tsum_fintype _
    _ = _ := Finset.sum_congr rfl fun u _ =>
      congrArg (fun z : ℂ => phase u.val * z) (hRead u)

end TiltedIsing.Impl.RG.Packet3
