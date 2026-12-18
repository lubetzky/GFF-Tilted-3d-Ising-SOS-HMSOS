-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionRootReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionSupport

/-! # The finite section Fourier test of the pinned residual -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

/-- Evaluate a section bilinear form at an ordered receiving word whose
first site is the origin, with the given phase on its other sites. -/
@[expose] noncomputable def uvFieldResidualSectionPinnedFourierTest
    {V : Finset Pt} {m n : ℕ} (ix : Fin m ≃ JetLeg × V) (R : Matrix (Fin m) (Fin m) ℂ)
    (a : Fin (n+2) → JetLeg) (ψ : (Fin (n+1) → Pt) → ℂ) : ℂ :=
  if h : (0 : Pt) ∈ V then
    ∑ x : Fin (n+1) → V, ψ (Subtype.val ∘ x) *
      uvFieldSectionCoefficientTest (fun j => (a j, Fin.cons (⟨0,h⟩ : V) x j))
        (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix)) (bilinearForm m R))
  else 0

/-- In the finite section Fourier test all nonroot positions lie inside
the section. Read the summed signed histories as the coefficient of the
absorbed compensator at those positions, leaving the first leg pinned. -/
theorem physicalT3_uvPlanarTaggedResidualSection_pinnedFourier_eq_resolventSum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) (P.O i y) M)
    (n : ℕ) (a : Fin (n+2) → JetLeg) (ψ : (Fin (n+1) → Pt) → ℂ)
    (hψ : ∀ x, ‖ψ x‖ = 1) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    let R := J - J * (C * (1 + J.transpose * C)⁻¹).transpose * J
    let f (u : (Fin (n+1) → Pt) × OrderedFieldRoot) :=
      ψ u.1 * physicalT3NativeUVPlanarTaggedRoot g U 0 u.2 (n+2) a (Fin.cons 0 u.1)
    Summable f →
    (∑' u, f u) = uvFieldResidualSectionPinnedFourierTest ix R a ψ := by
  intro O g K U C J R f hSum
  rw [hSum.tsum_prod, uvFieldResidualSectionPinnedFourierTest]
  by_cases hp : (0 : Pt) ∈ V
  · rw [dite_eq_left hp]
    let e : (Fin (n+1) → V) ↪ (Fin (n+1) → Pt) :=
      ⟨fun x => Subtype.val ∘ x, fun x y h => funext fun j => Subtype.ext (congrFun h j)⟩
    have hSupport (x : Fin (n+1) → Pt) (hx : x ∉ Finset.univ.map e) :
        (∑' j : OrderedFieldRoot, f (x,j)) = 0 := by
      obtain ⟨l, hl⟩ : ∃ l, x l ∉ V := by
        by_contra! h
        exact hx (Finset.mem_map.mpr ⟨fun l => ⟨x l,h l⟩, Finset.mem_univ _, rfl⟩)
      have hZero (j : OrderedFieldRoot) : f (x,j) = 0 := by
        change ψ x * physicalT3NativeUVPlanarTaggedRoot g U 0 j (n+2) a (Fin.cons 0 x) = 0
        rw [physicalT3_uvPlanarTaggedRoot_zero_of_outsideSection g K 0 V j a (Fin.cons 0 x)
          l.succ (by simpa only [Fin.cons_succ] using hl), mul_zero]
      simp only [hZero, tsum_zero]
    rw [tsum_eq_sum hSupport, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    let word : Fin (n+2) → JetLeg × V := fun j => (a j, @Fin.cons (n+1) (fun _ => ↥V) ⟨0,hp⟩ x j)
    have hWords : (fun j => (word j).2.val) = Fin.cons 0 (e x) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · rfl
      · simp only [word, Fin.cons_succ]
        rfl
    have hψ₀ : ψ (e x) ≠ 0 := by
      intro hz
      have h := hψ (e x)
      rw [hz, norm_zero] at h
      exact zero_ne_one h
    have hRoot := (hSum.prod_factor (e x)).mul_left (ψ (e x))⁻¹
    have hOnly : Summable (fun j : OrderedFieldRoot =>
        physicalT3NativeUVPlanarTaggedRoot g U 0 j (n+2) a (Fin.cons 0 (e x))) :=
      hRoot.congr (fun j => by change (ψ (e x))⁻¹ * (ψ (e x) * _) = _
                               rw [← mul_assoc, inv_mul_cancel₀ hψ₀, one_mul])
    have h :=
      physicalT3_uvPlanarTaggedResidualSection_root_tsum_eq_resolvent_of_memberReserves
        Q P i y sites window V ix (by omega) word hM
    dsimp only at h
    rw [hWords] at h
    change (∑' j : OrderedFieldRoot, ψ (e x) *
      physicalT3NativeUVPlanarTaggedRoot g U 0 j (n+2) a (Fin.cons 0 (e x))) = _
    rw [tsum_mul_left, h hOnly]
    rfl
  · rw [dite_eq_right hp]
    have hOutside (x : Fin (n+1) → Pt) (j : OrderedFieldRoot) : f (x,j) = 0 := by
      change ψ x * physicalT3NativeUVPlanarTaggedRoot g U 0 j (n+2) a (Fin.cons 0 x) = 0
      rw [physicalT3_uvPlanarTaggedRoot_zero_of_outsideSection g K 0 V j a (Fin.cons 0 x)
        0 (by simpa only [Fin.cons_zero] using hp), mul_zero]
    simp only [hOutside, tsum_zero]

end TiltedIsing.Impl.RG.Packet3
