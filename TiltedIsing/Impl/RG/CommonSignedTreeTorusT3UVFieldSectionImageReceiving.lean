-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionImageFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionImages

/-! # Periodize the principal receiving factors while keeping the root pinned -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The available period images of one nonroot receiver in a finite planar section. -/
abbrev UVFieldTailImage {T : RGTorusShape} (V : Finset Pt) (q : Pt ⧸ Γ[T]) :=
  {u : Γ[T] // infraredTorusImageEquiv Γ[T] (q,u) ∈ V}

noncomputable instance uvFieldTailImageFintype
    {T : RGTorusShape} (V : Finset Pt) (q : Pt ⧸ Γ[T]) : Fintype (UVFieldTailImage V q) := by
  let : Finite (UVFieldTailImage V q) := Finite.of_injective
    (fun x => (⟨_, x.property⟩ : V))
    (fun x y h => by
      have hPos := congrArg (fun z : V => z.val) h
      exact Subtype.ext (congrArg Prod.snd ((infraredTorusImageEquiv Γ[T]).injective hPos)))
  exact Fintype.ofFinite _

/-- Receiving map of the finite principal section in chart units.
Only the nonroot slots are summed over period translates. -/
@[expose] noncomputable def uvFieldSectionImageReceiving
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {n : ℕ} (V : Finset Pt) (hRoot : 0 ∈ V)
    (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Pt ⧸ Γ[T])
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × V → ℂ) :
    (Fin (Fintype.card X[T]) × Fin 2) → Fin (n+2) → ℂ :=
  fun p => Fin.cons (receive p (α 0, ⟨0, hRoot⟩)) (fun j =>
    ∑ u : UVFieldTailImage V (q j),
      finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) (α j.succ).1 u.val *
        receive p (α j.succ, ⟨infraredTorusImageEquiv Γ[T] (q j,u.val), u.property⟩))

/-- The pinned image has one root lift. The other slots choose their
section lifts independently. The slot index distinguishes the root
from any nonroot slot with the same quotient position. -/
theorem uvFieldPrincipalHistoryRow_planarImages
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (h : UVNativeFieldHistory T k) (V : Finset Pt) (hRoot : 0 ∈ V)
    (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Pt ⧸ Γ[T])
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × V → ℂ)
    (σ : Equiv.Perm (Fin (n+2))) :
    let pos (u : Fin (n+1) → Γ[T]) : Fin (n+2) → Pt :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ[T] _ (q,u))
    let Image := {u // ∀ j, pos u j ∈ V}
    let : Finite Image := uvFieldPlanarSectionImages_finite Γ[T] q V
    let : Fintype Image := Fintype.ofFinite Image
    let phase (u : Image) := ∏ j,
      finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) (α j.succ).1 (u.val j)
    let word (u : Image) (j : Fin (n+2)) : JetLeg × V :=
      (α j, ⟨pos u.val j, u.property j⟩)
    let receiveImage := uvFieldSectionImageReceiving G D V hRoot α q receive
    (∑ u : Image, phase u *
      uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h (word u ∘ σ)) =
      uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receiveImage h σ := by
  intro pos Image hFinite hFintype phase word receiveImage
  let : Fintype Image := hFintype
  let tail (i : Fin (n+1)) := UVFieldTailImage V (q i)
  have hMem (u : Fin (n+1) → Γ[T]) :
      (∀ j, pos u j ∈ V) ↔ ∀ i, infraredTorusImageEquiv Γ[T] (q i,u i) ∈ V := by
    rw [Fin.forall_fin_succ]
    exact and_iff_right hRoot
  let embed : Image ≃ (∀ i, tail i) :=
    (Equiv.subtypeEquivRight hMem).trans
      (Equiv.subtypePiEquivPi (β := fun _ : Fin (n+1) => ↥Γ[T])
        (p := fun i u => infraredTorusImageEquiv Γ[T] (q i,u) ∈ V))
  let root : JetLeg × V := (α 0, ⟨0,hRoot⟩)
  let point (i : Fin (n+1)) (u : tail i) : JetLeg × V :=
    (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,u.val), u.property⟩)
  let weight (i : Fin (n+1)) (u : tail i) :=
    finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) (α i.succ).1 u.val
  have hWord (u : Image) : Fin.cons root (fun i => point i (embed u i)) = word u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  calc
    _ = ∑ u : (∀ i, tail i), (∏ i, weight i (u i)) *
        uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h
          (Fin.cons root (fun i => point i (u i)) ∘ σ) := by
      rw [← Equiv.sum_comp embed]
      simp only [hWord]
      rfl
    _ = _ := uvFieldPrincipalHistoryRow_sum_tailImages F β ξ hT cut G.twist C h tail
      root point weight receive σ

/-- Sum the exact finite image test over the matched history mask.
This is the principal contribution in the same chart units as the
original periodized sectioned row. -/
theorem uvFieldPrincipalHistoryRows_planarImages
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (mask : Finset (UVNativeFieldHistory T k)) (V : Finset Pt) (hRoot : 0 ∈ V)
    (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Pt ⧸ Γ[T])
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × V → ℂ)
    :
    let pos (u : Fin (n+1) → Γ[T]) : Fin (n+2) → Pt :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ[T] _ (q,u))
    let Image := {u // ∀ j, pos u j ∈ V}
    let : Finite Image := uvFieldPlanarSectionImages_finite Γ[T] q V
    let : Fintype Image := Fintype.ofFinite Image
    let phase (u : Image) := ∏ j,
      finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) (α j.succ).1 (u.val j)
    let word (u : Image) (j : Fin (n+2)) : JetLeg × V :=
      (α j, ⟨pos u.val j, u.property j⟩)
    let receiveImage := uvFieldSectionImageReceiving G D V hRoot α q receive
    (∑ u : Image, phase u *
      ∑ h ∈ mask, ∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
        uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h (word u ∘ σ)) =
    ∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) * ∑ h ∈ mask,
      uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receiveImage h σ := by
  intro pos Image hFinite hFintype phase word receiveImage
  let : Fintype Image := hFintype
  let w (u : Image) (h : UVNativeFieldHistory T k) (σ : Equiv.Perm (Fin (n+2))) :=
    uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h (word u ∘ σ)
  have hRow (h : UVNativeFieldHistory T k) (σ : Equiv.Perm (Fin (n+2))) :
      (∑ u : Image, phase u * w u h σ) =
        uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receiveImage h σ :=
    uvFieldPrincipalHistoryRow_planarImages F β ξ hT G D cut C h V hRoot α q receive σ
  calc
    _ = ∑ u : Image, ∑ h ∈ mask, ∑ σ : Equiv.Perm (Fin (n+2)),
          (σ.sign : ℂ) * (phase u * w u h σ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro h _
      exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
    _ = ∑ h ∈ mask, ∑ σ : Equiv.Perm (Fin (n+2)), ∑ u : Image,
          (σ.sign : ℂ) * (phase u * w u h σ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [← Finset.mul_sum, hRow]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

end TiltedIsing.Impl.RG.Packet3
