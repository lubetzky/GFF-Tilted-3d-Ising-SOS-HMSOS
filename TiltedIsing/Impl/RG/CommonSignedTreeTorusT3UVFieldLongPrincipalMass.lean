-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSlottedSectionComparison
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # Absolute image sums for the long principal part of S-8 -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Histories supported on the kept section owners, at connected order `k+1`. -/
@[expose] noncomputable def uvFieldLongPrincipalHistories {T : RGTorusShape}
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) : Finset (UVNativeFieldHistory T k) :=
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ V)

/-- The systole cutoff as used by the long branch of the section comparison. -/
@[expose] noncomputable def uvFieldLongPrincipalCut (T : RGTorusShape) (len : Option ℝ) : Bool :=
  len.any (fun L => decide (vacuumTreeSystole T / 4 ≤ L))

/-- The signed principal part of the long branch of
`uvFieldSlottedSectionComparison`, with its minus sign. -/
@[expose] noncomputable def uvFieldLongPrincipalRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (j : FiniteVolumeJetIndex Γ[T])
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → Fin (j.1+2) → ℂ)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ) : ℂ :=
  let row := ∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) *
      ∑ h ∈ uvFieldLongPrincipalHistories k V,
        if uvFieldLongPrincipalCut T (len σ h) then
          uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h σ
        else 0
  Neg.neg row

private theorem uvFieldLongPrincipal_sign_norm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ‖(σ.sign : ℂ)‖ = 1 := by
  rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h
  · rw [show (σ.sign : ℂ) = (1 : ℤ) by exact_mod_cast h]
    norm_num
  · rw [show (σ.sign : ℂ) = (-1 : ℤ) by exact_mod_cast h]
    norm_num

private theorem uvFieldLongPrincipal_maskedSum_le {d : ℕ} {H : Type*}
    (mask : Finset H) (long : Equiv.Perm (Fin d) → H → Bool)
    (term : Equiv.Perm (Fin d) → H → ℂ)
    (B : Equiv.Perm (Fin d) → H → ℝ)
    (hNonneg : ∀ σ h, 0 ≤ B σ h)
    (hBound : ∀ σ h, h ∈ mask → long σ h = true → ‖term σ h‖ ≤ B σ h) :
    ‖-(∑ σ : Equiv.Perm (Fin d), (σ.sign : ℂ) *
        ∑ h ∈ mask, if long σ h then term σ h else 0)‖ ≤
      ∑ σ, ∑ h ∈ mask, B σ h := by
  rw [norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, uvFieldLongPrincipal_sign_norm, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  by_cases hLong : long σ h = true
  · rw [ite_eq_left hLong]
    exact hBound σ h hh hLong
  · rw [ite_eq_right hLong, norm_zero]
    exact hNonneg σ h

/-- Sum a nonnegative estimate of the ordered principal histories over
the retained owner mask and the exterior permutations. -/
theorem uvFieldLongPrincipalRow_norm_le_of_historyBounds
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (j : FiniteVolumeJetIndex Γ[T])
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → Fin (j.1+2) → ℂ)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ)
    (B : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → ℝ)
    (hNonneg : ∀ σ h, 0 ≤ B σ h)
    (hBound : ∀ σ h, h ∈ uvFieldLongPrincipalHistories k V →
      uvFieldLongPrincipalCut T (len σ h) = true →
      ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h σ‖ ≤ B σ h) :
    ‖uvFieldLongPrincipalRow F β ξ hT cut y C V j receive len‖ ≤
      ∑ σ, ∑ h ∈ uvFieldLongPrincipalHistories k V, B σ h :=
  uvFieldLongPrincipal_maskedSum_le (uvFieldLongPrincipalHistories k V)
    (fun σ h => uvFieldLongPrincipalCut T (len σ h))
    (fun σ h => uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h σ) B hNonneg hBound

/-- Bound the principal receiving row by the absolute image sum over the
actual lifted receiving word, with one pinned root. -/
theorem uvFieldPrincipalHistoryRow_norm_le_tailImages
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (h : UVNativeFieldHistory T k) (S : Finset Pt) (hRoot : 0 ∈ S)
    (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Pt ⧸ Γ[T])
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (σ : Equiv.Perm (Fin (n+2))) :
    let I (i : Fin (n+1)) := UVFieldTailImage S (q i)
    let root : JetLeg × S := (α 0, ⟨0, hRoot⟩)
    let point (i : Fin (n+1)) (u : I i) : JetLeg × S :=
      (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i, u.val), u.property⟩)
    ‖uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C
      (uvFieldSectionImageReceiving G D S hRoot α q receive) h σ‖ ≤
      ∑ u : (∀ i, I i), ‖uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h
        (@Fin.cons (n+1) (fun _ => JetLeg × S) root (fun i => point i (u i)) ∘ σ)‖ := by
  intro I root point
  let weight (i : Fin (n+1)) (u : I i) :=
    finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) (α i.succ).1 u.val
  have hPhase (i : Fin (n+1)) (u : I i) : ‖weight i u‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ[T] D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (α i.succ).1 u.val
  unfold uvFieldSectionImageReceiving
  rw [← uvFieldPrincipalHistoryRow_sum_tailImages F β ξ hT cut G.twist C h I
    root point weight receive σ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  simp only [norm_mul, norm_prod, hPhase, Finset.prod_const_one, one_mul, le_refl]

end TiltedIsing.Impl.RG.Packet3
