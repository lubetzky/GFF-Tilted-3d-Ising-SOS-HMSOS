-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionWindowLimit

/-! # Long principal contribution in the consumer's S-8 chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 Filter
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The unsigned expansion of the actual principal long coefficient,
with the same order, owner mask, section and ordered image indices. -/
@[expose] noncomputable def uvFieldLongPrincipalImageMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (j : FiniteVolumeJetIndex Γ[T])
    (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ) : ℝ :=
  let I (i : Fin (j.1+1)) := UVFieldTailImage S (j.2.2 i)
  let root : JetLeg × S := (j.2.1 0, ⟨0, hRoot⟩)
  let point (i : Fin (j.1+1)) (u : I i) : JetLeg × S :=
    (j.2.1 i.succ, ⟨infraredTorusImageEquiv Γ[T] (j.2.2 i, u.val), u.property⟩)
  ∑ σ : Equiv.Perm (Fin (j.1+2)), ∑ h ∈ uvFieldLongPrincipalHistories k V,
    ∑ u : (∀ i, I i), if uvFieldLongPrincipalCut T (len σ h) then
      ‖uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h
        (@Fin.cons (j.1+1) (fun _ => JetLeg × S) root (fun i => point i (u i)) ∘ σ)‖ else 0

/-- A uniform bound on the absolute lifted long rows yields the signed
principal contribution to S-8. The same finite window is
used for both connected order and pinned coefficient. -/
theorem physicalT3_uvLongPrincipalS8Mass_of_imageMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    {κ ρ scale C₀ rate δ : ℝ} (hρ : 0 < ρ) (hs : 0 < scale)
    (V : ℕ × Finset HexVertex → Finset (UVNativeFieldEndpoint T))
    (S : ℕ × Finset HexVertex → Finset Pt) (hRoot : ∀ t, 0 ∈ S t)
    (C : (ℕ × Finset HexVertex) →
      Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (receive : ∀ t, (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S t → ℂ)
    (len : ∀ (k : ℕ) (j : FiniteVolumeJetIndex Γ[T]),
      Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ)
    (hMass : ∀ A : Finset (ℕ × FiniteVolumeJetIndex Γ[T]),
      ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
        ∑ p ∈ A, finiteVolumeJetChartWeight Γ[T] κ ρ scale p.2 *
          (match p.1 with
          | 0 => 0
          | k+1 => if Even (p.2.1+2) then
              uvFieldLongPrincipalImageMass F β ξ hT cut G.twist (C t) (V t) p.2
                (S t) (hRoot t) (receive t) (len k p.2)
            else 0) ≤ C₀ * δ * Real.exp (-rate * Real.sqrt (T.scale * scale))) :
    PhysicalT3UVSectionS8Mass Γ[T] κ ρ scale T.scale C₀ rate δ
      (fun t k j => match k with
        | 0 => 0
        | k+1 => if Even (j.1+2) then
            uvFieldLongPrincipalRow F β ξ hT cut G.twist (C t) (V t) j
              (uvFieldSectionImageReceiving G D (S t) (hRoot t) j.2.1 j.2.2 (receive t)) (len k j)
          else 0) := by
  intro A
  filter_upwards [hMass A] with t ht
  refine (Finset.sum_le_sum fun p _ => ?_).trans ht
  apply mul_le_mul_of_nonneg_left _ (finiteVolumeJetChartWeight_pos Γ[T] κ ρ scale hρ hs p.2).le
  cases p.1 with
  | zero => simp only [norm_zero, le_refl]
  | succ k =>
      by_cases he : Even (p.2.1+2)
      · simp only [ite_eq_left he]
        unfold uvFieldLongPrincipalImageMass
        refine uvFieldLongPrincipalRow_norm_le_of_historyBounds F β ξ hT cut G.twist (C t)
          (V t) p.2 _ (len k p.2) _ ?_ ?_
        · intro σ h
          exact Finset.sum_nonneg fun u _ => by split <;> positivity
        · intro σ h _ hLong
          simp only [ite_eq_left hLong]
          exact uvFieldPrincipalHistoryRow_norm_le_tailImages F β ξ hT G D cut (C t)
            h (S t) (hRoot t) p.2.2.1 p.2.2.2 (receive t) σ
      · simp only [ite_eq_right he, norm_zero, le_refl]

end TiltedIsing.Impl.RG.Packet3
