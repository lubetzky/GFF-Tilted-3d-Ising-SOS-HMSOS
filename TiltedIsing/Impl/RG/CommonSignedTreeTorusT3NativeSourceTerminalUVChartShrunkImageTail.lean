-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRooted
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedCarry
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarImageCut
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarImageWord
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceWordBudget

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Shrinking the source disc reduces the omitted image bound by the
same factor. Each of the omitted terms has at least one source slot. -/
theorem physicalT3_uvPlanarRestart_sub_imageSlice_norm_le_of_shrunkTailBudget
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (src : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {E : Finset CoefficientRgEdge} {I : (n : ℕ) → (Fin (n+1) → E) → Type*}
    {R B err θ : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ θ * R)
    (row : PhysicalT3RootedSourceIndex E I → SourcedJetChart Γ)
    (keep : Set (PhysicalT3RootedSourceIndex E I))
    (hBudget : PhysicalT3RootedSourceBudget R B row)
    (hTail : ∀ U : Finset (keepᶜ : Set (PhysicalT3RootedSourceIndex E I)),
      ∑ i ∈ U, R^(i.val.1+1) * ‖row i.val‖ ≤ err) :
    let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
    let term := physicalT3RootedSourceTerm row X
    ‖alt (carry (∑' i, term i)) - alt (carry (∑' i : keep, term i.val))‖ ≤ 2 * (θ * err) := by
  intro carry alt term
  have hX' : ‖X‖ ≤ R := hX.trans (mul_le_of_le_one_left hR hθ₁)
  have hAbs := physicalT3_rootedSourceTerm_summable_norm_of_budget row hBudget hX'
  have hSum := hAbs.of_norm
  have hTailAbs := hAbs.subtype (keepᶜ : Set (PhysicalT3RootedSourceIndex E I))
  have hTerm (i : PhysicalT3RootedSourceIndex E I) :
      ‖term i‖ ≤ θ * (R^(i.1+1) * ‖row i‖) := by
    have hpow : θ^(i.1 + 1) ≤ θ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hθ (pow_le_one₀ hθ hθ₁)
    calc
      _ ≤ (θ * R)^(i.1+1) * ‖row i‖ := physicalT3_rootedSourceTerm_norm_weight row hX i
      _ = θ^(i.1+1) * (R^(i.1+1) * ‖row i‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg (pow_nonneg hR _) (norm_nonneg _))
  have hTailNorm : ‖∑' i : (keepᶜ : Set (PhysicalT3RootedSourceIndex E I)), term i.val‖ ≤ θ * err := by
    apply (norm_tsum_le_tsum_norm hTailAbs).trans
    apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
    intro U
    refine (Finset.sum_le_sum fun i _ => hTerm i.val).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hTail U) hθ
  apply (sourcedJetChartAlternating_sub_norm_le Γ src 2 κ ρ (s/2) hρ (half_pos hs) _ _).trans
  rw [← map_sub, ← hSum.tsum_subtype_add_tsum_subtype_compl keep, add_sub_cancel_left]
  have hCarry : ‖carry‖ ≤ 2 := by
    simpa only [carry, sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      sourcedJetHalfCarry_norm_le Γ src 2 κ ρ s hκ hρ hs
  exact (carry.le_opNorm _).trans (mul_le_mul hCarry hTailNorm (norm_nonneg _) (by norm_num))

/-- On the radius used for the shrunk winding estimate, also retain
linear dependence on the radius fraction in the omitted planar mass. -/
theorem physicalFieldBarePlanar_restart_zeroImage_sub_le_of_shrunkLengthMass
    (H : ℝ) (hH : 0 < H) (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
      (w : LiquidHoneycombWeights) {T : RGTorusShape} (hT : T ∈ D.tori),
      D.shapeConstant ≤ H → N₀ ≤ T.scale →
    ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
      (O : AdaptedInfraredCutoffData) {κ ρ s σ τ R B C Bfull θ : ℝ}
      (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1) (hσ : 0 ≤ σ)
      (hτ : 0 ≤ τ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
      (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
      (hPack : (E.card : ℝ) * R * C ≤ 1 / 2),
      let Γ := torusFirstStepModePeriodLattice T
      let src := (fun e : E => torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
      let I (m : ℕ) (e : Fin (m+1) → E) :=
        Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner),
          {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
      let row (i : PhysicalT3RootedSourceIndex E I) :=
        physicalFieldBarePlanarSmoothChart D β ξ w G S O (Subtype.val ∘ i.2.1)
          i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property)
          src κ ρ s hρ hs
      let keep : Set (PhysicalT3RootedSourceIndex E I) := {i | i.2.2.2.2.1.val.2 = 0}
      let rate := min (τ * Real.sqrt (1 / (48 * H))) (σ / (96 * H))
      let err := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ src)) *
        Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) * B
      (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound D β ξ w G S O
        (Subtype.val ∘ e) κ ρ s σ τ hρ hs (B * C^(m+1))) →
      PhysicalT3RootedSourceBudget R Bfull row →
      ∀ {X : CoefficientRgFiniteSource E}, ‖X‖ ≤ θ * R →
        let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
        let alt := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
        let term := physicalT3RootedSourceTerm row X
        ‖alt (carry (∑' i, term i)) - alt (carry (∑' i : keep, term i.val))‖ ≤ 2 * (θ * err) := by
  classical
  let cutoff := physicalFieldBarePlanar_nonzeroImage_mem_longCut H hH E
  refine ⟨cutoff.choose, ?_⟩
  intro Ξ _ D β ξ w T hT hShape hN G S O κ ρ s σ τ R B C Bfull θ hκ hρ hs hs₁ hσ hτ
    hR hB hC hθ hθ₁ hPack Γ src I row keep rate err hLength hBudget X hX
  have hErr : 0 ≤ err := by dsimp only [err]; positivity
  refine physicalT3_uvPlanarRestart_sub_imageSlice_norm_le_of_shrunkTailBudget
    Γ src κ ρ s hκ hρ hs hR hθ hθ₁ hX row keep hBudget ?_
  let J m e := {i : I m e // (⟨m,e,i⟩ : PhysicalT3RootedSourceIndex E I) ∉ keep}
  let forget (i : PhysicalT3RootedSourceIndex E J) : PhysicalT3RootedSourceIndex E I :=
    ⟨i.1, i.2.1, i.2.2.val⟩
  have hWord (m : ℕ) (e : Fin (m+1) → E) (U : Finset (J m e)) :
      ∑ i ∈ U, ‖(row ∘ forget) ⟨m,e,i⟩‖ ≤ err * C^(m+1) := by
    have hCut (i : J m e) :=
      cutoff.choose_spec hT hShape hN e i.val.2.1 i.val.2.2.1 i.val.2.2.2.val i.property
    have hBound := physicalFieldBarePlanar_nonzeroImage_mass_le_of_lengthMass
      D β ξ w hT G S O e hκ hρ hs hs₁ hShape hσ hτ (hLength m e) hCut U
    exact hBound.trans_eq (by dsimp only [err, rate]; ring)
  have hAll := physicalT3_rootedSourceBudget_of_wordwise hR hErr hC hPack (row ∘ forget) hWord
  intro U
  let incl : (keepᶜ : Set (PhysicalT3RootedSourceIndex E I)) ↪ PhysicalT3RootedSourceIndex E J :=
    ⟨fun i => ⟨i.val.1, i.val.2.1, ⟨i.val.2.2, i.property⟩⟩,
      fun a b h => Subtype.val_injective (congrArg forget h)⟩
  have h := hAll (U.map incl)
  rw [Finset.sum_map] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
