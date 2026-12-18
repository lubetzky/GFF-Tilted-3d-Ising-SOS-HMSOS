-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedRepresentation
import TiltedIsing.Impl.RG.WardRootedCoordinateMass
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Sum the positive mixed rows on the next receiving mask and bound
the scalar of the very same readout by its absolutely summed rows. -/
theorem rootedWardMixed_of_signed_rows
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x y : Field D L) (p s : ℝ≥0∞) (hp : p < ⊤)
    {I : ℕ → Type} [∀ n, Countable (I n)] (U : (Σ n, I n) → RootedWardWord)
    (a : ℕ → Finset (Fin (4*irDim (packet7InitialRadius D) L)) → ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let Z (l : Σ n, I n) := rootedJetWord D L (U l).colors (U l).directions (U l).coefficient
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    (∑' l, rootedJetMass T κ ρ R (U l).directions (U l).coefficient) ≤ p →
    (∀ n u, u.Nonempty → (∑' l : I n, b.coord u (Q (Z ⟨n,l⟩))) = a n u) →
    (∀ u, HasSum (fun n => a n u) (b.coord u (Q (read D g L false j x y 0)))) →
    (∑' n, ‖a n ∅‖ₑ) ≤ s →
    RootedWardRepresented D L hT κ ρ (j+1) (advance D g L j x y 0) p ∧
      ‖scalarPart (read D g L false j x y 0)‖ₑ ≤ s := by
  intro c T R Q b Z hMass hRow hRead hScalar
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let Y := read D g L false j x y 0
  let Y' := advance D g L j x y 0
  have hOut : scalarPart Y' = 0 := by
    change scalarPart (Y - algebraMap ℂ (Field D L) (scalarPart Y)) = 0
    rw [map_sub, scalarPart_algebraMap, sub_self]
  have hS (z : Field D L) : scalarPart (Q z) = scalarPart z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L) (fun k => if blockMode k ∈ lowShellModes c L j then 1 else 0) z)
  have hOld (u : Finset (Fin (4*irDim c L))) :
      HasSum (fun l => b.coord u (Q (Z l))) (b.coord u (Q Y')) := by
    by_cases hu : u = ∅
    · subst u
      have hZ (l : Σ n, I n) : scalarPart (Z l) = 0 :=
        coord_rootedJetWord_eq_zero_of_degree_ne D L _ _ _ ∅
          (by simpa only [Finset.card_empty] using (U l).positive.ne)
      change HasSum (fun l => scalarPart (Q (Z l))) (scalarPart (Q Y'))
      simp only [hS, hZ, hOut, hasSum_zero]
    · have hTarget : b.coord u (Q Y') = b.coord u (Q Y) := by
        change b.coord u (Q (Y - algebraMap ℂ (Field D L) (scalarPart Y))) = _
        obtain ⟨v, _, hv⟩ := coord_receivingProjection c L j u
        change ∀ z : Field D L, b.coord u (Q z) = v * b.coord u z at hv
        rw [hv, hv, map_sub,
          coord_algebraMap_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hu), sub_zero]
      rw [hTarget]
      have hs := wardRootedProjected_summable D L j κ ρ R hκ hρ hR u U (hMass.trans_lt hp)
      exact wardHasSum_sigma_of_rows _ _ _ hs (fun n => hRow n u (Finset.nonempty_iff_ne_empty.mpr hu)) (hRead u)
  refine ⟨⟨hOut, (Σ n, I n), U, inferInstance, ?_, hMass⟩, ?_⟩
  · intro u
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    obtain ⟨v, _, hv⟩ := coord_receivingProjection c L (j+1) u
    have hQ (z : Field D L) : b.coord u (Q' z) = v * b.coord u (Q z) := by
      rw [← nativeReceivingLowModeProjection_succ_apply c L (packet7Radius_pos D) j z]
      exact hv (Q z)
    change HasSum (fun l => b.coord u (Q' (Z l))) (b.coord u (Q' Y'))
    simpa only [hQ] using (hOld u).mul_left v
  · have h := hRead ∅
    change HasSum (fun n => a n ∅) (scalarPart (Q Y)) at h
    rw [hS] at h
    exact (h.enorm_le_of_bounded ENNReal.summable.hasSum (fun _ => le_rfl)).trans hScalar

end TiltedIsing.Impl.RG.Weak51.WardMerger
