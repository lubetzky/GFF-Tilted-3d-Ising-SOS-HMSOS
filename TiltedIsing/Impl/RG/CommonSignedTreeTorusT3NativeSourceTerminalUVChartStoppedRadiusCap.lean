-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedShrunkInitial
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51 Transfer

private theorem planarTupleDiameter_comp_le
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (z : ι → ℤ × ℤ) (f : ι' → ι) :
    planarTupleDiameter (z ∘ f) ≤ planarTupleDiameter z := by
  let dist : ι × ι → NNReal := fun p => ‖rgIntegerDisplacement (z p.1 - z p.2)‖₊
  change (↑(Finset.univ.sup (fun p : ι' × ι' => dist (f p.1, f p.2))) : ℝ) ≤
    ↑(Finset.univ.sup dist)
  apply NNReal.coe_le_coe.mpr
  exact Finset.sup_le fun i _ => Finset.le_sup (f := dist) (Finset.mem_univ (f i.1, f i.2))

/-- Fix the common disc fraction from the physical source support and
uniform caps, before the torus and the selected member. The quotient
diameter in the omitted-image price is paid by the same planar lift
as the winding price. -/
theorem physicalT3_uvRestart_priceCap_of_scaleCaps
    (E : Finset CoefficientRgEdge) {κMax sMax BwMax BMax ε : ℝ}
    (hκMax : 0 ≤ κMax) (hsMax : 0 ≤ sMax)
    (hBwMax : 0 ≤ BwMax) (hBMax : 0 ≤ BMax) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ (T : RGTorusShape) {κ s Bw B : ℝ},
      0 ≤ κ → κ ≤ κMax → 0 ≤ s → s ≤ sMax →
      Bw ≤ BwMax → B ≤ BMax →
      let Γ := torusFirstStepModePeriodLattice T
      let src := (fun e : E => torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
      let diameter := planarTupleDiameter (fun e : E => torusFirstStepModeCoordinates e.val.1)
      θ * (Bw * Real.exp (κ * Real.sqrt (s * diameter))) +
        (2 * θ) * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ src)) * B ≤ ε := by
  let lift := fun e : E => torusFirstStepModeCoordinates e.val.1
  let diameter := planarTupleDiameter lift
  have hd : 0 ≤ diameter := planarTupleDiameter_nonneg lift
  let W := Real.exp (κMax * Real.sqrt (sMax * diameter))
  let priceMax := (BwMax + 2 * BMax) * W
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hMax : 0 ≤ priceMax := mul_nonneg (by positivity) hW
  let θ := min (1 / 2 : ℝ) (ε / (priceMax + 1))
  have hDen : 0 < priceMax + 1 := by positivity
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hε hDen)
  refine ⟨θ, hθ, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro T κ s Bw B hκ hκ' hs hs' hBw hB Γ src D
  have hSrc : src = fun i => (lift ((Fintype.equivFin E).symm i) : HexCoord ⧸ Γ) := by
    funext i
    rw [← torusFirstStepModeQuotientEquiv_mk]
    rfl
  have hDia : quotientTupleDiameter Γ src ≤ diameter := by
    rw [hSrc]
    exact (quotientTupleDiameter_le_lift Γ (lift ∘ (Fintype.equivFin E).symm)).trans
      (planarTupleDiameter_comp_le lift (Fintype.equivFin E).symm)
  have hExp {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ diameter) :
      Real.exp (κ * Real.sqrt (s * d)) ≤ W :=
    Real.exp_le_exp.mpr (mul_le_mul hκ'
      (Real.sqrt_le_sqrt (mul_le_mul hs' hd₁ hd₀ hsMax)) (Real.sqrt_nonneg _) hκMax)
  have hW₁ := hExp hd le_rfl
  have hW₂ := hExp (quotientTupleDiameter_nonneg Γ src) hDia
  have hImage :
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ src)) * B ≤ W * BMax := by
    rw [mul_comm _ B, mul_comm W BMax]
    exact mul_le_mul hB hW₂ (Real.exp_pos _).le hBMax
  have hCap : θ * priceMax ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hθ.le).trans
      ((le_div_iff₀ hDen).mp (min_le_right _ _))
  change θ * (Bw * Real.exp (κ * Real.sqrt (s * diameter))) +
    (2 * θ) * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ src)) * B ≤ ε
  calc
    _ ≤ θ * (BwMax * W) + (2 * θ) * (W * BMax) := by
      rw [mul_assoc (2 * θ)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul hBw hW₁ (Real.exp_pos _).le hBwMax) hθ.le)
        (mul_le_mul_of_nonneg_left hImage (by positivity))
    _ = θ * priceMax := by dsimp only [priceMax]; ring
    _ ≤ ε := hCap

end TiltedIsing.Impl.RG.Packet3
