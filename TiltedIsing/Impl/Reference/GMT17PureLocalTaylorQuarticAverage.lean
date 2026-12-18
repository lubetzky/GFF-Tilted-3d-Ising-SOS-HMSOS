-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuartic
import Mathlib.Tactic

/-! # Normal form of the averaged anchored quartic

Exterior alternation kills repeated on-site labels. Four distinct
zero-order labels exhaust the two colors and two chiralities and differ
from the prescribed local quartic by the ordering sign.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock TiltedIsing.Impl.Grassmann

variable (c0 L : ℝ)

private theorem legLabels_injective :
    Function.Injective (fun i : Fin 4 => (legPlus i, legChir i)) := by
  intro i j h
  revert h
  fin_cases i <;> fin_cases j <;> decide

/-- At a common anchor, any ordered quartic of zeroth-order jet fields
averages to a scalar multiple of the prescribed local quartic. -/
theorem taylorGridAverage_jetQuartic_eq_smul {N : ℕ} (hL : L ≠ 0)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (j : Fin N × Fin N) (f : Fin 4 → Bool × ℤˣ) :
    ∃ z : ℂ, (L : ℂ)^2 • taylorGridAverage c0 L N
      (taylorJetReadout c0 L N
        (List.ofFn (fun i => taylorJetGenerator N (f i).1 ((j, (f i).2), 0))).prod) =
      z • localQuartic c0 L := by
  classical
  let v (p : Bool × ℤˣ) := if p.1 then whiteVector (taylorJetEquiv N ((j, p.2), 0))
    else blackVector (taylorJetEquiv N ((j, p.2), 0))
  change ∃ z : ℂ, (L : ℂ)^2 • taylorGridAverage c0 L N
    (taylorJetReadout c0 L N (ExteriorAlgebra.ιMulti ℂ 4 (v ∘ f))) =
    z • localQuartic c0 L
  by_cases hf : Function.Injective f
  · let g : Fin 4 → Bool × ℤˣ := fun i => (legPlus i, legChir i)
    have hcard : Fintype.card (Fin 4) = Fintype.card (Bool × ℤˣ) := by decide
    let e : Fin 4 ≃ Bool × ℤˣ := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨legLabels_injective, hcard⟩)
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (e.symm ∘ f)
      (Finite.injective_iff_bijective.mp (e.symm.injective.comp hf))
    have hσ : v ∘ f = (v ∘ g) ∘ σ := by
      funext i
      change v (f i) = v (e (e.symm (f i)))
      rw [Equiv.apply_symm_apply]
    refine ⟨((Equiv.Perm.sign σ : ℤˣ) : ℤ), ?_⟩
    rw [hσ, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
      map_smul, map_smul, smul_comm ((L : ℂ)^2)]
    congr 1
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    have hv (plus : Bool) (w : ℤˣ) :
        taylorJetReadout c0 L N (ExteriorAlgebra.ι ℂ (v (plus, w))) =
          positionField c0 L N plus w j := by
      change taylorJetReadout c0 L N (taylorJetGenerator N plus ((j,w), 0)) = _
      rw [taylorJetReadout_generator]
      simp [modeWeightedPositionField, positionField, taylorJetMultiplier, signedSamplePhase]
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Function.comp_apply, g, hv, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    exact taylorGridAverage_positionQuartic c0 L hL hN hgrid j
  · refine ⟨0, ?_⟩
    rw [AlternatingMap.map_eq_zero_of_not_injective _ _ (fun h => hf (Function.Injective.of_comp h))]
    simp

end TiltedIsing.Impl.Reference.GMT20Parameters
