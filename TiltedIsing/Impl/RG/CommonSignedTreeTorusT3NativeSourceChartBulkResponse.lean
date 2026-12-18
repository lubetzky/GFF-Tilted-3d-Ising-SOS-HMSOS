-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartDatumResponse

/-! # Changes of the source-free child in a sourced contraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A bulk replacement in a sourced datum stays inside the signed
contraction, with the original word masks and boundary phases. -/
theorem JetKernelOneStepColorDatum.sourcedChart_sub_update_bulk
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {mOut r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (eOut : Fin mOut → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (c : Fin (r + 1) → SourcedBBFChild Γ) (i : Fin (r + 1))
    (u v : FiniteVolumeJetChart Γ) :
    let f := d.sourcedChart Γ τ eOut κ ρ s cg hρ hs ζ g
    f (Function.update c i (.bulk u)) - f (Function.update c i (.bulk v)) =
      f (Function.update c i (.bulk (u - v))) := by
  intro f
  let K j := (c j).kernel τ κ s (d.degree j) (d.color j) (d.length j)
  let R (z : FiniteVolumeJetChart Γ) :=
    (SourcedBBFChild.bulk z).kernel τ κ s (d.degree i) (d.color i) (d.length i)
  have hK (z : FiniteVolumeJetChart Γ) :
      (fun j => (Function.update c i (.bulk z) j).kernel τ κ s
        (d.degree j) (d.color j) (d.length j)) = Function.update K i (R z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, R]
    · simp only [Function.update_of_ne hj, K]
  have hR : R (u - v) = R u - R v := by
    funext α x
    simp only [R, SourcedBBFChild.kernel, SourcedBBFChild.input, Pi.sub_apply,
      finiteVolumeBBFRescaledInput, lp.coeFn_sub]
    split_ifs <;> simp [mul_sub, sub_mul]
  dsimp only [f, JetKernelOneStepColorDatum.sourcedChart]
  rw [hK, hK, hK, hR]
  exact sourcedBBFRescaledDatumChart_sub_update Γ eOut κ ρ s cg hρ hs ζ d.nonconstant
    d.family g K i (R u) (R v)

/-- The selected sum preserves the replacement of a bulk child. -/
theorem sourcedBBFColorChartSum_sub_update_bulk
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {mOut r : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (eOut : Fin mOut → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (dg : Fin (r + 1) → ℕ)
    (c : Fin (r + 1) → SourcedBBFChild Γ) (i : Fin (r + 1))
    (u v : FiniteVolumeJetChart Γ) :
    let f := sourcedBBFColorChartSum Γ τ eOut κ ρ s cg hρ hs ζ g dg
    f (Function.update c i (.bulk u)) - f (Function.update c i (.bulk v)) =
      f (Function.update c i (.bulk (u - v))) := by
  intro f
  dsimp only [f, sourcedBBFColorChartSum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (jetKernelOneStepDatumOfFiber (by omega) dg j.1.val j.2.1 j.2.2).sourcedChart_sub_update_bulk
      Γ τ eOut κ ρ s cg hρ hs ζ g c i u v

end TiltedIsing.Impl.RG
