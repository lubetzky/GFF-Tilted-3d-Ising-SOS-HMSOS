-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReservedOrder

/-! # The complete centered order comparison at the receiving weight -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Substituting the re-encoded physical order into the full planar
comparison gives the centered receiving bound. Both sums remain
absolutely convergent, including the full planar degree series. -/
theorem sourcedBBFGridOrderChart_sub_planar_tsum_norm_le_of_reservedComparison
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ κ' ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (bulk bulkPlane bulkReserved : FiniteVolumeJetChart Γ)
    (v vPlane vReserved : SourcedJetChart Γ)
    (hb : finiteVolumeJetChartDecode Γ κ ρ s bulkPlane =
      finiteVolumeJetChartDecode Γ κ' ρ s bulkReserved)
    (hv : sourcedJetChartDecode Γ e 2 κ ρ s vPlane = sourcedJetChartDecode Γ e 2 κ' ρ s vReserved)
    (cap : ℕ) (plane : ℕ → SourcedJetChart Γ) (response defect : ℝ) :
    let order (B : FiniteVolumeJetChart Γ) (w : SourcedJetChart Γ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ J
          (fun i => if a i then .sourced m e w else .bulk B)
    let reserved (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      ∑ d : Fin (r + 1) → Fin cap,
        sourcedBBFReservedColorChartSum Γ τ e κ κ' ρ s cg hρ hs ζ J
          (fun i => (d i).val) (fun i => if a i then .sourced m e vReserved else .bulk bulkReserved)
    Summable (fun r => ‖reserved r‖) →
    Summable (fun r => ‖plane r‖) →
    Summable (fun r => ‖order bulk v r - order bulkPlane vPlane r‖) →
    ‖∑' r, (order bulk v r - order bulkPlane vPlane r)‖ ≤ response →
    ‖(∑' r, reserved r) - ∑' r, plane r‖ ≤ defect →
    Summable (fun r => ‖order bulk v r‖) ∧ Summable (fun r => ‖plane r‖) ∧
      ‖(∑' r, order bulk v r) - ∑' r, plane r‖ ≤ response + defect := by
  intro order reserved hReserved hPlane hDelta hResponse hDefect
  have hEq (r : ℕ) : order bulkPlane vPlane r = reserved r :=
    sourcedBBFGridOrderChart_eq_reserved_of_spatialDecode Γ τ e κ κ' ρ s cg hρ hs ζ J
      bulkPlane bulkReserved vPlane vReserved hb hv cap r
  have hBulk : Summable (fun r => ‖order bulkPlane vPlane r‖) := by
    simpa only [hEq] using hReserved
  let delta r := order bulk v r - order bulkPlane vPlane r
  have hAdd (r : ℕ) : order bulk v r = delta r + order bulkPlane vPlane r :=
    (sub_add_cancel _ _).symm
  have hAbsolute : Summable (fun r => ‖order bulk v r‖) :=
    (hDelta.add hBulk).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => by
      change ‖order bulk v r‖ ≤ ‖delta r‖ + ‖order bulkPlane vPlane r‖
      exact (congrArg norm (hAdd r)).le.trans (norm_add_le (delta r) (order bulkPlane vPlane r)))
  have hSum : (∑' r, order bulk v r) = (∑' r, delta r) + ∑' r, order bulkPlane vPlane r :=
    (tsum_congr hAdd).trans (hDelta.of_norm.tsum_add hBulk.of_norm)
  have hDifference :
      (∑' r, order bulk v r) - ∑' r, plane r =
        (∑' r, delta r) + ((∑' r, reserved r) - ∑' r, plane r) := by
    rw [hSum, show (∑' r, order bulkPlane vPlane r) = ∑' r, reserved r from tsum_congr hEq, add_sub_assoc]
  refine ⟨hAbsolute, hPlane, ?_⟩
  rw [hDifference]
  exact (norm_add_le _ _).trans (add_le_add hResponse hDefect)

end TiltedIsing.Impl.RG
