-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSpatialReweight

/-! # Transport of reserved physical orders to the receiving weight -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- In the full finite order comparison the periodized children can
spend their spatial reserve without changing the signed torus order. -/
theorem sourcedBBFGridOrderChart_eq_reserved_of_spatialDecode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ κ' ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (b b' : FiniteVolumeJetChart Γ) (v v' : SourcedJetChart Γ)
    (hb : finiteVolumeJetChartDecode Γ κ ρ s b = finiteVolumeJetChartDecode Γ κ' ρ s b')
    (hv : sourcedJetChartDecode Γ e 2 κ ρ s v = sourcedJetChartDecode Γ e 2 κ' ρ s v')
    (cap r : ℕ) :
    (∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ J
        (fun i => if a i then .sourced m e v else .bulk b)) =
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      ∑ d : Fin (r + 1) → Fin cap,
        sourcedBBFReservedColorChartSum Γ τ e κ κ' ρ s cg hρ hs ζ J
          (fun i => (d i).val) (fun i => if a i then .sourced m e v' else .bulk b') := by
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold sourcedBBFGridOrderChart
  refine Finset.sum_congr rfl fun d _ => ?_
  symm
  apply sourcedBBFReservedColorChartSum_eq_of_even_inputs
  intro i n hn
  cases ha : a i
  · simp only [ha, Bool.false_eq_true, if_false, SourcedBBFChild.input]
    funext mask l x
    exact finiteVolumeBBFRescaledInput_eq_of_spatialDecode Γ τ κ κ' ρ s hρ hs b b' hb hn mask l x
  · simp only [ha, if_true, SourcedBBFChild.input]
    funext mask l x
    exact sourcedBBFRescaledInput_eq_of_spatialDecode Γ e κ κ' ρ s hρ hs v v' hv hn mask l x

end TiltedIsing.Impl.RG
