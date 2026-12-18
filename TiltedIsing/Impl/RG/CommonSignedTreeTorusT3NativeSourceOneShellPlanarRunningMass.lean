-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftAnchorProfile
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkIncoming

/-! # The running fixed-source word mass in planar BBF units -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The planar sourced input norm in BBF units is the running fixed-source
word mass divided by the shell scale. Both weights use the same physical
source coordinates. -/
theorem planarSourcedJetRowNorm_eq_of_fixedMarkWordMass
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (K : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    : let F (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight κ ρ s e z *
          ‖K (z.1.val - 2) (fun j => (z.2 (Fin.cast (by have := z.1.property; omega) j)).1)
            (fun j => (z.2 (Fin.cast (by have := z.1.property; omega) j)).2)‖
      Summable F →
        planarSourcedJetRowNorm (fun i => selectedPatchFourierCoord (e i).1) K 2 κ ρ s =
          ENNReal.ofReal (s⁻¹ * ∑' z, F z) := by
  intro F hK
  let D : ℕ ≃ {n : ℕ // 2 ≤ n} :=
    { toFun := fun n => ⟨n + 2, by omega⟩
      invFun := fun n => n.val - 2
      left_inv := fun n => by change n + 2 - 2 = n; omega
      right_inv := fun n => Subtype.ext (by
        change n.val - 2 + 2 = n.val
        exact Nat.sub_add_cancel n.property) }
  let E : (Σ n : ℕ, (Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) ≃ SourceRGFixedMarkWord :=
    Equiv.sigmaCongr D (fun n =>
      { toFun := fun y j => (y.1 j, y.2 j)
        invFun := fun y => (fun j => (y j).1, fun j => (y j).2)
        left_inv := fun _ => rfl
        right_inv := fun y => by funext j; rfl })
  have hF : ∀ z, 0 ≤ s⁻¹ * F z := by
    intro z
    unfold F sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
    positivity
  change _ = ENNReal.ofReal (s⁻¹ * ∑' z, F z)
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hF (hK.mul_left _),
    ← E.tsum_eq (fun z => ENNReal.ofReal (s⁻¹ * F z)), ENNReal.tsum_sigma']
  unfold planarSourcedJetRowNorm
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  apply tsum_congr
  intro x
  have hword : F (E ⟨n, a, x⟩) =
      sourceRGFixedMarkWordWeight κ ρ s e ⟨⟨n + 2, by omega⟩, fun j => (a j, x j)⟩ *
        ‖K n a x‖ := by
    rfl
  rw [hword]
  congr 1
  unfold sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
  rw [planarTupleDiameter_sum_elim_eq_diam, Set.union_comm]
  have hs' : s ^ (((n : ℝ) + 2) / 2 - 1) =
      s ^ (((n : ℝ) + 2) / 2 - 2) * s := by
    rw [← Real.rpow_add_one hs.ne']
    congr 1
    ring
  push_cast
  rw [hs']
  field_simp [hs.ne']

end TiltedIsing.Impl.RG
