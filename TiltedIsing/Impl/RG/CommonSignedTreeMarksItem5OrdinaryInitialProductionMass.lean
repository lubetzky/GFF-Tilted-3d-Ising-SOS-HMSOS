-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstUnary

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInitialAddressMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # Ordinary initial Wick mass on the production cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The untagged ordinary first-shell Wick mass on the original cutoff
follows from the endpoint and primitive covariance budgets. The same
count includes every positive branching arity. -/
theorem ordinaryInitialWickMass_le_of_admissible
    {D : KernelChart} (P : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hspace : κ + 12 * τ ≤ κWide)
    (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hbb : b ≤ bWide) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hlamδ : c₁ / cΓ * δ ≤ 1)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (F : Item5Cutoff) :
    let X := P.toPrimitive
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    Item5OrdinaryRow.mass (fun r => (X.addressFieldRows 0 r.slot (X.addressRemainder 0)).cutoffMass F w)
      κ b s t ≤ ENNReal.ofReal ((item5SourceUnaryCost cΓ b + 2 * (c₁ / cΓ)) * δ) := by
  classical
  intro X s t w
  let all : List (Option ℕ) → Prop := fun _ => True
  let tags : Set (Option ℕ) := Set.univ
  let lam := c₁ / cΓ
  let U := item5SourceUnaryCost cΓ b
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hκWide : κ ≤ κWide := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hz : (X.history 0).2 = 0 := hP.1
  have hζ : (1 + KernelChart.z (fun i : Fin 1 => X.history i.val) : ℂ) = 1 := by
    change 1 + (X.history 0).2 = 1
    rw [hz, add_zero]
  have hp : X.paired 0 = P.oldPair 0 := by
    change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
    rw [hP.1, add_zero, item5_rescalePairing_one]
  have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
  obtain ⟨S⟩ := hControl
  have hU := jetKernelOneStep_history_self_reserve 1 (Real.sqrt cΓ / b) (by norm_num) hdegree
  have hRes : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5 := by
    simpa only [mul_one] using hU
  have hR : 1 / Real.sqrt (2 * ‖1 + KernelChart.z (fun i : Fin 1 => X.history i.val)‖) +
      4 * (Real.sqrt cΓ / b) ≤ 1 := by
    rw [hζ, norm_one, mul_one]
    have hi : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by
        have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [hroot])
    linarith only [hi, hdegree]
  have hO := joinedEndpoint_le_of_degree X.ordinary (κ := κWide) hb₀.le hbb hs
  have hseed : Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder 0 r.slot).cutoffMass F w) κ b s s ≤ ENNReal.ofReal δ :=
    (X.addressRemainder_zero_ordinary_mass_le F all hτ hspace).trans
      (by simpa only [all, ite_true] using hO.trans hP.2.1)
  have hN :
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder 0 r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ v ∈ ts, v ∈ tags))) κ b s s =
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder 0 r.slot).cutoffMass F w) κ b s s := by
    apply congrArg (fun f => Item5OrdinaryRow.mass f κ b s s)
    funext r
    exact (Item5AddressFamily.cutoffMass_eq_universalTag_of_endpoint
      (X.addressRemainder_ordinary_hasEndpoint hz 0 r.slot rfl F) D τ).symm
  have S₀ : JetKernelTreeShellControl (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) s
      (‖1 + KernelChart.z (fun i : Fin 1 => X.history i.val)‖ * c₁)
      (‖1 + KernelChart.z (fun i : Fin 1 => X.history i.val)‖ * cΓ) := by
    simpa only [hζ, norm_one, one_mul] using (hp.symm ▸ S.lowerRate (by positivity) hrate)
  have hu := X.ordinaryInitialUnaryMass_le_of_shellControl hz F τ all hκ hb₀
    (hp.symm ▸ S.lowerRate hκ hκWide) hRes
  have hbr := X.ordinaryInitialWickMass_branch_tagged_le_of_joined F hz tags hκ hτ hb hΓ
    hδ hδ S₀ hR hseed (hN.trans_le hseed) hlamδ
  rw [X.ordinaryUnchangedWickMass_eq_tsum_arity F 0 κ b τ all,
    tsum_eq_zero_add' ENNReal.summable]
  have hUδ : X.ordinaryUnchangedWickMassAtArity F 0 0 κ b τ all ≤ ENNReal.ofReal (U * δ) := by
    rw [ENNReal.ofReal_mul (item5SourceUnaryCost_nonneg hΓ.le)]
    exact hu.trans (mul_le_mul_right hseed _)
  have hBδ : (∑' r, X.ordinaryUnchangedWickMassAtArity F 0 (r + 1) κ b τ all) ≤
      ENNReal.ofReal (2 * lam * δ) := by
    simp_rw [all, X.ordinaryInitialWickMassAtArity_eq_universalTag F _ hz κ b τ]
    exact hbr.trans (ENNReal.ofReal_le_ofReal (by
      change 2 * lam * δ * δ ≤ 2 * lam * δ
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁ (by
        positivity [div_nonneg h₁ hΓ.le] : 0 ≤ 2 * lam * δ)))
  change _ ≤ ENNReal.ofReal ((U + 2 * lam) * δ)
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (item5SourceUnaryCost_nonneg hΓ.le) hδ)
    (by positivity [div_nonneg h₁ hΓ.le])]
  exact add_le_add hUδ hBδ

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
