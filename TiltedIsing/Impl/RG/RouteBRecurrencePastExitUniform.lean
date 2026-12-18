-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrencePastExit
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitUniform

import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourcePairedShellControl
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import Mathlib.Tactic

/-! # The uniform past-switch fee on the tested recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The past-switch fee uses the same paired prefixes and tested
subword caps as the uniform last-switch fee. The constant precedes
the profiles and dilation. -/
theorem packet9_pastVacuumExit_uniform_of_admissible
    {D : KernelChart} (m : ℕ)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hCz : Cz * δ ^ 2 ≤ 1 / 96) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128)
    (side cap : ℕ → ℝ) (hside : ∀ q, 0 ≤ side q)
    (hδo : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1)
    (hsmall : (c₁ / cΓ) * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1)
    (e R : ℝ) (S : ℕ × ℕ → ℝ) (μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ), 0 < J →
    ∀ (profiles : Fin (m+1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles e R S profiles →
    ∀ k : ℕ+, (k : ℝ) * infraredScale D.shell J < 2 →
    let A := packet9LatticeProfiles profiles k
    let z := ((m+1).factorial : ℂ) * (((μ ^ (m+1))⁻¹ : ℝ) : ℂ)
    (∀ d, P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) →
    (∀ d, Q.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) →
    (∀ d, P.DifferenceBudget Q κWide (2*b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1/32)^i) d) →
    ∀ l F,
    (∀ q (slots : Fin (q+1) ↪o Fin (m+1)) t,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ (J+l) t ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight D.shell θ J q t * decay (1/4)^l *
          (if t.isNone then cap q else side q))) →
    ‖z‖ₑ * (∑ t ∈ Finset.univ.erase (some (Fin.last (J+l))),
      packet9RouteBWeightedRootedVacuumMass P Q A κ τ (J+l) F t) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l / 2) := by
  obtain ⟨B, hB, hMass⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m+1) e R S
  let n := (Fintype.card (Fin 2 → JetLeg) : ℝ)
  let L₀ := 2 * (n * b^2 * Cs) * (2*B)
  let V (q : ℕ) := max (side q + L₀) (cap q)
  let K := 1 + ∑ q : Fin (m+1), V q
  have hL₀ : 0 ≤ L₀ := by unfold L₀ n; positivity
  have hV q : 0 ≤ V q := (add_nonneg (hside q) hL₀).trans (le_max_left ..)
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hV _)
  have hCaps q (hq : q ≤ m) : cap q ≤ K ∧ side q + L₀ ≤ K := by
    let i : Fin (m+1) := ⟨q, Nat.lt_succ_of_le hq⟩
    have h : V q ≤ K :=
      (Finset.single_le_sum (f := fun i : Fin (m+1) => V i) (fun _ _ => hV _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_max_right ..).trans h, (le_max_left ..).trans h⟩
  let U := B₀ * (a₀ * (1 + (1 - decay (1/4) / decay (1/32))⁻¹))
  let COrd := U * (2 : ℝ)^(1/32:ℝ)
  have hr : decay (1/4) < decay (1/32) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hDiv : decay (1/4) / decay (1/32) < 1 := (div_lt_one (decay_pos _)).mpr hr
  have hU : 0 ≤ U := by unfold U; positivity [sub_pos.mpr hDiv]
  have hRatio : (2*c₁)/(2*cΓ) = c₁/cΓ := by field_simp
  obtain ⟨C, hC, hExit⟩ := packet9_pastVacuumExit_le_of_subwordCaps (θ := θ) m hCommon
    (c₁' := 2*c₁) (cΓ' := 2*cΓ) (by positivity) (by positivity) hδ hδε ha₀ hB₀ hκ hb hτ hM
    hRate hWide hθ hθ₂ hθm side cap K L₀ COrd Cs μ hK hL₀ (by unfold COrd; positivity) hCs hside hCaps hδo
    (by rw [hRatio]; exact hsmall)
  refine ⟨C, hC, ?_⟩
  intro P Q J hJpos profiles hp k hk A z hP hQ hPQ l F hIn
  let d := J+l
  let j := d-1
  have hd : j+1 = d := by unfold j d; omega
  let ζ := 1 + (P.history d).2
  let N : ℝ := B * (k : ℝ)
  obtain ⟨_, hsmallP, _, hsourceP, hOldP⟩ := (hP d).2.2.2.2.2.2 d le_rfl
  obtain ⟨hζlo, hζhi⟩ := Item5PrescribedExpansion.ratio_norm_bounds (hsmallP.trans hCz)
  have hPairedP : D.item5ShellControl d (P.toPrimitive.paired d) κWide (2*c₁) (2*cΓ) M :=
    P.pairedShellControl_of_oldPair_and_ratio_bound d hOldP (by norm_num) (hζhi.trans (by norm_num))
  obtain ⟨_, _, _, hDegree, _⟩ := packet9_uniformDegreeReserves
    (zero_lt_one.trans_le hb) hΓ.le hdegree hζlo hζhi hζlo hζhi
  have hζnz : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 95/96).trans_le hζlo)
  have hζres : 4 * (Real.sqrt ((2*cΓ) / ‖ζ‖) / b) ≤ 1/2 := by
    have hn : 0 ≤ Real.sqrt ((2*cΓ) / ‖ζ‖) / b := by positivity
    linarith only [hDegree, hn]
  have hMass' i : Summable (fun ed => ‖A i ed‖) ∧ (∑' ed, ‖A i ed‖) ≤ N :=
    ⟨packet9_latticeProfile_summable (profiles i) k, (hMass profiles hp k i).1⟩
  have hLoc := packet9_observationLocalPrice_le D.shell J l hB (le_rfl : N ≤ B*(k:ℝ)) hk
  have hLoc₀ : 2 * (n * b^2 * infraredScale D.shell d * Cs * N) ≤ L₀ * decay (1/4)^l := by
    calc
      _ = (2 * (n*b^2*Cs)) * (infraredScale D.shell d * N) := by ring
      _ ≤ (2 * (n*b^2*Cs)) * ((2*B) * decay (1/4)^l) :=
        mul_le_mul_of_nonneg_left hLoc (by unfold n; positivity)
      _ = _ := by unfold L₀; ring
  have hMemory : U * decay (1/32)^j ≤ COrd * (2:ℝ)^(-(1/32:ℝ)*J) := by
    rw [decay_pow]
    unfold COrd
    rw [mul_assoc U, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ hU
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hJ : ((J : ℕ) : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (show J ≤ j+1 by unfold d at hd; omega)
    linarith only [hJ]
  have h := hExit Q P J l j hd F A (N := N)
  dsimp only at h
  rw [hd] at h
  exact h (hP d) (hQ d) (hPQ d) hPairedP ⟨hζnz, hζhi.trans (by norm_num), hζres⟩
    (by simpa only [zero_mul, Real.rpow_zero, mul_one] using hsourceP) hMass' hLoc₀
    (by simpa only [U, mul_assoc] using hMemory) hIn

end TiltedIsing.Impl.RG.Weak51
end
