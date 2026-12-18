-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformUntouched
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedStep

import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Inherited successor fees at the uniform tested prices -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The inherited marked fee uses the same ordinary activity and local
source prices as the untouched step. Its additional marked ordinary
cost follows from the geometric chronological memory at the observation scale. -/
theorem packet9RouteB_inheritedFee_of_admissible
    {D : KernelChart} (Y P : Item5PrescribedExpansion D)
    (J l : ℕ) (hJ : 0 < J)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
    (hY : Y.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
    (hPY : P.DifferenceBudget Y κWide (2*b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1/32)^i) (J+l))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hRate : (κ+τ) * Real.sqrt (Real.sqrt 2) ≤ θ*κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2*θ ≤ 1/4)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9/100) (hsmall : Cz*δ^2 ≤ 1/96)
    (side cap : ℕ → ℝ) {B k K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hside : ∀ q, 0 ≤ side q) (hcap : ∀ q, 0 ≤ cap q)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ B*k)
    (hObs : k * infraredScale D.shell J < 2) :
    let n := rest.length + 2
    let m := rest.length + 1
    let lam := c₁/cΓ
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ
    let L₀ := 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs) * (2*B)
    let COrd := B₀ * (a₀ * (1 + (1 - decay (1/4) / decay (1/32))⁻¹)) * (2:ℝ)^(1/32:ℝ)
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ)+2)^(n+2) * (1/2 : ℝ)^r)
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1/4)^l
    (∀ q < m, cap q ≤ K ∧ side q + L₀ ≤ K) →
    δo ≤ 1 → lam*δo ≤ 1 → lam*δo/2 ≤ (decay (1/4)-decay (3/4))/16 →
    side m * COrd * (lam/2) +
      (2 : ℝ)^((n : ℝ)-2) * (max 1 (cΓ/c₁))^n * (K^n * max 1 COrd) *
        ((max 1 lam)^(n+1) * arity.toReal) ≤ (decay (1/4)-decay (3/4))/8 * cap m →
    (∀ q (slots : Fin (q+1) ↪o Fin n) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (J+l) t ≤
        ENNReal.ofReal (w q t * (if t.isNone then cap q else side q))) →
    packet9RouteBSuccessorOldMass Y P A F κ b τ (J+l) none ≤
      ENNReal.ofReal ((decay (1/4)-decay (3/4)) * (w m none * cap m) / 2) := by
  intro n m lam δo L₀ COrd arity w hLower hδo hlam hGap hForce hIn
  let j := J+l-1
  have hj : j+1 = J+l := by dsimp [j]; omega
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hκWide : κ ≤ κWide := calc
    _ ≤ κ + τ := le_add_of_nonneg_right hτ
    _ ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) :=
      le_mul_of_one_le_right (by positivity)
        (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num)))
    _ ≤ θ * κWide := hRate
    _ ≤ _ := mul_le_of_le_one_left hWide (by linarith only [hθ₂])
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hLoc : 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 *
      infraredScale D.shell (J+l) * Cs * (B*k)) ≤ L₀ * decay (1/4)^l := by
    have h := packet9_observationLocalPrice_le D.shell J l hB (le_rfl : B*k ≤ B*k) hObs
    calc
      _ = (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs)) *
          (infraredScale D.shell (J+l) * (B*k)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp [L₀]; ring)
  let U := B₀ * (a₀ * (1 + (1 - decay (1/4) / decay (1/32))⁻¹))
  have hr : decay (1/4) < decay (1/32) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hDiv : decay (1/4) / decay (1/32) < 1 := (div_lt_one (decay_pos _)).mpr hr
  have hU : 0 ≤ U := by unfold U; positivity [sub_pos.mpr hDiv]
  have hCOrd : 0 ≤ COrd := mul_nonneg hU (by positivity)
  have hMemory : U * decay (1/32)^j ≤ COrd * (2:ℝ)^(-(1/32:ℝ)*J) := by
    rw [decay_pow]
    change _ ≤ (U * (2:ℝ)^(1/32:ℝ)) * _
    rw [mul_assoc U, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ hU
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (J : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (show J ≤ j+1 by omega)
    linarith only [h]
  obtain ⟨hSrc, _, hHi, hNZ, hUnary, hBranch, ⟨hOld⟩, hPaired⟩ :=
    packet9RouteB_successorShell_of_admissible P (J+l) hP hκ hκWide hb' hΓ.le hdegree hsmall
  have hOld' : JetKernelTreeShellControl (P.oldPair (j+1)) κ
      (infraredScale D.shell (j+1)) c₁ cΓ := by rwa [hj]
  have hRatio : (2*c₁)/(2*cΓ) = lam := by dsimp [lam]; field_simp
  have hRatio' : (2*cΓ)/(2*c₁) = cΓ/c₁ := by field_simp
  have hSelf := packet9_uniformSelfFee hb' hΓ.le hdegree hGap
  have h := packet9_inheritedOldChannel_le_twoCapFee_of_subwordCaps Y P J l j hj first second rest
    A F (fun _ c => c.pivot) hCommon (by rwa [hj]) (by rwa [hj]) (by rwa [hj])
    hδ hδε ha₀ hB₀ hκ hb hτ hM (c₁' := 2*c₁) (cΓ' := 2*cΓ) (by positivity) (by positivity)
    hRate hWide hθ hθ₂ hOld' hΓ.le (decay (3/4)) side cap K L₀ COrd Cs (B*k)
    hK hL₀ hCOrd hCs hside hcap hLower hA
  dsimp only at h
  rw [hj, hRatio, hRatio'] at h
  have hm : rest.length + 2 - 1 = rest.length + 1 := by omega
  simp only [hm] at h
  exact h hUnary hSelf hForce hSrc hPaired ⟨hNZ, hHi.trans (by norm_num), hBranch⟩
    hδo hlam hLoc (ENNReal.ofReal_le_ofReal (by simpa only [U, mul_assoc] using hMemory)) hIn

end TiltedIsing.Impl.RG.Weak51
end
