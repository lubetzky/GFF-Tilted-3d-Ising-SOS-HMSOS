-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
public import TiltedIsing.Impl.RG.FirstIntegrationFastSmooth
import Mathlib.Tactic

/-! # Gevrey bounds on the actual fast multiplier

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Near either zero the multiplier
vanishes on a neighborhood. On the remaining compact momentum set,
the actual reciprocal derivative recursion applies with a positive
lower bound proved by compactness.
-/

public section
open Classical Filter
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- The cutoff data imply genuine global Gevrey bounds for χ_d. -/
theorem firstIntegrationCutoff_isGevreyTwo (D : FirstIntegrationCutoff) :
    IsGevreyTwo D.chi := by
  obtain ⟨C,hC,hb⟩ := D.chi_gevrey_two
  refine ⟨D.chi_smooth,C,C*D.d.1⁻¹,hC,mul_pos hC (inv_pos.mpr D.d.2),?_⟩
  intro n q
  apply (hb n q).trans_eq
  rw [mul_pow,pow_succ]
  ring

/-- A constant symbol has global Gevrey bounds. -/
theorem firstIntegration_constant_isGevreyTwo (c : ℂ) :
    IsGevreyTwo (fun _ : ℝ × ℝ => c) := by
  refine ⟨contDiff_const,‖c‖+1,1,by positivity,by norm_num,?_⟩
  intro n q
  cases n with
  | zero => simp only [norm_iteratedFDeriv_zero,pow_zero,Nat.factorial_zero,
      Nat.cast_one,one_pow,mul_one]; linarith
  | succ n => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

/-- The numerator of the actual fast multiplier is globally Gevrey. -/
theorem firstIntegrationFastNumerator_isGevreyTwo (D : FirstIntegrationCutoff) :
    IsGevreyTwo (fun q => ((1-D.chi q : ℝ) : ℂ)) := by
  have h := isGevreyTwo_sub (firstIntegration_constant_isGevreyTwo 1)
    (isGevreyTwo_ofReal (firstIntegrationCutoff_isGevreyTwo D))
  convert h using 1
  funext q
  simp

/-- The fast multiplier is identically zero on the entire cutoff plateau,
not just at the Fermi points themselves. -/
theorem firstIntegrationFastMultiplier_eventually_zero_of_plateau (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ)
    (hk : momentumNorm (k-liquidRootPlus D.weights) < D.d.1 ∨
      momentumNorm (k-liquidRootMinus D.weights) < D.d.1) :
    firstIntegrationFastMultiplier D =ᶠ[𝓝 k] (fun _ => (0 : ℂ)) := by
  have ho : IsOpen {q : ℝ × ℝ |
      momentumNorm (q-liquidRootPlus D.weights) < D.d.1 ∨
      momentumNorm (q-liquidRootMinus D.weights) < D.d.1} := by
    have hc (p : ℝ × ℝ) : Continuous (fun q : ℝ × ℝ => momentumNorm (q-p)) := by fun_prop [momentumNorm]
    exact (isOpen_lt (hc (liquidRootPlus D.weights)) continuous_const).union
      (isOpen_lt (hc (liquidRootMinus D.weights)) continuous_const)
  filter_upwards [ho.mem_nhds hk] with q hq
  simp [firstIntegrationFastMultiplier,D.chi_one q hq]

/-- The dispersion has a strictly positive lower bound away from the
half-radius Fermi balls in the fundamental momentum square. -/
theorem firstIntegrationFastSymbol_lower_away (D : FirstIntegrationCutoff) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ momentumSquare,
      D.d.1/2 ≤ momentumNorm (k-liquidRootPlus D.weights) →
      D.d.1/2 ≤ momentumNorm (k-liquidRootMinus D.weights) →
      δ ≤ ‖kasteleynSymbol D.weights k‖ := by
  let K := {k : ℝ × ℝ | k ∈ momentumSquare ∧
    D.d.1/2 ≤ momentumNorm (k-liquidRootPlus D.weights) ∧
    D.d.1/2 ≤ momentumNorm (k-liquidRootMinus D.weights)}
  have hK : IsCompact K := by
    have hc (p : ℝ × ℝ) : Continuous (fun q : ℝ × ℝ => momentumNorm (q-p)) := by fun_prop [momentumNorm]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const (hc (liquidRootPlus D.weights))).inter
        (isClosed_le continuous_const (hc (liquidRootMinus D.weights))))
  have hμ : Continuous (kasteleynSymbol D.weights) := (kasteleynSymbol_isGevreyTwo D.weights).1.continuous
  obtain ⟨δ,hδ,hb⟩ := hK.exists_forall_le' hμ.norm.continuousOn (a := 0) (by
    intro k hk
    apply norm_pos_iff.mpr
    intro hz
    rcases (kasteleynSymbol_zero_iff_liquidRoots D.weights k hk.1).mp hz with hp | hm
    · have ht := hk.2.1
      rw [hp,sub_self] at ht
      simp [momentumNorm] at ht
      linarith [D.d.2]
    · have ht := hk.2.2
      rw [hm,sub_self] at ht
      simp [momentumNorm] at ht
      linarith [D.d.2])
  exact ⟨δ,hδ,fun k hk hp hm => hb k ⟨hk,hp,hm⟩⟩

/-- Uniform factorial-square bounds for every mixed derivative of the
actual fast multiplier on the whole momentum square. The two singular
points are handled by a local zero identity, not reciprocal estimates. -/
theorem firstIntegrationFastMultiplier_uniform_jets (D : FirstIntegrationCutoff) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k ∈ momentumSquare, ∀ a b,
      ‖shellMultiPartial (firstIntegrationFastMultiplier D) (a,b) k‖ ≤
        A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨hn,A,B,hA,hB,hnb⟩ := firstIntegrationFastNumerator_isGevreyTwo D
  obtain ⟨hμ,C,R,hC,hR,hμb⟩ := kasteleynSymbol_isGevreyTwo D.weights
  obtain ⟨δ,hδ,hlower⟩ := firstIntegrationFastSymbol_lower_away D
  let T := 4*R*(1+δ⁻¹*C)
  have hT : 0 < T := by dsimp [T]; positivity
  let S := max B T
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨A*δ⁻¹,2*S,by positivity,by positivity,?_⟩
  intro k hk a b
  by_cases hp : momentumNorm (k-liquidRootPlus D.weights) < D.d.1 ∨
      momentumNorm (k-liquidRootMinus D.weights) < D.d.1
  · have hz := firstIntegrationFastMultiplier_eventually_zero_of_plateau D k hp
    have hzero : shellMultiPartial (firstIntegrationFastMultiplier D) (a,b) k = 0 := by
      simp only [shellMultiPartial,← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero,norm_zero]
    positivity
  · push_neg at hp
    have hlow : δ ≤ ‖kasteleynSymbol D.weights k‖ := hlower k hk (by linarith [hp.1,D.d.2]) (by linarith [hp.2,D.d.2])
    let U := {q | kasteleynSymbol D.weights q ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hμ.continuous continuous_const
    have hmem : k ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hinv := shellMultiPartial_inverse_gevreyTwo hU hμ.contDiffOn (fun _ hx => hx)
      k hmem δ C R hδ hC hR hlow (fun i j =>
        (shellMultiPartial_norm_le_iteratedFDeriv hU hμ.contDiffOn k hmem i j).trans (hμb (i+j) k))
    change ‖shellMultiPartial (fun q => ((1-D.chi q : ℝ) : ℂ)/kasteleynSymbol D.weights q) (a,b) k‖ ≤ _
    simp only [div_eq_mul_inv]
    apply shellMultiPartial_mul_gevreyTwo_bound hU hn.contDiffOn
      (hμ.contDiffOn.inv (fun _ hx => hx)) k hmem A δ⁻¹ S hA.le (by positivity) hS.le
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv hU hn.contDiffOn k hmem i j).trans
        ((hnb (i+j) k).trans (by gcongr; exact le_max_left B T))
    · intro i j
      exact (hinv i j).trans (by gcongr; exact le_max_right B T)

end TiltedIsing.Impl.RG
