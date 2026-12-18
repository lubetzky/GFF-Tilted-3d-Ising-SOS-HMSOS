-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformFresh
public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformSeed
public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformSingleton
public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitUniform

import TiltedIsing.Impl.RG.EdgeProfileRepresentation
import Mathlib.Tactic

/-! # The uniform tested recurrence on two prescribed Item 5 runs -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- On two admissible runs with the matched geometric difference price,
the same caps and scalar constant serve every ordered subword and cutoff
for the annular test class. -/
theorem packet9RouteBSubwordRecurrence_uniform_of_admissible
    {D : KernelChart} (m : ℕ) (e R : ℝ) (T : ℕ × ℕ → ℝ) (μ : ℝ)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ δ a₀ θ ell : ℝ} {E ET S ST : ℕ → ℝ}
    (hCommon : ∀ q, Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q (E q) (ET q) (S q) (ST q))
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀) (hE : ∀ q, 0 ≤ E q) (hS : ∀ q, 0 ≤ S q)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hRate : (κ+τ)*Real.sqrt (Real.sqrt 2) ≤ θ*κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2*θ ≤ 1/4) (hθm : 2*θ*(m:ℝ) ≤ 3/128)
    (hell : 0 < ell) (hell' : ell ≤ 1/192)
    (hdegree : 4*(Real.sqrt cΓ/b) ≤ 9/100)
    (hsmall : Cz*δ^2 ≤ min (1/96) (1 - (2:ℝ)^(-(2*ell))))
    (hδo : (B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ ≤ 1)
    (hOrd : (c₁/cΓ)*((B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ) ≤ 1)
    (hGap : (c₁/cΓ)*((B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ)/2 ≤
      (decay (1/4)-decay (3/4))/16) :
    ∃ (C : ℝ) (cap : ℕ → ℝ), 0 ≤ C ∧ (∀ q, 0 ≤ cap q) ∧
    ∀ (Y P : Item5PrescribedExpansion D),
      (∀ d, Y.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) →
      (∀ d, P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) →
      (∀ d, P.DifferenceBudget Y κWide (2*b) ρ c₁ cΓ M 0 a₀ (fun i => a₀*decay (1/32)^i) d) →
    ∀ (profiles : Fin (m+1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles e R T profiles →
    ∀ (k : ℕ+) (J : ℕ), 0 < J → 1 ≤ (k:ℝ)*infraredScale D.shell J →
      (k:ℝ)*infraredScale D.shell J < 2 →
      Packet9RouteBSubwordRecurrence Y P (packet9LatticeProfiles profiles k) J
        b θ (decay (3/4)) μ C (fun _ => κ) (fun _ => τ) cap := by
  obtain ⟨B, hB, hSample⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m+1) e R T
  obtain ⟨Kcov, _, hFreshFee⟩ := packet9RouteB_freshFee_of_admissible
  let α := decay (3/4)
  let gap := decay (1/4)-α
  have hα : α < decay (1/4) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hg : 0 ≤ gap := (sub_pos.mpr hα).le
  have h₉₆ : Cz*δ^2 ≤ 1/96 := hsmall.trans (min_le_left _ _)
  let lam := c₁/cΓ
  let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ
  let L₀ := 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs) * (2*B)
  let L₁ := ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * a₀) * (2*B)
  let COrd := B₀ * (a₀ * (1 + (1 - decay (1/4) / decay (1/32))⁻¹)) * (2:ℝ)^(1/32:ℝ)
  let CMark := (Item5InputComponent.all.card : ℝ) *
    ((2*(6*b^2 + 5*b^4) + 2*M*b^2*(1+∑ a : Fin 2 × Fin 2, ‖D.unitJet a.1 a.2‖) +
      18*(B₀*δ))*a₀)
  let arity (n : ℕ) := ∑' r : ℕ, ENNReal.ofReal (((r:ℝ)+2)^(n+2)*(1/2:ℝ)^r)
  let base (n : ℕ) (K : ℝ) := (2:ℝ)^((n:ℝ)-2) * (max 1 (cΓ/c₁))^n * K^n *
    ((max 1 lam)^(n+1) * (arity n).toReal)
  let self := jetKernelOneStepSelfConstant * (2*cΓ) / (b/(17/16))^2
  let cov := (193/96:ℝ)*a₀
  let covSelf := 8*jetKernelOneStepSelfConstant*cΓ/b^2
  let singleton := B * E 0 *
    (a₀ * (1 + (1 - decay (3/4) / decay (1/32))⁻¹) * 2 ^ (1 / 32 : ℝ))
  let untouched q K := if q = 0 then B * S 0 else base (q+1) K
  let inherited q K u := if q = 0 then singleton else
    u*COrd*(lam/2) + base (q+1) K * max 1 COrd
  let last q K u := ((4/3 : ℝ)*a₀ + 18*a₀*self + 18*a₀*(lam*δo/2) + CMark*(lam/2) +
    cov*covSelf + cov*Kcov*(lam*δo/2))*u + (max 1 CMark + cov*Kcov)*base (q+1) K
  obtain ⟨side, cap, lower, hCaps, hSeed⟩ := packet9_twoCapReserves_with_sampledSeed
    (a₀ := a₀) (L₀ := L₀) (L₁ := L₁) m e R T hCommon hδ hδε ha₀ (zero_le_one.trans hb)
      hθ hE hS hα untouched inherited last
  have hside q := (hCaps q).2.1
  have hsc q := (hCaps q).2.2.1
  have hcap q := (hside q).trans (hsc q)
  obtain ⟨Cp, hCp, hPast⟩ := packet9_pastVacuumExit_uniform_of_admissible m (hCommon 0)
    h₁ hΓ hδ hδε ha₀ hB₀ hκ hb hτ hM hCs h₉₆ hdegree hRate hWide hθ hθ₂ hθm
    side cap hside hδo hOrd e R T μ
  obtain ⟨Cn, _, hNow⟩ := packet9_lastVacuumExit_uniform_of_admissible m (hCommon 0)
    h₁ hΓ hδ hδε ha₀ hB₀ hκ hb hτ hM hCs h₉₆ hdegree hRate hWide hθ hθ₂ hθm
    side hside hδo hOrd e R T μ
  let C := max Cp Cn
  refine ⟨C, cap, hCp.trans (le_max_left ..), hcap, ?_⟩
  intro Y P hY hP hPY profiles hprofiles k J hJ hObs hObs'
  let A := packet9LatticeProfiles profiles k
  let I := Σ q : ℕ, Fin (q+1) ↪o Fin (m+1)
  let incoming l F (i : I) t := packet9RouteBTailIncomingMass Y P (A ∘ i.2) F κ b τ (J+l) t
  let w q t := packet9RouteBSubwordWeight D.shell θ J q t
  let W l q t := w q t * decay (1/4)^l
  let bound l q t := (w q t * (if t.isNone then cap q else side q)) * decay (1/4)^l
  let ok l F := ∀ i t, incoming l F i t ≤ ENNReal.ofReal (bound l i.1 t)
  let fee l q t := ENNReal.ofReal (gap*bound l q t/2)
  let old l F (i : I) t := packet9RouteBSuccessorOldMass Y P (A ∘ i.2) F κ b τ (J+l) t
  let new l F (i : I) t := packet9RouteBSuccessorFreshMass Y P (A ∘ i.2) F κ b τ (J+l) t
  have hBound l q t : bound l q t = W l q t * (if t.isNone then cap q else side q) := by
    unfold bound W
    ring
  have hMass i : Summable (fun x => ‖A i x‖) ∧ (∑' x, ‖A i x‖) ≤ B*(k:ℝ) :=
    ⟨packet9_latticeProfile_summable (profiles i) k, (hSample profiles hprofiles k i).1⟩
  have hMassE i : (∑' x, ‖A i x‖ₑ) ≤ ENNReal.ofReal (B*(k:ℝ)) := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hMass i).1]
      using ENNReal.ofReal_le_ofReal (hMass i).2
  have hFees l F (hOK : ok l F) (i : I) t : old l F i t ≤ fee l i.1 t ∧ new l F i t ≤ fee l i.1 t := by
    have high (r : ℕ) (rest : List CoefficientRgEdge) (hr : rest.length = r) :
        ∀ slots : Fin (r+2) ↪o Fin (m+1), ∀ t,
          old l F ⟨r+1, slots⟩ t ≤ fee l (r+1) t ∧
          new l F ⟨r+1, slots⟩ t ≤ fee l (r+1) t := by
      subst r
      intro slots t
      let q := rest.length+1
      let As := A ∘ slots
      let origin : CoefficientRgEdge := ((0,0),0)
      obtain ⟨hLow, _, _, hPrev, hU, hI, hF⟩ := hCaps q
      have hq : q ≠ 0 := by dsimp [q]; omega
      have hIn r (sub : Fin (r+1) ↪o Fin (rest.length+2)) t :
          packet9RouteBTailIncomingMass Y P (As ∘ sub) F κ b τ (J+l) t ≤
            ENNReal.ofReal (W l r t * (if t.isNone then cap r else side r)) := by
        simpa only [incoming, As, RelEmbedding.coe_trans, Function.comp_assoc, hBound] using
          hOK ⟨r, sub.trans slots⟩ t
      have hInSide r (sub : Fin (r+1) ↪o Fin (rest.length+2)) p :
          packet9RouteBTailIncomingMass Y P (As ∘ sub) F κ b τ (J+l) (some p) ≤
            ENNReal.ofReal (W l r (some 0) * side r) := by
        simpa only [W, w, packet9RouteBSubwordWeight, Option.isNone_some, Bool.false_eq_true, ite_false]
          using hIn r sub (some p)
      have ha j := hMass (slots j)
      have hMarked := packet9RouteB_inheritedFee_of_admissible Y P J l hJ origin origin rest As F
        (hCommon 0) (hP _) (hY _) (hPY _) hδ hδε ha₀ hB₀ hκ hb hτ hM hCs h₁ hΓ hRate hWide hθ
        hθ₂ hdegree h₉₆ side cap hB hLow hside hcap ha hObs' (fun r hr => ⟨(hPrev r hr).1, (hPrev r hr).2.1⟩)
        hδo hOrd hGap (by
          unfold inherited at hI
          rw [if_neg hq] at hI
          convert hI using 1 <;> simp only [base] <;> ring) hIn
      have hLast := hFreshFee Y P J l hJ origin origin rest As F
        (hCommon 0) (hP _) (hY _) (hPY _) hδ hδε ha₀ hB₀ hκ hb hτ hM hCs h₁ hΓ hRate hWide hθ
        hθ₂ hdegree h₉₆ side cap hB hLow hside hcap ha hObs' (fun r hr => (hPrev r hr).2) hδo hOrd
        (hF.trans (by
          change gap/8*cap q ≤ gap/2*cap q
          nlinarith only [mul_nonneg hg (hcap q)])) hInSide
      cases t with
      | none =>
        simpa only [old, new, fee, hBound, Option.isNone_none, ite_true] using
          And.intro hMarked hLast
      | some p =>
        have hUnmarked := packet9RouteB_untouchedFee_of_admissible Y P J l p hJ origin origin rest As F (hCommon 0) (hP _) (hY _) (hPY _)
          hδ hδε hB₀ hκ hb hτ hM hCs h₁ hΓ hRate hWide hθ hθ₂ hdegree h₉₆
          side hB hLow hside ha hObs' (fun r hr => (hPrev r hr).2.1) hδo hOrd hGap
          (by simpa only [untouched, if_neg hq] using hU) (fun r sub => hInSide r sub p)
        refine ⟨?_, ?_⟩
        · simpa only [old, fee, hBound, W, w, packet9RouteBSubwordWeight,
            Option.isNone_some, Bool.false_eq_true, ite_false] using hUnmarked
        · simp only [new, packet9RouteBSuccessorFreshMass, Option.isSome_some, or_true, if_true, zero_le]
    rcases i with ⟨q, slots⟩
    cases q with
    | zero =>
      have h := packet9RouteB_singletonFees_of_reserve (hCommon 0) P Y J l F (θ := θ)
        hδ hδε ha₀ (hP _) (hY _) (hPY _) (A ∘ slots) (zero_le_one.trans hb) hB
        (show 0 ≤ (k:ℝ) by positivity) (hS 0) (hE 0) (hside 0) (hcap 0)
        (hMassE (slots 0)) hObs'.le
        (by simpa only [untouched, if_pos rfl] using (hCaps 0).2.2.2.2.1)
        (by simpa only [inherited, if_pos rfl] using (hCaps 0).2.2.2.2.2.1) t
      exact h
    | succ q =>
      exact high q (List.replicate q ((0,0),0)) List.length_replicate slots t
  refine packet9RouteBSubwordRecurrence_of_twoCapChannels Y P A J b θ α μ C
    (fun _ => κ) (fun _ => τ) cap side (decay_pos _).le hα.le (fun q => ⟨hside q, hsc q⟩)
    hκ hτ old new ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hSeed P Y hJ (hP _) (hY _) (hPY _) profiles hprofiles k hObs hObs'
  · intro l F i t
    exact packet9RouteB_successor_le_carry_old_fresh_of_admissible Y P (A ∘ i.2) F J l hJ
      (hY _) (hP _) hκ (zero_lt_one.trans_le hb) hell hell' hsmall t
  · intro l F hOK i p
    exact (hFees l F hOK i (some p)).1
  · intro l F hOK i
    exact (hFees l F hOK i none).1
  · intro l F hOK i t
    exact (hFees l F hOK i t).2
  · intro l F hOK
    refine (hPast P Y J hJ profiles hprofiles k hObs' hP hY hPY l F ?_).trans ?_
    · intro q slots p
      have h : ok l F := hOK
      simpa only [incoming, hBound, W, w] using h ⟨q, slots⟩ p
    · apply ENNReal.ofReal_le_ofReal
      gcongr <;> first | exact le_max_left .. | positivity [decay_pos (1/4:ℝ)]
  · intro l F hOK
    refine (hNow P Y J hJ profiles hprofiles k hObs' hP hY hPY l F ?_).trans ?_
    · intro q slots p
      have h : ok l F := hOK
      simpa only [incoming, hBound, W, w, packet9RouteBSubwordWeight,
        Option.isNone_some, Bool.false_eq_true, ite_false] using h ⟨q, slots⟩ (some p)
    · apply ENNReal.ofReal_le_ofReal
      gcongr <;> first | exact le_max_right .. | positivity [decay_pos (1/4:ℝ)]

end TiltedIsing.Impl.RG.Weak51
end
