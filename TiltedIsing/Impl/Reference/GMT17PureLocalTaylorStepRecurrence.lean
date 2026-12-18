-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedDefectSeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartMajorant
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualRestart
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectAssembly
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedResponse
import Mathlib.Tactic

/-! # Signed Taylor restart recurrence

The estimates in this interface concern the actual signed shell restart and
common-lift defect. They are proof obligations, not source hypotheses. The
scalar induction is GMT20 §6.4.1 and Appendix B (arXiv:1904.07526).
-/

public section
noncomputable section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Sum of the absolute signed exterior coefficients. -/
@[expose] def taylorCoefficientMass {N : ℕ} (X : Algebra (taylorJetDim N)) : ℝ :=
  ∑ S : Finset (Fin (2 * taylorJetDim N)),
    ‖(monomialBasis (taylorJetDim N)).coord S X‖

/-- The ordered restart acts on the complete input, including its local
correction and prescribed quartic component. -/
@[expose] def taylorOrderedSignedRestart (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (z ζ : ℂ) (Y : Algebra (taylorJetDim N)) : Algebra (taylorJetDim N) :=
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  taylorJetGridAverage N (siteRescaleEven ζ⁻¹
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogSum C Y)))

/-- The signed common-lift shell defect, summed in connected order. -/
@[expose] def taylorSignedShellDefect (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (z : ℂ) (v : Finset (Fin (2*taylorJetDim N)) → ℂ)
    (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
      Fin (r+1) → ℝ × ℝ) : Algebra (taylorJetDim N) :=
  basisTsum (monomialBasis (taylorJetDim N))
    (fun r => P.taylorSupportDefectOrder c0 L N k z r v (anchor r))

/-- Unweighted estimates for the ordered signed restart. The complete
input adjoins the prescribed local data to the incoming remainder. The
common-grid restart uses the comparison input and the torus covariance,
so its difference from the reference is taken after localization. -/
structure TaylorStepInputs (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ)
    (q B : ℝ) (z ζ : ℕ → ℂ)
    (input torus reference common : ℕ → Algebra (taylorJetDim N)) : Prop where
  restart : ∀ k < J,
    torus (k+1) = P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k)
  response : ∀ k < J,
    taylorCoefficientMass (P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k) -
      common (k+1)) ≤ q * taylorCoefficientMass (torus k - reference k)
  shell : ∀ k < J,
    taylorCoefficientMass (common (k+1) - reference (k+1)) ≤
      B * ((2 : ℝ)^(k+1) / L)^2

/-- The two signed estimates imply exactly the step recurrence consumed by
`taylorDyadicDefect_le_of_step`. -/
theorem taylorSignedStepRecurrence_of_inputs
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (q B : ℝ) (z ζ : ℕ → ℂ)
    (input torus reference common : ℕ → Algebra (taylorJetDim N))
    (h : TaylorStepInputs P c0 L N J q B z ζ input torus reference common) :
    ∀ k < J, taylorCoefficientMass (torus (k+1) - reference (k+1)) ≤
      q * taylorCoefficientMass (torus k - reference k) +
        B * ((2 : ℝ)^(k+1) / L)^2 := by
  intro k hk
  let X := P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k)
  let Y := common (k+1)
  let Z := reference (k+1)
  have ht : taylorCoefficientMass (X-Z) ≤
      taylorCoefficientMass (X-Y) + taylorCoefficientMass (Y-Z) := by
    unfold taylorCoefficientMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have he : X-Z = (X-Y)+(Y-Z) := by abel
    rw [he, map_add]
    exact norm_add_le _ _
  rw [h.restart k hk]
  exact ht.trans (add_le_add (h.response k hk) (h.shell k hk))

/-- The scalar inverse-square induction applies to the signed recurrence
when its initial discrepancy vanishes. -/
theorem taylorSignedDefect_le_of_inputs
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (q B : ℝ) (z ζ : ℕ → ℂ)
    (input torus reference common : ℕ → Algebra (taylorJetDim N))
    (hq : 0 ≤ q) (hq4 : q < 4) (hB : 0 ≤ B) (hL : 0 < L)
    (hzero : taylorCoefficientMass (torus 0 - reference 0) ≤ 0)
    (h : TaylorStepInputs P c0 L N J q B z ζ input torus reference common) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ J,
      taylorCoefficientMass (torus j - reference j) ≤ D * ((2 : ℝ)^j / L)^2 ∧
      ∀ {M : ℝ}, 0 < M → M * (2 : ℝ)^J ≤ L →
        taylorCoefficientMass (torus j - reference j) ≤ D / M^2 := by
  obtain ⟨D, hD, hb⟩ := taylorDyadicDefect_le_of_step hq hq4 hB
  exact ⟨D, hD, hb hL (fun j => taylorCoefficientMass (torus j - reference j)) J
    hzero (taylorSignedStepRecurrence_of_inputs P c0 L N J q B z ζ input torus reference common h)⟩

/-- The missing response and shell estimates in the pinned physical activity.
`input` is the complete signed input, whereas `irrelevant` is its irrelevant
part. `common` is the common-grid planar restart at the torus input. -/
structure TaylorPhysicalStepInputs (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ)
    (κ ρ q B : ℝ) (z ζ : ℕ → ℂ)
    (input irrelevant reference common : ℕ → Algebra (taylorJetDim N)) : Prop where
  restart : ∀ k < J, irrelevant (k+1) =
    P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k)
  response : ∀ k < J, ∀ e : ℝ, 0 ≤ e →
    (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
      (irrelevant k - reference k) g ≤ ENNReal.ofReal (e * (L/N)^2)) →
    ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k) - common (k+1)) g ≤
      ENNReal.ofReal ((q*e) * (L/N)^2)
  shell : ∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
    (common (k+1) - reference (k+1)) g ≤
    ENNReal.ofReal ((B * ((2 : ℝ)^(k+1) / L)^2) * (L/N)^2)

/-- The physical-activity recurrence, conditional on the explicit response
and common-grid shell estimates. -/
theorem taylorPhysicalStepRecurrence_of_inputs
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (κ ρ q B : ℝ)
    (z ζ : ℕ → ℂ) (input irrelevant reference common : ℕ → Algebra (taylorJetDim N))
    (hq : 0 ≤ q) (hB : 0 ≤ B)
    (h : TaylorPhysicalStepInputs P c0 L N J κ ρ q B z ζ input irrelevant reference common) :
    ∀ k < J, ∀ e : ℝ, 0 ≤ e →
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
        (irrelevant k - reference k) g ≤ ENNReal.ofReal (e * (L/N)^2)) →
      ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
        (irrelevant (k+1) - reference (k+1)) g ≤
        ENNReal.ofReal ((q*e + B*((2 : ℝ)^(k+1)/L)^2) * (L/N)^2) := by
  intro k hk e he hprev g
  rw [h.restart k hk]
  have hr := h.response k hk e he hprev g
  have hs := h.shell k hk g
  have ht := taylorJetDiameterPhysicalActivity_sub_le_of_intermediate L N (k+1) κ ρ
    (P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k))
    (common (k+1)) (reference (k+1)) g
    (mul_nonneg (mul_nonneg hq he) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hB (sq_nonneg _)) (sq_nonneg _)) hr hs
  rw [← add_mul] at ht
  exact ht

/-- Iteration of the physical recurrence, with a constant independent of
the number of shells. This conclusion is conditional on the bundled
response, shell and restart estimates. -/
theorem taylorPhysicalDefect_le_of_inputs
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (κ ρ q B : ℝ)
    (z ζ : ℕ → ℂ) (input irrelevant reference common : ℕ → Algebra (taylorJetDim N))
    (hq : 0 ≤ q) (hq4 : q < 4) (hB : 0 ≤ B) (hL : 0 < L)
    (hzero : ∀ g, taylorJetDiameterPhysicalActivity L N 0 κ ρ
      (irrelevant 0 - reference 0) g ≤ 0)
    (h : TaylorPhysicalStepInputs P c0 L N J κ ρ q B z ζ input irrelevant reference common) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ J, ∀ g,
      taylorJetDiameterPhysicalActivity L N j κ ρ (irrelevant j - reference j) g ≤
        ENNReal.ofReal ((D * ((2 : ℝ)^j / L)^2) * (L/N)^2) := by
  obtain ⟨D,hD,hbound⟩ := taylorDyadicDefect_le_of_step hq hq4 hB
  let e : ℕ → ℝ := fun j => Nat.rec 0
    (fun k a => q*a + B*((2 : ℝ)^(k+1)/L)^2) j
  have he : ∀ j, 0 ≤ e j := by
    intro j
    induction j with
    | zero => simp [e]
    | succ j ih =>
      change 0 ≤ q * e j + B * ((2 : ℝ)^(j+1)/L)^2
      positivity
  have hstep : ∀ j < J, e (j+1) ≤ q*e j + B*((2 : ℝ)^(j+1)/L)^2 := by
    intro j _
    exact le_rfl
  have hactivity : ∀ j ≤ J, ∀ g,
      taylorJetDiameterPhysicalActivity L N j κ ρ (irrelevant j - reference j) g ≤
        ENNReal.ofReal (e j * (L/N)^2) := by
    intro j hj
    induction j with
    | zero => simpa [e] using hzero
    | succ j ih =>
      have hj' : j < J := by omega
      change ∀ g, taylorJetDiameterPhysicalActivity L N (j+1) κ ρ
        (irrelevant (j+1) - reference (j+1)) g ≤ ENNReal.ofReal
          ((q*e j + B*((2 : ℝ)^(j+1)/L)^2) * (L/N)^2)
      exact
        taylorPhysicalStepRecurrence_of_inputs P c0 L N J κ ρ q B z ζ
          input irrelevant reference common hq hB h j hj' (e j) (he j)
          (ih (by omega))
  refine ⟨D,hD,?_⟩
  intro j hj g
  have hb := (hbound hL e J (by simp [e]) hstep j hj).1
  exact (hactivity j hj g).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))

end TiltedIsing.Impl.Reference.GMT20Parameters
end
