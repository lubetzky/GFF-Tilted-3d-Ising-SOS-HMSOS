-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNormalizedHistory

/-! # Canonical signed restart history

For a specified sequence of complete inputs, the raw and normalized ordered
representatives can be selected simultaneously at all scales. This does not
assert that the inputs represent the actual pure-local potential.
-/

public section
noncomputable section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The raw ordered representative obtained from each complete input. -/
@[expose] def taylorRawRestartHistory (P : GMT20Parameters) (c0 L : ℝ) (N : ℕ)
    (z : ℕ → ℂ) (input : ℕ → Algebra (taylorJetDim N)) :
    ℕ → Algebra (taylorJetDim N)
  | 0 => 0
  | k+1 => taylorJetGridAverage N
      (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
        (siteLogSum (siteCov (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true) (P.shellCovariance c0 L k (z k))) (input k)))

/-- The corresponding output-normalized representative at each scale. -/
@[expose] def taylorNormalizedRestartHistory (P : GMT20Parameters) (c0 L : ℝ) (N : ℕ)
    (z ζ : ℕ → ℂ) (input : ℕ → Algebra (taylorJetDim N)) :
    ℕ → Algebra (taylorJetDim N)
  | 0 => 0
  | k+1 => siteRescaleEven (ζ k)⁻¹ (P.taylorRawRestartHistory c0 L N z input (k+1))

/-- The canonical history satisfies the restart field simultaneously at
every scale. Identification of `input` with the actual prefix is separate. -/
theorem taylorNormalizedRestartHistory_succ
    (P : GMT20Parameters) (c0 L : ℝ) (N : ℕ) (z ζ : ℕ → ℂ)
    (input : ℕ → Algebra (taylorJetDim N)) (k : ℕ) :
    P.taylorNormalizedRestartHistory c0 L N z ζ input (k+1) =
      P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k) := by
  exact P.taylorPhysicalRestart_of_raw_history c0 L N (k+1) z ζ input
    (P.taylorRawRestartHistory c0 L N z input) (fun _ _ => rfl) k (Nat.lt_succ_self k)

/-- Once the two analytic estimates are established for the canonical
history, the physical recurrence bundle has no additional restart premise. -/
theorem taylorPhysicalStepInputs_of_canonicalHistory
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (κ ρ q B : ℝ)
    (z ζ : ℕ → ℂ) (input reference common : ℕ → Algebra (taylorJetDim N))
    (response : ∀ k < J, ∀ e : ℝ, 0 ≤ e →
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
        (P.taylorNormalizedRestartHistory c0 L N z ζ input k - reference k) g ≤
          ENNReal.ofReal (e * (L/N)^2)) →
      ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
        (P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k) - common (k+1)) g ≤
          ENNReal.ofReal ((q*e) * (L/N)^2))
    (shell : ∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (common (k+1) - reference (k+1)) g ≤
        ENNReal.ofReal ((B * ((2 : ℝ)^(k+1) / L)^2) * (L/N)^2)) :
    TaylorPhysicalStepInputs P c0 L N J κ ρ q B z ζ input
      (P.taylorNormalizedRestartHistory c0 L N z ζ input) reference common := by
  exact ⟨fun k _ => P.taylorNormalizedRestartHistory_succ c0 L N z ζ input k, response, shell⟩

/-- The dyadic estimate for the canonical history, conditional only on the
response and shell fields of the physical step bundle and the initial bound. -/
theorem taylorCanonicalHistory_defect_le_of_estimates
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (κ ρ q B : ℝ)
    (z ζ : ℕ → ℂ) (input reference common : ℕ → Algebra (taylorJetDim N))
    (hq : 0 ≤ q) (hq4 : q < 4) (hB : 0 ≤ B) (hL : 0 < L)
    (hzero : ∀ g, taylorJetDiameterPhysicalActivity L N 0 κ ρ
      (P.taylorNormalizedRestartHistory c0 L N z ζ input 0 - reference 0) g ≤ 0)
    (response : ∀ k < J, ∀ e : ℝ, 0 ≤ e →
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
        (P.taylorNormalizedRestartHistory c0 L N z ζ input k - reference k) g ≤
          ENNReal.ofReal (e * (L/N)^2)) →
      ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
        (P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k) - common (k+1)) g ≤
          ENNReal.ofReal ((q*e) * (L/N)^2))
    (shell : ∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (common (k+1) - reference (k+1)) g ≤
        ENNReal.ofReal ((B * ((2 : ℝ)^(k+1) / L)^2) * (L/N)^2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ J, ∀ g,
      taylorJetDiameterPhysicalActivity L N j κ ρ
        (P.taylorNormalizedRestartHistory c0 L N z ζ input j - reference j) g ≤
        ENNReal.ofReal ((D * ((2 : ℝ)^j / L)^2) * (L/N)^2) := by
  exact P.taylorPhysicalDefect_le_of_inputs c0 L N J κ ρ q B z ζ input
    (P.taylorNormalizedRestartHistory c0 L N z ζ input) reference common hq hq4 hB hL hzero
    (P.taylorPhysicalStepInputs_of_canonicalHistory c0 L N J κ ρ q B z ζ input reference common
      response shell)

end TiltedIsing.Impl.Reference.GMT20Parameters
end
