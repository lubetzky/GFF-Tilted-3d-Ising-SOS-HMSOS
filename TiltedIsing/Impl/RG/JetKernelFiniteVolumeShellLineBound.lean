-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellPeriodization
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm

/-! # Weighted line bounds for actual quotient shells

The torus line sum uses the same constant as the bulk line
sum. Both derivative labels and the quotient distance are retained.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Twisted periodization is contractive with the quotient jet distance. -/
theorem finiteVolumeJet_periodization_line_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hf : Summable (fun x => ‖f x‖ * jetKernelOneStepLineWeight κ s x)) :
    (∑ q : (ℤ × ℤ) ⧸ Γ, ‖infraredTwistedPeriodization Γ (fun γ => τ γ) f q‖ *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      ∑' x, ‖f x‖ * jetKernelOneStepLineWeight κ s x := by
  let W := jetKernelOneStepLineWeight κ s
  let V := fun q => Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))
  have habs : Summable (fun x => ‖f x‖) := hf.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun x => by
      have hw : 1 ≤ W x := Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (norm_nonneg (f x))
  simp_rw [mul_comm ‖infraredTwistedPeriodization _ _ _ _‖, mul_comm ‖f _‖]
  apply infraredTwistedPeriodization_weighted_l1_le Γ (fun γ => τ γ)
    (fun γ => hτ γ) f habs W V (fun _ => (Real.exp_pos _).le) _
    (hf.congr (fun x => mul_comm ‖f x‖ (W x)))
  intro q γ
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hs
  have h := finiteVolumeJetDistance_le_lift Γ (infraredTorusImageEquiv Γ (q, γ))
  rw [infraredTorusImageEquiv_quotient] at h
  exact h

/-- The differentiated line bound (G1) on the actual shifted grid of a
 shell, in the norm used for the quotient spatial summation. -/
theorem sourceRGShellBounds_grid_line_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g) :
    let s := infraredScale D.shell k
    (∑ q : (ℤ × ℤ) ⧸ Γ, ‖jetFiniteVolumeShellJet Γ τ (g w) w m m' q‖ *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      c₁ * s ^ (m.order + m'.order) / s := by
  intro s
  obtain ⟨S⟩ := hg.1.2
  let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
  have he (x : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), x) ((jetWhiteLabel w, m'), 0) =
        f x := by
    fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, f]
  have hs := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hb := S.line_bound (jetBlackLabel w, m) (jetWhiteLabel w, m')
  simp_rw [he] at hs hb
  simp_rw [sourceRGShellBounds_grid_eq_periodization Γ τ hτ D k κ c₁ cΓ g w m m' hm hg]
  exact (finiteVolumeJet_periodization_line_le Γ τ hτ f κ s S.kappa_nonneg
    S.scale_pos.le hs).trans hb

end TiltedIsing.Impl.RG
